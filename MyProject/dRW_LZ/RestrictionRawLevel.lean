import MyProject.dRW_LZ.RawPDLevel
import MyProject.dRW_LZ.RestrictionMulD
import MyProject.dRW_LZ.RestrictionDegreeCast

noncomputable section

namespace DRW

open WittVector

universe v

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

set_option maxHeartbeats 3000000 in
noncomputable def rawRestrictionCross (n : ℕ) :
    LevelDGA.CrossLevelHom (rawPDLevel p hR hZ (n + 1))
      (rawPDLevel p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  refine {
    toFun := fun i => match i with
      | 0 => truncSHom p n
      | q + 1 => restrictionTransport p hR hZ n q
    map_add := ?_
    map_mul := ?_
    map_one := ?_
    map_d := ?_
    map_scalar := ?_ }
  · intro i x y
    cases i with
    | zero => exact (truncSHom p n).map_add x y
    | succ q => exact restrictionTransport_add p hR hZ n q x y
  · intro i j x y
    cases i with
    | zero =>
        cases j with
        | zero => exact (truncSHom p n).map_mul x y
        | succ q =>
            simpa [rawPDLevel, pdOmegaMul] using
              (restrictionTransport_smul p hR hZ n q
                (show TruncatedWittVector p (n + 1) S from x) y)
    | succ q =>
        cases j with
        | zero =>
            have hcast := restrictionTransport_pdOmegaCast
              (p := p) hR hZ n
              (i := q) (j := 0 + q)
              (by omega : q + 1 = (0 + q) + 1)
              ((show TruncatedWittVector p (n + 1) S from y) • x)
            have hsmul := restrictionTransport_smul p hR hZ n q
              (show TruncatedWittVector p (n + 1) S from y) x
            have hsmul' := congrArg
              (fun z => @pdOmegaCast (TruncatedWittVector p n R)
                (TruncatedWittVector p n S) _ _
                (truncatedWittAlg p hR hZ n)
                (truncVerschiebungIdeal n hZ)
                (truncVerschiebungIdealPD n hZ)
                (q + 1) ((0 + q) + 1) (by omega) z) hsmul
            convert hcast.trans hsmul' using 1 <;>
              simp [rawPDLevel, pdOmegaMul, pdOmegaCast, Nat.add_assoc] <;>
                rfl
        | succ r =>
            simpa [rawPDLevel] using
              (restrictionTransport_mul p hR hZ q r x y)
  · change truncSHom p n 1 = 1
    exact (truncSHom p n).map_one
  · intro i x
    cases i with
    | zero => simpa [rawPDLevel] using
        restrictionTransport_d_zero p hR hZ (n := n) x
    | succ q => simpa [rawPDLevel] using
        restrictionTransport_d p hR hZ q x
  · intro x
    rfl

end DRW
