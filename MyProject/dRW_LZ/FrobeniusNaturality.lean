import MyProject.dRW_LZ.FrobeniusCrossDefs
import MyProject.Witt_n.TruncatedFV

/-!
# Naturality of the truncated Frobenius with the cross algebra map

`frobAlgCross` : the truncated Frobenius `W_{n+1}(S) → W_n(S)` is natural
with respect to the cross algebra map `W_n(R) → W_n(S)`.  This is the
base-semilinearity ingredient for the degree-one Frobenius derivation
(Prop. 4.11 machinery, milestone M6b).
-/

open DRW DRWWittVector WittVector

universe u

variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- Unfolding helper: truncated Frobenius via `.out`. -/
theorem frobUnfold (n : ℕ) (b : TruncatedWittVector p (n+1) R) :
    DRW.truncFrobeniusRingHom p n b
      = WittVector.truncate (p := p) n
          (WittVector.frobenius (p := p) (R := R) b.out) := rfl

set_option maxHeartbeats 900000 in
/-- The truncated Frobenius is natural for the cross algebra map. -/
theorem frobAlgCross (n : ℕ) (a : TruncatedWittVector p (n+1) R) :
    DRW.truncFrobeniusRingHom p n
        (DRW.truncatedAlgMapCross p hR hZ (n+1) a)
      = DRW.truncatedAlgMapCross p hR hZ n
          (DRW.truncFrobeniusRingHom p n a) := by
  have hkey : ∀ b : WittVector p R,
      WittVector.frobenius (p := p) (R := S)
          (WittVector.map (algebraMap R S : R →+* S) b)
        = WittVector.map (algebraMap R S : R →+* S)
            (WittVector.frobenius (p := p) (R := R) b) := fun b =>
    (WittVector.IsPoly.map (WittVector.frobenius_isPoly p)
      (algebraMap R S : R →+* S) b).symm
  have ha : (WittVector.truncate (p := p) (n+1)) a.out = a :=
    TruncatedWittVector.truncateFun_out a
  rw [frobUnfold, frobUnfold]
  rw [show (DRW.truncatedAlgMapCross p hR hZ (n+1)) a
        = (WittVector.truncate (p := p) (n+1))
            (WittVector.map (algebraMap R S : R →+* S) a.out) from
      (DRW.algCross_comp_wittTruncate p hR hZ (n+1) a.out) ▸ rfl]
  rw [show (WittVector.truncate (p := p) (n+1))
        (WittVector.map (algebraMap R S : R →+* S) a.out)
      = (WittVector.truncateFun (n+1)
          (WittVector.map (algebraMap R S : R →+* S) a.out) :
        TruncatedWittVector p (n+1) S) from rfl,
    frobTruncKey (p := p) (R := S) n
        (WittVector.map (algebraMap R S : R →+* S) a.out), hkey]
  rw [show (DRW.truncatedAlgMapCross p hR hZ n)
        ((WittVector.truncate (p := p) n)
          (WittVector.frobenius (p := p) (R := R) a.out))
      = (WittVector.truncate (p := p) n)
          (WittVector.map (algebraMap R S : R →+* S)
            (WittVector.frobenius (p := p) (R := R) a.out)) from
      DRW.algCross_comp_wittTruncate p hR hZ n
        (WittVector.frobenius (p := p) (R := R) a.out)]
