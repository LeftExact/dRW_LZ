import MyProject.dRW_LZ.RelativeDRWInitialFrobeniusAll

/-
namespace DRW

noncomputable section

universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- Degree-one Frobenius compatibility on the Verschiebung generators. -/
set_option maxHeartbeats 1000000 in
theorem rawFactorDegreeOneLinear_frobenius_on_V
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (φ.map (frobUD p hR hZ (n + 1)
          (TruncatedWittVector.truncVerschiebung n ξ))) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (frobUD p hR hZ (n + 1)
          (TruncatedWittVector.truncVerschiebung n ξ))) := by
  have hcontract := φ.contract.1 ξ
  rw [hcontract]
  rw [rawFactorDegreeOneLinear_apply]
  rw [rawFactorDegreeOneLinear_apply]
  rw [← E.V_scalar]
  exact E.FdV (E.scalar n ξ)

/-! The degree-one Frobenius square on an arbitrary Witt generator. -/

set_option maxHeartbeats 10000000 in
theorem rawFactorDegreeOneLinear_frobenius
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (φ.map (frobUD p hR hZ (n + 1) b)) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (frobUD p hR hZ (n + 1) b)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hdecomp := DRWWittVector.truncated_teich_vers_decomp n b
  rw [hdecomp, TruncatedWittVector.truncFrobenius_add]
  simp only [frobUD]
  rw [universalPDDerivation_add, map_add φ.map]
  rw [rawFactorDegreeOneLinear_apply, rawFactorDegreeOneLinear_apply]
  rw [rawFactorDegreeOneLinear_apply, rawFactorDegreeOneLinear_apply]
  rw [φ.contract.2]
  rw [E.F_add]
  rw [← E.FdTeich]
  rw [← E.F_smul]
  rw [rawFactorDegreeOneLinear_frobenius_on_V]
  rw [E.F_smul]
  rw [← E.V_scalar]
  exact E.FdV (E.scalar n
    (WittVector.truncate (p := p) n
      (DRWWittVector.wittShift b.out)))

/-! The preceding generator identity extends to the full degree-one module. -/

set_option maxHeartbeats 12000000 in
theorem rawFactorDegreeOneLinear_frobenius_all
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : frobPDiff p hR hZ (n + 1))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n) (φ.map x) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) x) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ (n + 1))) := trivial
  rw [← span_universalPDDerivation] at htop
  refine Submodule.span_induction (p := fun y _ =>
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n) (φ.map y) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) y)) ?_ ?_ ?_ ?_ htop
  · rintro y ⟨b, rfl⟩
    exact rawFactorDegreeOneLinear_frobenius E n hR hZ T φ b
  · simp
  · intro y z _ _ hy hz
    rw [map_add, LinearMap.map_add, map_add, E.F_add, hy, hz]
  · intro c y _ hy
    rw [map_smul, LinearMap.map_smul, hy, LinearMap.map_smul, E.F_smul]

end

end DRW
-/
