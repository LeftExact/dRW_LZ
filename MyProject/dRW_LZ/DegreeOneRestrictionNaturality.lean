import MyProject.dRW_LZ.FrobeniusTrunc
import MyProject.dRW_LZ.RestrictionLevelZero

noncomputable section

open WittVector

namespace DRW

universe u

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

noncomputable def restrictionOneFullLinear (n : ℕ) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S)
      (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n) (truncSHom p n)
  exact frobPDiff p hR hZ (n + 1) →ₗ[WittVector p S]
    frobPDiff p hR hZ n := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S)
      (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n) (truncSHom p n)
  refine
    { toFun := fun x => restrictionOne p hR hZ n x
      map_add' := by
        intro x y
        exact (restrictionOne p hR hZ n).map_add x y
      map_smul' := by
        intro c x
        change restrictionOne p hR hZ n
            ((WittVector.truncate (p := p) (R := S) (n + 1) c) • x) =
          (WittVector.truncate (p := p) (R := S) n c) •
            restrictionOne p hR hZ n x
        rw [(restrictionOne p hR hZ n).map_smul]
        change (truncSHom p n
            (WittVector.truncate (p := p) (R := S) (n + 1) c)) •
              restrictionOne p hR hZ n x =
            (WittVector.truncate (p := p) (R := S) n c) •
              restrictionOne p hR hZ n x
        congr 1
        exact TruncatedWittVector.truncate_wittVector_truncate (p := p)
          (R := S) (n := n) (m := n + 1) (Nat.le_succ n) c }

theorem restrictionOneFullLinear_nuFullRelative
    (n : ℕ) (z : WittVector p S) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  exact restrictionOneFullLinear p hR hZ n
        ((nuFullRelative (p := p) hR hZ (n + 1)).toDerivation z) =
      (nuFullRelative (p := p) hR hZ n).toDerivation z := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  unfold restrictionOneFullLinear nuFullRelative
  change restrictionOne p hR hZ n
      (universalPDDerivation (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (WittVector.truncate (p := p) (R := S) (n + 1) z)) =
    universalPDDerivation (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) (R := S) n z)
  rw [restrictionOne_d]
  congr 1
  exact TruncatedWittVector.truncate_wittVector_truncate (p := p)
    (R := S) (n := n) (m := n + 1) (Nat.le_succ n) z

theorem restrictionOneFullLinear_fnui
    (n : ℕ) (z : WittVector p S) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  exact restrictionOneFullLinear p hR hZ n
        (FrobeniusPD.fnui p hZ (nuFullRelative (p := p) hR hZ (n + 1)) z) =
      FrobeniusPD.fnui p hZ (nuFullRelative (p := p) hR hZ n) z := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  exact FrobeniusPD.fnui_map_linear p hZ
    (restrictionOneFullLinear p hR hZ n)
    (nuFullRelative (p := p) hR hZ (n + 1))
    (nuFullRelative (p := p) hR hZ n)
    (restrictionOneFullLinear_nuFullRelative p hR hZ n) z

theorem relativeTruncatedFnu_restriction
    (n : ℕ) (x : TruncatedWittVector p (n + 2) S) : by
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  exact restrictionOneFullLinear p hR hZ n
      (relativeTruncatedFnu hR hZ (n + 1) x) =
    relativeTruncatedFnu hR hZ n
      (TruncatedWittVector.truncate (p := p) (R := S)
        (Nat.le_succ (n + 1)) x) := by
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  unfold relativeTruncatedFnu truncatedFnu
  rw [restrictionOneFullLinear_fnui p hR hZ n x.out]
  apply fnui_eq_of_truncate_eq hZ n
    (nuFullRelative (p := p) hR hZ n)
    (nuFullRelative_zero_of_truncate_zero (p := p) hR hZ n)
  calc
    WittVector.truncate (p := p) (R := S) (n + 1) x.out =
        TruncatedWittVector.truncate (p := p) (R := S)
          (Nat.le_succ (n + 1)) x := by
      exact (truncate_out (p := p) (S := S)
        (Nat.le_succ (n + 1)) x).symm
    _ = WittVector.truncate (p := p) (R := S) (n + 1)
        (TruncatedWittVector.truncate (p := p) (R := S)
          (Nat.le_succ (n + 1)) x).out := by
      exact (TruncatedWittVector.truncateFun_out _).symm

theorem restrictionOneFullLinear_apply (n : ℕ)
    (x : frobPDiff p hR hZ (n + 1)) :
    restrictionOneFullLinear p hR hZ n x = restrictionOne p hR hZ n x := by
  rfl

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_apply_universal
    (n : ℕ) (x : TruncatedWittVector p (n + 2) S) : by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  exact relativeFrobeniusDegreeOneMap hZ hR (n + 1)
      (universalPDDerivation (TruncatedWittVector p (n + 2) R)
        (truncVerschiebungIdealPD (n + 2) hZ) x) =
    relativeTruncatedFnu hR hZ (n + 1) x := by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p (n + 0) S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ (n + 1)) := frobModuleInst p hR hZ (n + 1)
  letI : Module (WittVector p S) (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (WittVector.truncate (p := p) (R := S) (n + 1))
  letI : Module (TruncatedWittVector p (n + 2) R)
      (frobPDiff p hR hZ (n + 1)) :=
    Module.compHom (frobPDiff p hR hZ (n + 1))
      (algebraMap (TruncatedWittVector p (n + 2) R)
        (TruncatedWittVector p (n + 2) S))
  letI : IsScalarTower (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) (frobPDiff p hR hZ (n + 1)) :=
    IsScalarTower.of_compHom
      (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ (n + 1))
  unfold relativeFrobeniusDegreeOneMap
  convert (@PDDerivation.toLinearMap_apply
      (TruncatedWittVector p (n + 2) S) _
      (TruncatedWittVector p (n + 2) R) _
      (truncatedWittAlg p hR hZ (n + 2))
      (truncVerschiebungIdeal (n + 2) hZ)
      (truncVerschiebungIdealPD (n + 2) hZ)
      (frobPDiff p hR hZ (n + 1)) _
      (frobModuleInst p hR hZ (n + 1))
      (Module.compHom (frobPDiff p hR hZ (n + 1))
        (algebraMap (TruncatedWittVector p (n + 2) R)
          (TruncatedWittVector p (n + 2) S)))
      (IsScalarTower.of_compHom
        (TruncatedWittVector p (n + 2) R)
        (TruncatedWittVector p (n + 2) S)
        (frobPDiff p hR hZ (n + 1)))
      (relativeTruncatedFnuPDDerivation hZ hR (n + 1))
      x) using 1 <;> rfl

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_apply_universal'
    (n : ℕ) (x : TruncatedWittVector p (n + 1) S) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  exact relativeFrobeniusDegreeOneMap hZ hR n
      (universalPDDerivation (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (n + 1) hZ) x) =
    relativeTruncatedFnu hR hZ n x := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (WittVector.truncate (p := p) (R := S) n)
  letI : Module (TruncatedWittVector p (n + 1) R)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (algebraMap (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S))
  letI : IsScalarTower (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) :=
    IsScalarTower.of_compHom
      (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n)
  unfold relativeFrobeniusDegreeOneMap
  convert (@PDDerivation.toLinearMap_apply
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p (n + 1) R) _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (frobPDiff p hR hZ n) _
      (frobModuleInst p hR hZ n)
      (Module.compHom (frobPDiff p hR hZ n)
        (algebraMap (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S)))
      (IsScalarTower.of_compHom
        (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n))
      (relativeTruncatedFnuPDDerivation hZ hR n) x) using 1 <;> rfl

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_restriction_d
    (n : ℕ) (x : TruncatedWittVector p (n + 2) S) : by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  exact restrictionOne p hR hZ n
      (relativeFrobeniusDegreeOneMap hZ hR (n + 1)
        (universalPDDerivation (TruncatedWittVector p (n + 2) R)
          (truncVerschiebungIdealPD (n + 2) hZ) x)) =
    relativeFrobeniusDegreeOneMap hZ hR n
      (restrictionOne p hR hZ (n + 1)
        (universalPDDerivation (TruncatedWittVector p (n + 2) R)
          (truncVerschiebungIdealPD (n + 2) hZ) x)) := by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  rw [relativeFrobeniusDegreeOneMap_apply_universal p hR hZ n x]
  rw [restrictionOne_d]
  rw [relativeFrobeniusDegreeOneMap_apply_universal' p hR hZ n
    (truncSHom p (n + 1) x)]
  calc
    restrictionOne p hR hZ n
        (relativeTruncatedFnu hR hZ (n + 1) x) =
        restrictionOneFullLinear p hR hZ n
          (relativeTruncatedFnu hR hZ (n + 1) x) := by
      symm
      exact restrictionOneFullLinear_apply p hR hZ n
        (relativeTruncatedFnu hR hZ (n + 1) x)
    _ = relativeTruncatedFnu hR hZ n
        (TruncatedWittVector.truncate (p := p) (R := S)
          (Nat.le_succ (n + 1)) x) :=
      relativeTruncatedFnu_restriction p hR hZ n x
    _ = relativeTruncatedFnu hR hZ n (truncSHom p (n + 1) x) := by
      rfl

theorem restrictionOne_smul
    (n : ℕ) (c : TruncatedWittVector p (n + 1) S)
    (y : frobPDiff p hR hZ (n + 1)) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  exact restrictionOne p hR hZ n (c • y) =
    truncSHom p n c • restrictionOne p hR hZ n y := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  exact (restrictionOne p hR hZ n).map_smul c y

theorem relativeFrobeniusDegreeOneMap_smul
    (n : ℕ) (c : TruncatedWittVector p (n + 1) S)
    (y : frobPDiff p hR hZ (n + 1)) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  exact relativeFrobeniusDegreeOneMap hZ hR n (c • y) =
    TruncatedWittVector.truncFrobenius n c •
      relativeFrobeniusDegreeOneMap hZ hR n y := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  exact (relativeFrobeniusDegreeOneMap hZ hR n).map_smul c y

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_restriction
    (n : ℕ) (v : frobPDiff p hR hZ (n + 2)) : by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 2) S)
      (TruncatedWittVector p (n + 1) S) := frobAlgebra p (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ (n + 1)) := frobModuleInst p hR hZ (n + 1)
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      ((algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S)).comp
        (algebraMap (TruncatedWittVector p (n + 2) S)
          (TruncatedWittVector p (n + 1) S)))
  exact restrictionOne p hR hZ n
      (relativeFrobeniusDegreeOneMap hZ hR (n + 1) v) =
    relativeFrobeniusDegreeOneMap hZ hR n
      (restrictionOne p hR hZ (n + 1) v) := by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 2) S)
      (TruncatedWittVector p (n + 1) S) := frobAlgebra p (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ (n + 1)) := frobModuleInst p hR hZ (n + 1)
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      ((algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S)).comp
        (algebraMap (TruncatedWittVector p (n + 2) S)
          (TruncatedWittVector p (n + 1) S)))
  let B := TruncatedWittVector p (n + 2) S
  have htop : v ∈ (⊤ : Submodule B (frobPDiff p hR hZ (n + 2))) := trivial
  rw [← span_universalPDDerivation] at htop
  refine Submodule.span_induction (p := fun y _ =>
    restrictionOne p hR hZ n
      (relativeFrobeniusDegreeOneMap hZ hR (n + 1) y) =
      relativeFrobeniusDegreeOneMap hZ hR n
        (restrictionOne p hR hZ (n + 1) y)) ?_ ?_ ?_ ?_ htop
  · rintro y ⟨x, rfl⟩
    exact relativeFrobeniusDegreeOneMap_restriction_d p hR hZ n x
  · simp
  · intro x y _ _ hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro c y _ hy
    rw [relativeFrobeniusDegreeOneMap_smul p hR hZ (n + 1) c y,
      restrictionOne_smul p hR hZ n
        (TruncatedWittVector.truncFrobenius (n + 1) c)
        (relativeFrobeniusDegreeOneMap hZ hR (n + 1) y),
      restrictionOne_smul p hR hZ (n + 1) c y,
      relativeFrobeniusDegreeOneMap_smul p hR hZ n
        (truncSHom p (n + 1) c)
        (restrictionOne p hR hZ (n + 1) y)]
    change truncSHom p n (TruncatedWittVector.truncFrobenius (n + 1) c) •
        restrictionOne p hR hZ n
          (relativeFrobeniusDegreeOneMap hZ hR (n + 1) y) =
      TruncatedWittVector.truncFrobenius n (truncSHom p (n + 1) c) •
        relativeFrobeniusDegreeOneMap hZ hR n
          (restrictionOne p hR hZ (n + 1) y)
    rw [show truncSHom p n (TruncatedWittVector.truncFrobenius (n + 1) c) =
        TruncatedWittVector.truncFrobenius n (truncSHom p (n + 1) c) by
      change TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) (TruncatedWittVector.truncFrobenius (n + 1) c) =
        TruncatedWittVector.truncFrobenius n
          (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
            (Nat.le_succ (n + 1)) c)
      exact truncFrobenius_truncate n c, hy]

theorem frobeniusDegreeOneData'_restriction
    (n : ℕ) (v : frobPDiff p hR hZ (n + 2)) : by
  letI : Algebra (TruncatedWittVector p (n + 2) R)
      (TruncatedWittVector p (n + 2) S) := truncatedWittAlg p hR hZ (n + 2)
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 2) S)
      (TruncatedWittVector p (n + 1) S) := frobAlgebra p (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 2) S)
      (frobPDiff p hR hZ (n + 1)) := frobModuleInst p hR hZ (n + 1)
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  exact restrictionOne p hR hZ n
      ((frobeniusDegreeOneData' hR hZ (n + 1)).map v) =
    (frobeniusDegreeOneData' hR hZ n).map
      (restrictionOne p hR hZ (n + 1) v) := by
  exact relativeFrobeniusDegreeOneMap_restriction p hR hZ n v

#check restrictionOneFullLinear
#check restrictionOneFullLinear_nuFullRelative
#check restrictionOneFullLinear_fnui

end DRW
