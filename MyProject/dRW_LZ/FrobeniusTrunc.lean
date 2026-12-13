import MyProject.dRW_LZ.FrobeniusPD
import MyProject.dRW_LZ.FrobeniusPDAdd
import MyProject.dRW_LZ.FrobeniusCrossDefs
import MyProject.dRW_LZ.FrobeniusNaturality
import MyProject.dRW_LZ.PDLinearQuotient
import MyProject.dRW_LZ.FrobeniusDegreeOneData

/-!
# The truncated Frobenius degree-one map (M6b)

We construct the degree-one Frobenius map
`φ : frobPDiff(n+1) →ₗ[W_{n+1}(S)] frobPDiff(n)` (Frobenius-twisted scalars)
satisfying the two contract identities.
-/

open DRW DRWWittVector WittVector FrobeniusPD

universe u

variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

namespace DRW

/-! A later M6 proof can use `LinearMap.factorThroughQuotient` to descend a
linear representative map once it proves that the truncation kernel is killed.
This declaration records that the required descent is available in this file's
namespace, without choosing a representative of a truncated Witt vector. -/

noncomputable def factorPDMap_of_kernel
    {A M N : Type u} [Ring A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N]
    (I : Submodule A M) (f : M →ₗ[A] N)
    (hI : ∀ x, x ∈ I → f x = 0) : M ⧸ I →ₗ[A] N :=
  LinearMap.factorThroughQuotient I f hI

/-- Every truncated V-ideal element is the truncation of a full one. -/
theorem truncIdealMemFull {SS : Type u} [CommRing SS]
    (hSS : forall m : Nat, Nat.Coprime p m -> IsUnit (m : SS))
    (n : Nat) (b : verschiebungIdeal p SS) :
    (WittVector.truncate (p := p) n : WittVector p SS →+* _) b.val
      ∈ truncVerschiebungIdeal n hSS := by
  rw [truncVerschiebungIdeal_mem]
  exact ⟨b.val, b.property, rfl⟩

/-- Truncating the full-level gamma gives the truncated gamma of the truncation. -/
theorem truncGammaFull {SS : Type u} [CommRing SS]
    (hSS : forall m : Nat, Nat.Coprime p m -> IsUnit (m : SS))
    (n m : Nat) (b : verschiebungIdeal p SS) :
    (WittVector.truncate (p := p) n : WittVector p SS →+* _)
        ((verschiebungIdealPD p SS hSS).gamma (m + 1) b) =
      (truncVerschiebungIdealPD n hSS).gamma (m + 1)
        ⟨(WittVector.truncate (p := p) n) b.val,
          truncIdealMemFull hSS n b⟩ := by
  show WittVector.truncate n
    (gammaVerschiebung p hSS (m + 1) b) = _
  show WittVector.truncate n
    (gammaVerschiebung p hSS (m + 1) b) =
    WittVector.truncate n
      (gammaVerschiebung p hSS (m + 1)
        (truncRep ⟨(WittVector.truncate (p := p) n) b.val,
          truncIdealMemFull hSS n b⟩))
  apply gammaVerschiebung_truncate_eq
  rw [truncRep_spec']

/-! The relative version of the full-level pullback derivation.  Its target is
the relative level-`n` PD differential, and its full Witt-module structure is
the pullback along `W(S) → W_n(S)`. -/

set_option maxHeartbeats 40000000 in
noncomputable def nuFullRelative (n : ℕ) :
    by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : Algebra ℤ (WittVector p S) := inferInstance
  letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  exact PDDerivation ℤ (verschiebungIdealPD p S hZ) (frobPDiff p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : Algebra ℤ (WittVector p S) := inferInstance
  letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  have ht_ideal : ∀ (b : verschiebungIdeal p S),
      WittVector.truncate n b.val ∈ truncVerschiebungIdeal n hZ := by
    intro b
    rw [truncVerschiebungIdeal_mem]
    exact ⟨b.val, b.property, rfl⟩
  have ht_gamma : ∀ (m : ℕ) (b : verschiebungIdeal p S),
      WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma (m + 1) b) =
        (truncVerschiebungIdealPD n hZ).gamma (m + 1)
          ⟨WittVector.truncate n b.val, ht_ideal b⟩ := by
    intro m b
    exact truncGammaFull hZ n m b
  let D : Derivation ℤ (WittVector p S) (frobPDiff p hR hZ n) := {
    toFun := fun x => universalPDDerivation
      (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) (R := S) n x)
    map_add' := by intro x y; simp [map_add]
    map_smul' := by
      intro z x
      have hz : WittVector.truncate (p := p) (R := S) n (z • x) =
          z • WittVector.truncate (p := p) (R := S) n x := by
        exact map_zsmul (WittVector.truncate (p := p) (R := S) n) z x
      rw [hz]
      exact map_zsmul
        (universalPDDerivation
          (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)) z
        (WittVector.truncate n x)
    map_one_eq_zero' := by
      change universalPDDerivation
          (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n (1 : WittVector p S)) = 0
      rw [map_one]
      exact universalPDDerivation_one_eq_zero
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD n hZ)
    leibniz' := by
      intro x y
      change universalPDDerivation
          (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n (x * y)) =
        x • universalPDDerivation
          (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n y) +
        y • universalPDDerivation
          (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n x)
      rw [map_mul]
      rw [universalPDDerivation_leibniz
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD n hZ)
        (WittVector.truncate n x) (WittVector.truncate n y)]
      rfl
  }
  refine { toDerivation := D, pd := ?_ }
  intro b m
  dsimp [D]
  change universalPDDerivation
      (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate n
        ((verschiebungIdealPD p S hZ).gamma (m + 1) b)) =
    WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma m b) •
      universalPDDerivation
        (A := TruncatedWittVector p n R) (γ := truncVerschiebungIdealPD n hZ)
        (WittVector.truncate n b.val)
  have hgm : WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma m b) =
      (truncVerschiebungIdealPD n hZ).gamma m
        ⟨WittVector.truncate n b.val, ht_ideal b⟩ := by
    cases m with
    | zero => simp [PDStructure.gamma_zero]
    | succ k => exact ht_gamma k b
  rw [ht_gamma m b, hgm]
  exact universalPDDerivation_pd
    (A := TruncatedWittVector p n R)
    (γ := truncVerschiebungIdealPD n hZ)
    ⟨WittVector.truncate n b.val, ht_ideal b⟩ m

theorem nuFullRelative_zero_of_truncate_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (z : WittVector p S)
    (hz : WittVector.truncate (p := p) n z = 0) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
      IsScalarTower.of_algebraMap_smul (fun z x =>
        Int.cast_smul_eq_zsmul (WittVector p S) z x)
    (nuFullRelative hR hZ n).toDerivation z = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  change universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) (R := S) n z) = 0
  rw [hz, map_zero]

theorem nuFullRelative_base_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (a : WittVector p R) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
      IsScalarTower.of_algebraMap_smul (fun z x =>
        Int.cast_smul_eq_zsmul (WittVector p S) z x)
    (nuFullRelative hR hZ n).toDerivation
        (WittVector.map (algebraMap R S : R →+* S) a) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S) (frobPDiff p hR hZ n) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  change universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) (R := S) n
        (WittVector.map (algebraMap R S : R →+* S) a)) = 0
  rw [← algCross_comp_wittTruncate p hR hZ n a]
  exact universalPDDerivation_algebraMap
    (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ)
    (WittVector.truncate (p := p) n a)

theorem wittTail_map
    {T : Type u} [CommRing T] (f : S →+* T) (z : WittVector p S) :
    DRW.FrobeniusPD.wittTail p (WittVector.map f z) =
      WittVector.map f (DRW.FrobeniusPD.wittTail p z) := by
  apply WittVector.ext
  intro i
  simp [DRW.FrobeniusPD.wittTail_coeff]

theorem fnui_map_zero_of_derivation_map_zero
    {T : Type u} [CommRing T]
    {M : Type u} [AddCommGroup M] [Module (WittVector p T) M]
    (hZT : ∀ m, Nat.Coprime p m → IsUnit (m : T))
    (ν : PDDerivation ℤ (verschiebungIdealPD p T hZT) M)
    (f : S →+* T) (hbase : ∀ z : WittVector p S,
      ν.toDerivation (WittVector.map f z) = 0)
    (z : WittVector p S) :
    FrobeniusPD.fnui p hZT ν (WittVector.map f z) = 0 := by
  unfold FrobeniusPD.fnui
  have hcoeff : (WittVector.map f z).coeff 0 = f (z.coeff 0) := by
    simp
  have htail := wittTail_map f z
  rw [hcoeff, ← WittVector.map_teichmuller, htail]
  rw [hbase, hbase]
  simp

theorem fullFrobenius_smul_eq_truncated
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (a : TruncatedWittVector p (n + 1) S)
    (m : frobPDiff p hR hZ n) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : Algebra (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) := frobAlgebra p n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n) :=
      Module.compHom (frobPDiff p hR hZ n)
        (algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S))
    WittVector.frobenius (p := p) (R := S) a.out • m = a • m := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (algebraMap (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S))
  change WittVector.truncate (p := p) n
      (WittVector.frobenius (p := p) (R := S) a.out) • m = a • m
  rw [show WittVector.truncate (p := p) n
      (WittVector.frobenius (p := p) (R := S) a.out) =
        TruncatedWittVector.truncFrobenius (p := p) n a by
    rw [truncate_frobenius p n a.out]
    exact congrArg (TruncatedWittVector.truncFrobenius (p := p) n)
      (TruncatedWittVector.truncateFun_out a)]
  rfl

theorem relative_full_smul_eq_of_truncate_eq
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (u v : WittVector p S)
    (h : WittVector.truncate (p := p) n u =
      WittVector.truncate (p := p) n v)
    (m : frobPDiff p hR hZ n) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    u • m = v • m := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  change WittVector.truncate (p := p) n u • m =
    WittVector.truncate (p := p) n v • m
  rw [h]

theorem gamma_frobenius_truncate_eq
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n m : ℕ) (b : truncVerschiebungIdeal (n + 1) hZ) :
    WittVector.truncate (p := p) n
        (WittVector.frobenius (p := p) (R := S)
          (gammaVerschiebung p hZ m (truncRep b))) =
      WittVector.truncate (p := p) n
        (WittVector.frobenius (p := p) (R := S)
          ((truncVerschiebungIdealPD (n + 1) hZ).gamma m b :
            TruncatedWittVector p (n + 1) S).out) := by
  let c : TruncatedWittVector p (n + 1) S :=
    (truncVerschiebungIdealPD (n + 1) hZ).gamma m b
  calc
    WittVector.truncate (p := p) n
        (WittVector.frobenius (p := p) (R := S)
          (gammaVerschiebung p hZ m (truncRep b))) =
        TruncatedWittVector.truncFrobenius (p := p) n
          (WittVector.truncate (p := p) (n + 1)
            (gammaVerschiebung p hZ m (truncRep b))) :=
      truncate_frobenius p n (gammaVerschiebung p hZ m (truncRep b))
    _ = TruncatedWittVector.truncFrobenius (p := p) n c := by
      dsimp [c, truncVerschiebungIdealPD, truncGammaVerschiebung]
    _ = WittVector.truncate (p := p) n
        (WittVector.frobenius (p := p) (R := S) c.out) := by
      calc
        TruncatedWittVector.truncFrobenius (p := p) n c =
            TruncatedWittVector.truncFrobenius (p := p) n
              (WittVector.truncate (p := p) (n + 1) c.out) :=
          congrArg (TruncatedWittVector.truncFrobenius (p := p) n)
            (TruncatedWittVector.truncateFun_out c).symm
        _ = WittVector.truncate (p := p) n
            (WittVector.frobenius (p := p) (R := S) c.out) :=
          (truncate_frobenius p n c.out).symm

/-- Key truncation lemma for wittTail. -/
theorem truncate_tail_of_truncate_succ {SS : Type u} [CommRing SS]
    (n : ℕ) (z : WittVector p SS) (hz : WittVector.truncate (p := p) (n+1) z = 0) :
    truncSHom p n (WittVector.truncate (p := p) (n+1) (DRW.FrobeniusPD.wittTail p z)) = 0 := by
  have hzcoeff : ∀ k : ℕ, k ≤ n → z.coeff k = 0 := by
    intro k hk
    have := congrArg (fun w => TruncatedWittVector.coeff ⟨k, by omega⟩ w) hz
    simpa [WittVector.coeff_truncate] using this
  show (TruncatedWittVector.truncate (p := p) (R := SS) (n := n) (m := n + 1)
      (Nat.le_succ n)) (WittVector.truncate (p := p) (n+1) (DRW.FrobeniusPD.wittTail p z)) = 0
  have hcomp := DFunLike.congr_fun
    (TruncatedWittVector.truncate_comp_wittVector_truncate
      (p := p) (R := SS) (n := n) (m := n + 1) (Nat.le_succ n))
    (DRW.FrobeniusPD.wittTail p z)
  simp only [RingHom.comp_apply] at hcomp
  rw [hcomp]
  apply TruncatedWittVector.ext
  intro j
  simp only [WittVector.coeff_truncate, DRW.FrobeniusPD.wittTail_coeff,
    TruncatedWittVector.coeff_zero]
  exact hzcoeff (j.val + 1) (by omega)

theorem fnui_absDerivationToLevel_zero_of_truncate_succ_zero
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (z : WittVector p S)
    (hz : WittVector.truncate (p := p) (n + 1) z = 0) :
    letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) := inferInstance
    letI : Module (WittVector p S)
        (PDDifferential (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ)) :=
      pullModule (B₂ := WittVector p S)
        (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : IsScalarTower ℤ (WittVector p S)
        (PDDifferential (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ)) :=
      IsScalarTower.of_algebraMap_smul (fun z x =>
        Int.cast_smul_eq_zsmul (WittVector p S) z x)
    FrobeniusPD.fnui p hZ (absDerivationToLevel p hZ n) z = 0 := by
  letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) := inferInstance
  letI : Module (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    pullModule (B₂ := WittVector p S)
      (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  unfold FrobeniusPD.fnui
  have hz0 : z.coeff 0 = 0 := by
    have h := congrArg
      (fun w => TruncatedWittVector.coeff ⟨0, by omega⟩ w) hz
    simpa [WittVector.coeff_truncate] using h
  have htail := truncate_tail_of_truncate_succ (p := p) n z hz
  change (TruncatedWittVector.truncate (p := p) (R := S)
      (n := n) (m := n + 1) (Nat.le_succ n))
      (WittVector.truncate (p := p) (n + 1)
        (DRW.FrobeniusPD.wittTail p z)) = 0 at htail
  have htail' : WittVector.truncate (p := p) n
      (DRW.FrobeniusPD.wittTail p z) = 0 := by
    simpa [truncSHom] using htail
  have htail_zero := absDerivationToLevel_zero_of_truncate_zero
    (p := p) (hZ := hZ) n
    (DRW.FrobeniusPD.wittTail p z) htail'
  rw [hz0, teichmuller_zero]
  simp only [map_zero]
  simp [htail_zero, Nat.Prime.one_lt (Fact.out : Nat.Prime p)]

theorem fnui_zero_of_truncate_succ_zero
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (z : WittVector p S)
    (hz : WittVector.truncate (p := p) (n + 1) z = 0) :
    FrobeniusPD.fnui p hZ ν z = 0 := by
  unfold FrobeniusPD.fnui
  have hz0 : z.coeff 0 = 0 := by
    have h := congrArg
      (fun w => TruncatedWittVector.coeff ⟨0, by omega⟩ w) hz
    simpa [WittVector.coeff_truncate] using h
  have htail := truncate_tail_of_truncate_succ (p := p) n z hz
  change (TruncatedWittVector.truncate (p := p) (R := S)
      (n := n) (m := n + 1) (Nat.le_succ n))
      (WittVector.truncate (p := p) (n + 1)
        (DRW.FrobeniusPD.wittTail p z)) = 0 at htail
  have htail' : WittVector.truncate (p := p) n
      (DRW.FrobeniusPD.wittTail p z) = 0 := by
    simpa [truncSHom] using htail
  have htail_zero := hν (DRW.FrobeniusPD.wittTail p z) htail'
  rw [hz0, teichmuller_zero]
  simp [htail_zero, Nat.Prime.one_lt (Fact.out : Nat.Prime p)]

theorem fnui_eq_of_truncate_eq
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (a b : WittVector p S)
    (hab : WittVector.truncate (p := p) (n + 1) a =
      WittVector.truncate (p := p) (n + 1) b) :
    FrobeniusPD.fnui p hZ ν a = FrobeniusPD.fnui p hZ ν b := by
  have hz : WittVector.truncate (p := p) (n + 1) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have hzero := fnui_zero_of_truncate_succ_zero
    (p := p) hZ n ν hν (a - b) hz
  have hadd := FrobeniusPD.fnui_add p hZ ν (a - b) b
  rw [sub_add_cancel, hzero, zero_add] at hadd
  exact hadd

noncomputable def truncatedFnu
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (x : TruncatedWittVector p (n + 1) S) : M :=
  FrobeniusPD.fnui p hZ ν x.out

noncomputable def relativeTruncatedFnu
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  exact TruncatedWittVector p (n + 1) S → frobPDiff p hR hZ n := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  exact truncatedFnu hZ n (nuFullRelative hR hZ n)

theorem truncatedFnu_add
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (x y : TruncatedWittVector p (n + 1) S) :
    truncatedFnu hZ n ν (x + y) =
      truncatedFnu hZ n ν x + truncatedFnu hZ n ν y := by
  unfold truncatedFnu
  have hout : WittVector.truncate (p := p) (n + 1) (x + y).out =
      WittVector.truncate (p := p) (n + 1) (x.out + y.out) := by
    calc
      WittVector.truncate (p := p) (n + 1) (x + y).out = x + y :=
        TruncatedWittVector.truncateFun_out (x + y)
      _ = WittVector.truncate (p := p) (n + 1) x.out +
          WittVector.truncate (p := p) (n + 1) y.out := by
        exact (congrArg₂ (fun a b => a + b)
          (TruncatedWittVector.truncateFun_out x)
          (TruncatedWittVector.truncateFun_out y)).symm
      _ = WittVector.truncate (p := p) (n + 1) (x.out + y.out) := by
        rw [map_add]
  rw [fnui_eq_of_truncate_eq hZ n ν hν (x + y).out (x.out + y.out) hout]
  exact FrobeniusPD.fnui_add p hZ ν x.out y.out

theorem relativeTruncatedFnu_add
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (x y : TruncatedWittVector p (n + 1) S) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n (x + y) =
      relativeTruncatedFnu hR hZ n x + relativeTruncatedFnu hR hZ n y := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  exact truncatedFnu_add hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz) x y

set_option maxHeartbeats 40000000 in
theorem relativeTruncatedFnu_v
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (x : TruncatedWittVector p n S) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n
        (TruncatedWittVector.truncVerschiebung n x) =
      universalPDDerivation
        (A := TruncatedWittVector p n R)
        (γ := truncVerschiebungIdealPD n hZ) x := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  have hv : TruncatedWittVector.truncVerschiebung n x ∈
      truncVerschiebungIdeal (n + 1) hZ := by
    rw [truncVerschiebungIdeal_mem]
    exact ⟨WittVector.verschiebung x.out,
      ⟨x.out, rfl⟩, rfl⟩
  let b : truncVerschiebungIdeal (n + 1) hZ :=
    ⟨TruncatedWittVector.truncVerschiebung n x, hv⟩
  have hsame : WittVector.truncate (p := p) (n + 1) b.val.out =
      WittVector.truncate (p := p) (n + 1)
        (WittVector.verschiebung x.out) := by
    calc
      WittVector.truncate (p := p) (n + 1) b.val.out = b.val :=
        TruncatedWittVector.truncateFun_out b.val
      _ = WittVector.truncate (p := p) (n + 1)
          (WittVector.verschiebung x.out) := rfl
  unfold relativeTruncatedFnu truncatedFnu
  rw [fnui_eq_of_truncate_eq hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)
    b.val.out (WittVector.verschiebung x.out) hsame]
  rw [FrobeniusPD.fnui_V]
  change universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) (R := S) n x.out) = _
  exact congrArg
    (universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ))
    (TruncatedWittVector.truncateFun_out x)

set_option maxHeartbeats 40000000 in
theorem relativeTruncatedFnu_teichmuller_full
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (a : S) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a)) =
      (WittVector.teichmuller p a) ^ (p - 1) •
        (nuFullRelative hR hZ n).toDerivation
          (WittVector.teichmuller p a) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  unfold relativeTruncatedFnu truncatedFnu
  rw [fnui_eq_of_truncate_eq hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)
    (WittVector.truncate (p := p) (n + 1)
      (WittVector.teichmuller p a)).out
    (WittVector.teichmuller p a)
    (TruncatedWittVector.truncateFun_out _)]
  exact FrobeniusPD.fnui_teichmuller p hZ
    (nuFullRelative hR hZ n) a

theorem relativeTruncatedFnu_base_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n
        (truncatedAlgMapCross p hR hZ (n + 1) a) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  have hout : WittVector.truncate (p := p) (n + 1)
      (truncatedAlgMapCross p hR hZ (n + 1) a).out =
      WittVector.truncate (p := p) (n + 1)
        (WittVector.map (algebraMap R S : R →+* S) a.out) := by
    calc
      WittVector.truncate (p := p) (n + 1)
          (truncatedAlgMapCross p hR hZ (n + 1) a).out =
          truncatedAlgMapCross p hR hZ (n + 1) a :=
        TruncatedWittVector.truncateFun_out _
      _ = truncatedAlgMapCross p hR hZ (n + 1)
          (WittVector.truncate (p := p) (n + 1) a.out) := by
        exact congrArg (truncatedAlgMapCross p hR hZ (n + 1))
          (TruncatedWittVector.truncateFun_out a).symm
      _ = WittVector.truncate (p := p) (n + 1)
          (WittVector.map (algebraMap R S : R →+* S) a.out) := by
        exact algCross_comp_wittTruncate p hR hZ (n + 1) a.out
  unfold relativeTruncatedFnu truncatedFnu
  rw [fnui_eq_of_truncate_eq hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)
    (truncatedAlgMapCross p hR hZ (n + 1) a).out
    (WittVector.map (algebraMap R S : R →+* S) a.out) hout]
  exact fnui_map_zero_of_derivation_map_zero hZ
    (nuFullRelative hR hZ n) (algebraMap R S)
    (fun z => nuFullRelative_base_zero hR hZ n z) a.out

theorem relativeTruncatedFnu_rep
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (b : truncVerschiebungIdeal (n + 1) hZ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n b.val =
      FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n) (truncRep b).val := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  unfold relativeTruncatedFnu truncatedFnu
  apply fnui_eq_of_truncate_eq hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)
  calc
    WittVector.truncate (p := p) (n + 1) b.val.out = b.val :=
      TruncatedWittVector.truncateFun_out b.val
    _ = WittVector.truncate (p := p) (n + 1) (truncRep b).val :=
      (truncRep_spec' b).symm

theorem truncatedFnu_zero
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0) :
    truncatedFnu hZ n ν (0 : TruncatedWittVector p (n + 1) S) = 0 := by
  unfold truncatedFnu
  apply fnui_zero_of_truncate_succ_zero hZ n ν hν
  exact TruncatedWittVector.truncateFun_out 0

theorem truncatedFnu_neg
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (x : TruncatedWittVector p (n + 1) S) :
    truncatedFnu hZ n ν (-x) = -truncatedFnu hZ n ν x := by
  have hout : WittVector.truncate (p := p) (n + 1) (-x).out =
      WittVector.truncate (p := p) (n + 1) (-x.out) := by
    calc
      WittVector.truncate (p := p) (n + 1) (-x).out = -x :=
        TruncatedWittVector.truncateFun_out (-x)
      _ = -WittVector.truncate (p := p) (n + 1) x.out := by
        exact congrArg Neg.neg (TruncatedWittVector.truncateFun_out x).symm
      _ = WittVector.truncate (p := p) (n + 1) (-x.out) := by rw [map_neg]
  unfold truncatedFnu
  rw [fnui_eq_of_truncate_eq hZ n ν hν (-x).out (-x.out) hout]
  have hadd := FrobeniusPD.fnui_add p hZ ν x.out (-x.out)
  have hzero : FrobeniusPD.fnui p hZ ν x.out +
      FrobeniusPD.fnui p hZ ν (-x.out) = 0 := by
    rw [← hadd, add_neg_cancel, FrobeniusPD.fnui_zero]
  exact eq_neg_of_add_eq_zero_right hzero

theorem truncatedFnu_sub
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (x y : TruncatedWittVector p (n + 1) S) :
    truncatedFnu hZ n ν (x - y) =
      truncatedFnu hZ n ν x - truncatedFnu hZ n ν y := by
  calc
    truncatedFnu hZ n ν (x - y) = truncatedFnu hZ n ν (x + -y) := by
      rw [sub_eq_add_neg]
    _ = truncatedFnu hZ n ν x + truncatedFnu hZ n ν (-y) :=
      truncatedFnu_add hZ n ν hν x (-y)
    _ = truncatedFnu hZ n ν x + -truncatedFnu hZ n ν y := by
      rw [truncatedFnu_neg hZ n ν hν]
    _ = truncatedFnu hZ n ν x - truncatedFnu hZ n ν y := by
      rw [sub_eq_add_neg]

theorem truncatedFnu_mul
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (x y : TruncatedWittVector p (n + 1) S) :
    truncatedFnu hZ n ν (x * y) =
      WittVector.frobenius (p := p) (R := S) x.out •
          truncatedFnu hZ n ν y +
        WittVector.frobenius (p := p) (R := S) y.out •
          truncatedFnu hZ n ν x := by
  unfold truncatedFnu
  have hout : WittVector.truncate (p := p) (n + 1) (x * y).out =
      WittVector.truncate (p := p) (n + 1) (x.out * y.out) := by
    calc
      WittVector.truncate (p := p) (n + 1) (x * y).out = x * y :=
        TruncatedWittVector.truncateFun_out (x * y)
      _ = WittVector.truncate (p := p) (n + 1) x.out *
          WittVector.truncate (p := p) (n + 1) y.out := by
        exact (congrArg₂ (fun a b => a * b)
          (TruncatedWittVector.truncateFun_out x)
          (TruncatedWittVector.truncateFun_out y)).symm
      _ = WittVector.truncate (p := p) (n + 1) (x.out * y.out) := by
        rw [map_mul]
  rw [fnui_eq_of_truncate_eq hZ n ν hν (x * y).out (x.out * y.out) hout]
  exact FrobeniusPD.fnui_mul p hZ ν x.out y.out

theorem truncatedFnu_gamma_of_full
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n m : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (ξ : WittVector p S) :
    truncatedFnu hZ n ν
        (WittVector.truncate (p := p) (n + 1)
          (gammaVerschiebung p hZ (m + 1)
            ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩)) =
      FrobeniusPD.fnui p hZ ν
        (gammaVerschiebung p hZ (m + 1)
          ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) := by
  unfold truncatedFnu
  apply fnui_eq_of_truncate_eq hZ n ν hν
  exact TruncatedWittVector.truncateFun_out _

/- The same truncation argument for an arbitrary element of the full
Verschiebung ideal.  The representative need not be presented
definitionally as `verschiebung ξ`; its ideal membership already carries the
right PD structure. -/
theorem truncatedFnu_gamma_of_ideal
    {M : Type u} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n m : ℕ) (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (hν : ∀ z : WittVector p S,
      WittVector.truncate (p := p) n z = 0 → ν.toDerivation z = 0)
    (x : verschiebungIdeal p S) :
    truncatedFnu hZ n ν
        (WittVector.truncate (p := p) (n + 1)
          (gammaVerschiebung p hZ (m + 1) x)) =
      FrobeniusPD.fnui p hZ ν
        (gammaVerschiebung p hZ (m + 1) x) := by
  unfold truncatedFnu
  apply fnui_eq_of_truncate_eq hZ n ν hν
  exact TruncatedWittVector.truncateFun_out _

set_option maxHeartbeats 40000000 in
theorem relativeTruncatedFnu_gamma_of_full
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n m : ℕ) (ξ : verschiebungIdeal p S) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n
        (WittVector.truncate (p := p) (n + 1)
          (gammaVerschiebung p hZ (m + 1) ξ)) =
      WittVector.frobenius (p := p) (R := S)
          (gammaVerschiebung p hZ m ξ) •
        (nuFullRelative hR hZ n).toDerivation (rep p ξ) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  unfold relativeTruncatedFnu
  rw [truncatedFnu_gamma_of_ideal hZ n m (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz) ξ]
  have hrep : rep p
      (⟨WittVector.verschiebung (rep p ξ),
        ⟨rep p ξ, rfl⟩⟩ : verschiebungIdeal p S) = rep p ξ :=
    rep_verschiebung p (rep p ξ)
  simpa [gammaVerschiebung, hrep] using
    (FrobeniusPD.fnui_gamma p hZ (nuFullRelative hR hZ n)
      (rep p ξ) m)

set_option maxHeartbeats 40000000 in
theorem relativeTruncatedFnu_gamma_rep
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n m : ℕ) (b : truncVerschiebungIdeal (n + 1) hZ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    relativeTruncatedFnu hR hZ n
        ((truncVerschiebungIdealPD (n + 1) hZ).gamma (m + 1) b :
          TruncatedWittVector p (n + 1) S) =
      FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n)
        ((verschiebungIdealPD p S hZ).gamma (m + 1) (truncRep b)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  dsimp [truncVerschiebungIdealPD, truncGammaVerschiebung]
  change relativeTruncatedFnu hR hZ n
      (WittVector.truncate (p := p) (n + 1)
        (gammaVerschiebung p hZ (m + 1) (truncRep b))) =
    FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n)
      (gammaVerschiebung p hZ (m + 1) (truncRep b))
  calc
    _ = WittVector.frobenius (p := p) (R := S)
          (gammaVerschiebung p hZ m (truncRep b)) •
        (nuFullRelative hR hZ n).toDerivation (rep p (truncRep b)) :=
      relativeTruncatedFnu_gamma_of_full hZ hR n m (truncRep b)
    _ = FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n)
          (gammaVerschiebung p hZ (m + 1) (truncRep b)) := by
      symm
      have hrep : rep p
          (⟨WittVector.verschiebung (rep p (truncRep b)),
            ⟨rep p (truncRep b), rfl⟩⟩ : verschiebungIdeal p S) =
          rep p (truncRep b) :=
        rep_verschiebung p (rep p (truncRep b))
      simpa [gammaVerschiebung, hrep] using
        (FrobeniusPD.fnui_gamma p hZ (nuFullRelative hR hZ n)
          (rep p (truncRep b)) m)

set_option maxHeartbeats 40000000 in
theorem relativeTruncatedFnu_pd
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n m : ℕ) (b : truncVerschiebungIdeal (n + 1) hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : Algebra (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) := frobAlgebra p n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n) :=
      Module.compHom (frobPDiff p hR hZ n)
        (algebraMap (TruncatedWittVector p (n + 1) S)
          (TruncatedWittVector p n S))
    relativeTruncatedFnu hR hZ n
        ((truncVerschiebungIdealPD (n + 1) hZ).gamma (m + 1) b :
          TruncatedWittVector p (n + 1) S) =
      ((truncVerschiebungIdealPD (n + 1) hZ).gamma m b :
          TruncatedWittVector p (n + 1) S) •
        relativeTruncatedFnu hR hZ n b.val := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S))
  rw [relativeTruncatedFnu_gamma_rep hZ hR n m b]
  change FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n)
      (gammaVerschiebung p hZ (m + 1) (truncRep b)) = _
  have hrep : rep p
      (⟨WittVector.verschiebung (rep p (truncRep b)),
        ⟨rep p (truncRep b), rfl⟩⟩ : verschiebungIdeal p S) =
      rep p (truncRep b) :=
    rep_verschiebung p (rep p (truncRep b))
  have hgamma :
      FrobeniusPD.fnui p hZ (nuFullRelative hR hZ n)
          (gammaVerschiebung p hZ (m + 1) (truncRep b)) =
        WittVector.frobenius
            (gammaVerschiebung p hZ m (truncRep b)) •
          (nuFullRelative hR hZ n).toDerivation (rep p (truncRep b)) := by
    simpa [gammaVerschiebung, hrep] using
      (FrobeniusPD.fnui_gamma p hZ (nuFullRelative hR hZ n)
        (rep p (truncRep b)) m)
  rw [hgamma]
  have hnu : relativeTruncatedFnu hR hZ n b.val =
      (nuFullRelative hR hZ n).toDerivation (rep p (truncRep b)) := by
    rw [relativeTruncatedFnu_rep hR hZ n b]
    rw [show (truncRep b).val =
        WittVector.verschiebung (rep p (truncRep b)) by
      exact (verschiebung_rep p (truncRep b)).symm]
    exact FrobeniusPD.fnui_V p hZ (nuFullRelative hR hZ n)
      (rep p (truncRep b))
  rw [hnu]
  have hs := relative_full_smul_eq_of_truncate_eq hR hZ n
    (WittVector.frobenius (p := p) (R := S)
      (gammaVerschiebung p hZ m (truncRep b)))
    (WittVector.frobenius (p := p) (R := S)
      ((truncVerschiebungIdealPD (n + 1) hZ).gamma m b).out)
    (gamma_frobenius_truncate_eq hZ n m b)
    ((nuFullRelative hR hZ n).toDerivation (rep p (truncRep b)))
  rw [hs]
  exact fullFrobenius_smul_eq_truncated hZ hR
    ((truncVerschiebungIdealPD (n + 1) hZ).gamma m b)
    ((nuFullRelative hR hZ n).toDerivation (rep p (truncRep b)))

set_option maxHeartbeats 40000000 in
noncomputable def relativeTruncatedFnuPDDerivation
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n : ℕ) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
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
  exact PDDerivation (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (frobPDiff p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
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
  have hmul : ∀ x y : TruncatedWittVector p (n + 1) S,
      relativeTruncatedFnu hR hZ n (x * y) =
        x • relativeTruncatedFnu hR hZ n y +
          y • relativeTruncatedFnu hR hZ n x := by
    intro x y
    unfold relativeTruncatedFnu
    rw [truncatedFnu_mul hZ n (nuFullRelative hR hZ n)
      (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)]
    rw [fullFrobenius_smul_eq_truncated hZ hR x]
    rw [fullFrobenius_smul_eq_truncated hZ hR y]
  let D : Derivation (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := {
    toFun := relativeTruncatedFnu hR hZ n
    map_add' := by
      intro x y
      exact relativeTruncatedFnu_add hR hZ n x y
    map_smul' := by
      intro a x
      have hm := hmul
        (truncatedAlgMapCross p hR hZ (n + 1) a) x
      have hz := relativeTruncatedFnu_base_zero hR hZ n a
      change relativeTruncatedFnu hR hZ n
          ((truncatedAlgMapCross p hR hZ (n + 1) a) * x) =
        (truncatedAlgMapCross p hR hZ (n + 1) a) •
          relativeTruncatedFnu hR hZ n x
      simpa [hz, add_zero] using hm
    map_one_eq_zero' := by
      simpa using relativeTruncatedFnu_base_zero hR hZ n 1
    leibniz' := by
      intro x y
      exact hmul x y }
  exact { toDerivation := D
          pd := fun b m => relativeTruncatedFnu_pd hZ hR n m b }

set_option maxHeartbeats 40000000 in
noncomputable def relativeFrobeniusDegreeOneMap
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n : ℕ) : frobeniusDegreeOneMapType p hR hZ n := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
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
  exact @PDDerivation.toLinearMap
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p (n + 1) R) _
    (truncatedWittAlg p hR hZ (n + 1))
    (truncVerschiebungIdeal (n + 1) hZ)
    (truncVerschiebungIdealPD (n + 1) hZ)
    (frobPDiff p hR hZ n)
    _
    (frobModuleInst p hR hZ n)
    (Module.compHom (frobPDiff p hR hZ n)
      (algebraMap (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S)))
    (IsScalarTower.of_compHom
      (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n))
    (relativeTruncatedFnuPDDerivation hZ hR n)

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_dV
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (x : TruncatedWittVector p n S) :
    letI : Algebra (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Algebra (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) := frobAlgebra p n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
    (relativeFrobeniusDegreeOneMap hZ hR n)
      (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (TruncatedWittVector.truncVerschiebung n x)) =
      @universalPDDerivation (TruncatedWittVector p n S) _
        (TruncatedWittVector p n R) _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) x := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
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
  let hModR : Module (TruncatedWittVector p (n + 1) R)
      (frobPDiff p hR hZ n) := inferInstance
  let hTower : IsScalarTower (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := inferInstance
  rw [show relativeFrobeniusDegreeOneMap hZ hR n
      (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (TruncatedWittVector.truncVerschiebung n x)) =
      relativeTruncatedFnu hR hZ n
        (TruncatedWittVector.truncVerschiebung n x) by
    unfold relativeFrobeniusDegreeOneMap
    convert (@PDDerivation.toLinearMap_apply
        (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (frobPDiff p hR hZ n) _
        (frobModuleInst p hR hZ n) hModR hTower
        (relativeTruncatedFnuPDDerivation hZ hR n)
        (TruncatedWittVector.truncVerschiebung n x)) using 1 <;> rfl]
  exact relativeTruncatedFnu_v hR hZ n x

set_option maxHeartbeats 40000000 in
theorem relativeFrobeniusDegreeOneMap_teichmuller
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (a : S) :
    letI : Algebra (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Algebra (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) := frobAlgebra p n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    (relativeFrobeniusDegreeOneMap hZ hR n)
      (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a))) =
      (WittVector.teichmuller p a) ^ (p - 1) •
        (nuFullRelative hR hZ n).toDerivation
          (WittVector.teichmuller p a) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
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
  let hModR : Module (TruncatedWittVector p (n + 1) R)
      (frobPDiff p hR hZ n) := inferInstance
  let hTower : IsScalarTower (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := inferInstance
  rw [show relativeFrobeniusDegreeOneMap hZ hR n
      (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a))) =
      relativeTruncatedFnu hR hZ n
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a)) by
    unfold relativeFrobeniusDegreeOneMap
    convert (@PDDerivation.toLinearMap_apply
        (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ)
        (frobPDiff p hR hZ n) _
        (frobModuleInst p hR hZ n) hModR hTower
        (relativeTruncatedFnuPDDerivation hZ hR n)
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a))) using 1 <;> rfl]
  exact relativeTruncatedFnu_teichmuller_full hR hZ n a

set_option maxHeartbeats 40000000 in
noncomputable def relativeFrobeniusDegreeOneData
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : FrobeniusDegreeOneData p hR hZ n := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  refine { map := relativeFrobeniusDegreeOneMap hZ hR n, contract := ?_ }
  constructor
  · intro ξ
    exact relativeFrobeniusDegreeOneMap_dV hR hZ n ξ
  · intro a
    have h := relativeFrobeniusDegreeOneMap_teichmuller hR hZ n a
    have hν :
        (nuFullRelative hR hZ n).toDerivation (WittVector.teichmuller p a) =
          universalPDDerivation
            (A := TruncatedWittVector p n R)
            (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a)) := by
      rfl
    rw [hν] at h
    calc
      _ = (WittVector.teichmuller p a) ^ (p - 1) •
          universalPDDerivation
            (A := TruncatedWittVector p n R)
            (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a)) := h
      _ = (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a)) ^ (p - 1) •
          universalPDDerivation
            (A := TruncatedWittVector p n R)
            (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a)) := by
        apply relative_full_smul_eq_of_truncate_eq hR hZ n
        exact WittVector.truncateFun_pow n (WittVector.teichmuller p a) (p - 1)

noncomputable def frobeniusDegreeOneData'
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : FrobeniusDegreeOneData p hR hZ n :=
  relativeFrobeniusDegreeOneData hR hZ n

theorem relativeTruncatedFnu_mul
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {R : Type u} [CommRing R] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n : ℕ) (x y : TruncatedWittVector p (n + 1) S) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
      pullModule (A₁ := TruncatedWittVector p n R)
        (B₁ := TruncatedWittVector p n S)
        (γ₁ := truncVerschiebungIdealPD n hZ)
        (t := WittVector.truncate (p := p) (R := S) n)
    letI : Algebra (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) := frobAlgebra p n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (frobPDiff p hR hZ n) :=
      Module.compHom (frobPDiff p hR hZ n)
        (algebraMap (TruncatedWittVector p (n + 1) S)
          (TruncatedWittVector p n S))
    relativeTruncatedFnu hR hZ n (x * y) =
      x • relativeTruncatedFnu hR hZ n y +
        y • relativeTruncatedFnu hR hZ n x := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (WittVector p S) (frobPDiff p hR hZ n) :=
    pullModule (A₁ := TruncatedWittVector p n R)
      (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) :=
    Module.compHom (frobPDiff p hR hZ n)
      (algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S))
  unfold relativeTruncatedFnu
  rw [truncatedFnu_mul hZ n (nuFullRelative hR hZ n)
    (fun z hz => nuFullRelative_zero_of_truncate_zero hR hZ n z hz)]
  rw [fullFrobenius_smul_eq_truncated hZ hR x]
  rw [fullFrobenius_smul_eq_truncated hZ hR y]

end DRW
