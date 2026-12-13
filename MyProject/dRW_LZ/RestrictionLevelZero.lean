import MyProject.dRW_LZ.DividedPowers
import MyProject.dRW_LZ.PDDeRham
import MyProject.dRW_LZ.ExteriorPowerFun
import MyProject.dRW_LZ.PDFunct

/-!
# Restriction base: the pullback PD-derivation along the truncation square

This is the M0 extraction of the restriction infrastructure from
`FrobeniusCrossDefs.lean` into a standalone file used by the live
Theorem 5.6 Restriction* / `FrobeniusTrunc` tower.  Declarations here are
ported from (or re-proved in the style of) the compiling sections of
`FrobeniusCrossDefs.lean`.

## Contents

1. `truncRHom` / `truncSHom`: the level `n+1 → n` truncation ring homs;
   `truncatedAlgMapCross` / `truncatedWittAlg`: the cross ring hom
   `W_n(R) → W_n(S)` and the induced `Algebra` instance.
2. `restrictPDMapR` / `restrictPDMapS`: the truncation is a PD-map for the
   Verschiebung ideals; corollaries `truncIdealMem`, `truncGammaEq`.
3. The truncation square: `truncSquare_naturality`, `truncAlgEq`.
4. The generic pullback PD-derivation (`pullModule`, `pullTower`,
   `pullDerivation`, `pullbackPDDerivation`, `pullRestrictionOne`).
5. `restrictionOne`: the genuine degree-1 restriction
   `Ω¹_{W_{n+1}(S)/W_{n+1}(R),γ_{n+1}} → Ω¹_{W_n(S)/W_n(R),γ_n}` and its
   `d`-compatibility `restrictionOne_d`.
6. `restrictionTransport`: the all-positive-degree exterior-power lift,
   with `_zero`, `_neg`, `_add`, `_smul`, `_ιMulti`.
-/

noncomputable section

namespace DRW

universe u

open WittVector

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-! ## 1. The truncation ring homs, the cross algebra, and the level DGA type -/

/-- The level `n+1 → n` truncation ring hom on the `R` side. -/
noncomputable def truncRHom (n : ℕ) :
    TruncatedWittVector p (n + 1) R →+* TruncatedWittVector p n R :=
  TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)

/-- The level `n+1 → n` truncation ring hom on the `S` side. -/
noncomputable def truncSHom (n : ℕ) :
    TruncatedWittVector p (n + 1) S →+* TruncatedWittVector p n S :=
  TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)

/-- The canonical cross ring hom `W_n(R) → W_n(S)` induced by
`algebraMap R S`. Its definition needs no invertibility assumptions; those
are needed elsewhere to identify the PD structures, not to define this map. -/
noncomputable def canonicalTruncatedAlgMap
    (n : ℕ) : TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse
    (WittVector.truncate n : WittVector p R →+* TruncatedWittVector p n R)
    (TruncatedWittVector.out : TruncatedWittVector p n R → WittVector p R)
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp
        (WittVector.map (algebraMap R S : R →+* S)), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      show WittVector.truncateFun n (WittVector.map (algebraMap R S) x) = 0
      apply TruncatedWittVector.ext
      intro i
      simp only [WittVector.coeff_truncateFun, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero]
      rw [hx i i.isLt, map_zero]⟩

/-- Compatibility wrapper retaining the older unit-hypothesis parameters.
The map itself is independent of them. -/
noncomputable def truncatedAlgMapCross
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse
    (WittVector.truncate n : WittVector p R →+* TruncatedWittVector p n R)
    (TruncatedWittVector.out : TruncatedWittVector p n R → WittVector p R)
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp
        (WittVector.map (algebraMap R S : R →+* S)), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      show WittVector.truncateFun n (WittVector.map (algebraMap R S) x) = 0
      apply TruncatedWittVector.ext
      intro i
      simp only [WittVector.coeff_truncateFun, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero]
      rw [hx i i.isLt, map_zero]⟩

/-- The canonical algebra structure on truncated Witt vectors, induced by
the given algebra structure on `R → S`. -/
noncomputable def canonicalTruncatedWittAlg (n : ℕ) :
    Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
  (canonicalTruncatedAlgMap p n).toAlgebra

/-- The `Algebra (W_n(R)) (W_n(S))` instance used throughout. -/
noncomputable def truncatedWittAlg
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
  (truncatedAlgMapCross p hR hZ n).toAlgebra

theorem truncatedAlgMapCross_eq_canonical
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : truncatedAlgMapCross p hR hZ n = canonicalTruncatedAlgMap p n := rfl

theorem truncatedWittAlg_eq_canonical
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : truncatedWittAlg p hR hZ n = canonicalTruncatedWittAlg p n := rfl

/-- Abbreviation for the level-`n` PD-differential module
`Ω¹_{W_n(S)/W_n(R),γ_n}` (the name follows the legacy file; it is used for
both the restriction and the Frobenius tower). -/
noncomputable abbrev frobPDiff (n : ℕ) : Type u :=
  @PDDifferential (TruncatedWittVector p n S) _ (TruncatedWittVector p n R) _
    (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
    (truncVerschiebungIdealPD n hZ)

/-! ## 2. The truncation is a PD-map for the Verschiebung ideals -/

/-- Helper: every RingHom between commutative rings is a ℤ-algebra hom
(private copy of the helper in `PDOmegaFVProComplex.lean`, to keep this
file's import closure small). -/
private def ringHomToAlgInt {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : R →ₐ[ℤ] S where
  toFun := f
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_add' := f.map_add
  map_zero' := f.map_zero
  commutes' := fun n => by show f (n : R) = (n : S); exact map_intCast f n

/-- The truncation `W_{n+1}(R) → W_n(R)` is a PD-map for the Verschiebung
PD-structures. -/
noncomputable def restrictPDMapR
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R)) (n : ℕ) :
    PDMap ℤ (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (n + 1) hR) (truncVerschiebungIdealPD n hR) where
  toAlgHom := ringHomToAlgInt (TruncatedWittVector.truncate (m := n + 1) (Nat.le_succ n))
  map_ideal := fun b hb => by
    have hmem := (@truncVerschiebungIdeal_mem p _ R _ (n + 1) hR).mp hb
    obtain ⟨a, ha, hta⟩ := hmem
    rw [@truncVerschiebungIdeal_mem p _ R _ n hR]
    exact ⟨a, ha, by rw [←hta]; exact (TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) a).symm⟩
  map_gamma := by
    intro k b
    dsimp [truncVerschiebungIdealPD, ringHomToAlgInt, truncGammaVerschiebung]
    rw [TruncatedWittVector.truncate_wittVector_truncate]
    apply gammaVerschiebung_truncate_eq
    rw [← TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n),
      truncRep_spec', truncRep_spec']

/-- The truncation `W_{n+1}(S) → W_n(S)` is a PD-map for the Verschiebung
PD-structures. -/
noncomputable def restrictPDMapS
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) (n : ℕ) :
    PDMap ℤ (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD (n + 1) hZ) (truncVerschiebungIdealPD n hZ) where
  toAlgHom := ringHomToAlgInt (TruncatedWittVector.truncate (m := n + 1) (Nat.le_succ n))
  map_ideal := fun b hb => by
    have hmem := (@truncVerschiebungIdeal_mem p _ S _ (n + 1) hZ).mp hb
    obtain ⟨a, ha, hta⟩ := hmem
    rw [@truncVerschiebungIdeal_mem p _ S _ n hZ]
    exact ⟨a, ha, by rw [←hta]; exact (TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) a).symm⟩
  map_gamma := by
    intro k b
    dsimp [truncVerschiebungIdealPD, ringHomToAlgInt, truncGammaVerschiebung]
    rw [TruncatedWittVector.truncate_wittVector_truncate]
    apply gammaVerschiebung_truncate_eq
    rw [← TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n),
      truncRep_spec', truncRep_spec']

/-- The truncation maps the level-`(n+1)` Verschiebung ideal into the
level-`n` one (on the `S` side). -/
theorem truncIdealMem (n : ℕ) (b : TruncatedWittVector p (n + 1) S)
    (hb : b ∈ truncVerschiebungIdeal (n + 1) hZ) :
    truncSHom p n b ∈ truncVerschiebungIdeal n hZ :=
  (restrictPDMapS p hZ n).map_ideal b hb

/-- The truncation preserves the gamma operations of the Verschiebung
PD-structures (`ht_gamma` for the truncation square). -/
theorem truncGammaEq (n m : ℕ) (b : truncVerschiebungIdeal (n + 1) hZ) :
    truncSHom p n ((truncVerschiebungIdealPD (n + 1) hZ).gamma (m + 1) b) =
      (truncVerschiebungIdealPD n hZ).gamma (m + 1)
        ⟨truncSHom p n b, truncIdealMem p hZ n b b.property⟩ :=
  (restrictPDMapS p hZ n).map_gamma m b

/-! ## 3. Naturality of the truncation square -/

lemma algCross_comp_wittTruncate (n : ℕ)
    (a : WittVector p R) :
    truncatedAlgMapCross p hR hZ n (WittVector.truncate (p := p) n a) =
      WittVector.truncate (p := p) n (WittVector.map (algebraMap R S : R →+* S) a) := by
  exact RingHom.liftOfRightInverse_comp_apply
    (WittVector.truncate (p := p) n) (TruncatedWittVector.out) TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate (p := p) n).comp (WittVector.map (algebraMap R S : R →+* S)), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      show WittVector.truncateFun n (WittVector.map (algebraMap R S) x) = 0
      apply TruncatedWittVector.ext
      intro i
      simp only [WittVector.coeff_truncateFun, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero]
      rw [hx i i.isLt, map_zero]⟩ a

lemma truncTowerS (n : ℕ) :
    (truncSHom p n).comp (WittVector.truncate (p := p) (n := n + 1) :
        WittVector p S →+* TruncatedWittVector p (n + 1) S) =
      (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S) := by
  apply RingHom.ext
  intro a
  exact TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) a

lemma truncTowerR (n : ℕ) :
    (truncRHom p n).comp (WittVector.truncate (p := p) (n := n + 1) :
        WittVector p R →+* TruncatedWittVector p (n + 1) R) =
      (WittVector.truncate (p := p) n : WittVector p R →+* TruncatedWittVector p n R) := by
  apply RingHom.ext
  intro a
  exact TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) a

lemma algCross_comp_wittTruncate' (n : ℕ) :
    (truncatedAlgMapCross p hR hZ n).comp (WittVector.truncate (p := p) n) =
      (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S).comp
        (WittVector.map (algebraMap R S : R →+* S)) := by
  apply RingHom.ext
  intro a
  exact algCross_comp_wittTruncate p hR hZ n a

lemma truncSquare_naturality (n : ℕ) :
    (truncSHom p n).comp (truncatedAlgMapCross p hR hZ (n + 1)) =
      (truncatedAlgMapCross p hR hZ n).comp (truncRHom p n) := by
  let tR : WittVector p R →+* TruncatedWittVector p (n + 1) R :=
    WittVector.truncate (p := p) (n := n + 1)
  have hL : ((truncSHom p n).comp (truncatedAlgMapCross p hR hZ (n + 1))).comp tR =
      (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S).comp
        (WittVector.map (algebraMap R S : R →+* S)) := by
    calc
      ((truncSHom p n).comp (truncatedAlgMapCross p hR hZ (n + 1))).comp tR
          = (truncSHom p n).comp ((truncatedAlgMapCross p hR hZ (n + 1)).comp tR) := by
            rw [RingHom.comp_assoc]
      _ = (truncSHom p n).comp
            ((WittVector.truncate (p := p) (n := n + 1) :
                WittVector p S →+* TruncatedWittVector p (n + 1) S).comp
              (WittVector.map (algebraMap R S : R →+* S))) := by
            congr 1
            exact algCross_comp_wittTruncate' p hR hZ (n + 1)
      _ = ((truncSHom p n).comp (WittVector.truncate (p := p) (n := n + 1) :
            WittVector p S →+* TruncatedWittVector p (n + 1) S)).comp
            (WittVector.map (algebraMap R S : R →+* S)) := by
            rw [RingHom.comp_assoc]
      _ = (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S).comp
            (WittVector.map (algebraMap R S : R →+* S)) := by
            rw [truncTowerS p n]
  have hRhs : ((truncatedAlgMapCross p hR hZ n).comp (truncRHom p n)).comp tR =
      (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S).comp
        (WittVector.map (algebraMap R S : R →+* S)) := by
    calc
      ((truncatedAlgMapCross p hR hZ n).comp (truncRHom p n)).comp tR
          = (truncatedAlgMapCross p hR hZ n).comp ((truncRHom p n).comp tR) := by
            rw [RingHom.comp_assoc]
      _ = (truncatedAlgMapCross p hR hZ n).comp
            (WittVector.truncate (p := p) n : WittVector p R →+* TruncatedWittVector p n R) := by
            congr 1
            exact truncTowerR p n
      _ = (WittVector.truncate (p := p) n : WittVector p S →+* TruncatedWittVector p n S).comp
            (WittVector.map (algebraMap R S : R →+* S)) := by
            exact algCross_comp_wittTruncate' p hR hZ n
  apply RingHom.ext
  intro x
  have hx : tR x.out = x := by
    dsimp [tR]
    simpa [WittVector.truncate] using
      (TruncatedWittVector.truncateFun_out (p := p) (n := n + 1) (R := R) x)
  rw [← hx]
  exact congrArg (fun φ : WittVector p R →+* TruncatedWittVector p n S => φ x.out)
    (hL.trans hRhs.symm)

lemma truncSquare_naturality_apply (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    truncSHom p n (truncatedAlgMapCross p hR hZ (n + 1) a) =
      truncatedAlgMapCross p hR hZ n (truncRHom p n a) := by
  change ((truncSHom p n).comp (truncatedAlgMapCross p hR hZ (n + 1))) a =
    ((truncatedAlgMapCross p hR hZ n).comp (truncRHom p n)) a
  rw [truncSquare_naturality p hR hZ n]

/-- `truncAlgEq`: the `ht_alg` hypothesis for the truncation square. -/
theorem truncAlgEq (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    truncSHom p n (truncatedAlgMapCross p hR hZ (n + 1) a) =
      truncatedAlgMapCross p hR hZ n (truncRHom p n a) :=
  truncSquare_naturality_apply p hR hZ n a

/-! ## 4. Generic pullback of the PD-derivation along a base change -/

universe v₂ w₂ v₁ w₁

section GenericPullback

variable {A₂ : Type v₂} {B₂ : Type w₂} [CommRing A₂] [CommRing B₂]
variable {A₁ : Type v₁} {B₁ : Type w₁} [CommRing A₁] [CommRing B₁]
variable [Algebra A₂ B₂] [Algebra A₁ B₁]
variable {I₂ : Ideal B₂} (γ₂ : PDStructure I₂) {I₁ : Ideal B₁} (γ₁ : PDStructure I₁)
variable (tR : A₂ →+* A₁) (t : B₂ →+* B₁)
variable (ht_alg : ∀ a : A₂, t (algebraMap A₂ B₂ a) = algebraMap A₁ B₁ (tR a))
variable (ht_ideal : ∀ (b : B₂), b ∈ I₂ → t b ∈ I₁)
variable (ht_gamma : ∀ (m : ℕ) (b : I₂),
    t (γ₂.gamma (m + 1) b) = γ₁.gamma (m + 1) ⟨t b, ht_ideal b b.property⟩)

@[reducible] def pullModule : Module B₂ (PDDifferential A₁ γ₁) :=
  Module.compHom (PDDifferential A₁ γ₁) t

@[reducible] def pullModuleA : Module A₂ (PDDifferential A₁ γ₁) :=
  Module.compHom (PDDifferential A₁ γ₁) (t.comp (algebraMap A₂ B₂))

theorem pullTower : by
    letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
    letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
    exact IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := by
  letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
  letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
  refine { smul_assoc := ?_ }
  intro a b m
  rw [Algebra.smul_def]
  change t (algebraMap A₂ B₂ a * b) • m = t (algebraMap A₂ B₂ a) • (t b • m)
  rw [map_mul, mul_smul]

section DerivationDefs

include γ₁ tR t ht_alg

def pullDerivation : by
    letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
    letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
    exact Derivation A₂ B₂ (PDDifferential A₁ γ₁) := by
  letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
  letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
  exact {
    toFun := fun x => universalPDDerivation A₁ γ₁ (t x)
    map_add' := by
      intro x y
      change universalPDDerivation A₁ γ₁ (t (x + y)) =
        universalPDDerivation A₁ γ₁ (t x) + universalPDDerivation A₁ γ₁ (t y)
      rw [map_add]
      simp
    map_smul' := by
      intro a x
      rw [Algebra.smul_def]
      change universalPDDerivation A₁ γ₁ (t (algebraMap A₂ B₂ a * x)) =
        t (algebraMap A₂ B₂ a) • universalPDDerivation A₁ γ₁ (t x)
      rw [map_mul]
      have h : universalPDDerivation A₁ γ₁ (t (algebraMap A₂ B₂ a) * t x) =
          algebraMap A₁ B₁ (tR a) • universalPDDerivation A₁ γ₁ (t x) := by
        rw [ht_alg a]
        rw [universalPDDerivation_leibniz (A := A₁) (B := B₁) (γ := γ₁)
          (algebraMap A₁ B₁ (tR a)) (t x)]
        rw [universalPDDerivation_algebraMap (A := A₁) (B := B₁) (γ := γ₁) (tR a)]
        simp
      rw [h]
      rw [ht_alg a]
    map_one_eq_zero' := by
      change universalPDDerivation A₁ γ₁ (t 1) = 0
      rw [map_one]
      exact universalPDDerivation_one_eq_zero (A := A₁) (B := B₁) (γ := γ₁)
    leibniz' := by
      intro x y
      change universalPDDerivation A₁ γ₁ (t (x * y)) =
        x • universalPDDerivation A₁ γ₁ (t y) + y • universalPDDerivation A₁ γ₁ (t x)
      rw [map_mul]
      change universalPDDerivation A₁ γ₁ (t x * t y) =
        t x • universalPDDerivation A₁ γ₁ (t y) + t y • universalPDDerivation A₁ γ₁ (t x)
      rw [universalPDDerivation_leibniz (A := A₁) (B := B₁) (γ := γ₁) (t x) (t y)] }

include γ₂ ht_ideal ht_gamma

def pullbackPDDerivation : by
    letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
    letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
    letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
    exact PDDerivation A₂ γ₂ (PDDifferential A₁ γ₁) := by
  letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
  letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
  letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
  exact {
    toDerivation := pullDerivation (γ₁ := γ₁) (tR := tR) (t := t) (ht_alg := ht_alg)
    pd := by
      intro b m
      change universalPDDerivation A₁ γ₁ (t (γ₂.gamma (m + 1) b : B₂)) =
        (γ₂.gamma m b : B₂) • universalPDDerivation A₁ γ₁ (t (b : B₂))
      rw [ht_gamma m b]
      have hpd := universalPDDerivation_pd (A := A₁) (γ := γ₁)
        (⟨t b, ht_ideal b b.property⟩ : I₁) m
      change universalPDDerivation A₁ γ₁ (γ₁.gamma (m + 1) (⟨t b, ht_ideal b b.property⟩ : I₁)) =
        γ₁.gamma m (⟨t b, ht_ideal b b.property⟩ : I₁) •
          universalPDDerivation A₁ γ₁ (t b) at hpd
      rw [hpd]
      change γ₁.gamma m (⟨t b, ht_ideal b b.property⟩ : I₁) •
          universalPDDerivation A₁ γ₁ (t b) =
        t (γ₂.gamma m b) • universalPDDerivation A₁ γ₁ (t b)
      have htγ : t (γ₂.gamma m b) = γ₁.gamma m (⟨t b, ht_ideal b b.property⟩ : I₁) := by
        cases m with
        | zero => simp [PDStructure.gamma_zero]
        | succ m => exact ht_gamma m b
      rw [← htγ] }

def pullRestrictionOne : by
    letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
    letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
    letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
    exact PDDifferential A₂ γ₂ →ₗ[B₂] PDDifferential A₁ γ₁ := by
  letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
  letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
  letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
  exact PDDerivation.toLinearMap A₂ γ₂ (PDDifferential A₁ γ₁)
    (pullbackPDDerivation (γ₂ := γ₂) (γ₁ := γ₁) (tR := tR) (t := t)
      (ht_alg := ht_alg) (ht_ideal := ht_ideal) (ht_gamma := ht_gamma))

theorem pullRestrictionOne_d : by
    letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
    letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
    letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
    exact ∀ x : B₂,
      pullRestrictionOne (γ₂ := γ₂) (γ₁ := γ₁) (tR := tR) (t := t)
        (ht_alg := ht_alg) (ht_ideal := ht_ideal) (ht_gamma := ht_gamma)
        (universalPDDerivation A₂ γ₂ x) =
        universalPDDerivation A₁ γ₁ (t x) := by
  letI : Module B₂ (PDDifferential A₁ γ₁) := pullModule (γ₁ := γ₁) (t := t)
  letI : Module A₂ (PDDifferential A₁ γ₁) := pullModuleA (γ₁ := γ₁) (t := t)
  letI : IsScalarTower A₂ B₂ (PDDifferential A₁ γ₁) := pullTower (γ₁ := γ₁) (t := t)
  intro x
  change (PDDerivation.toLinearMap A₂ γ₂ (PDDifferential A₁ γ₁)
    (pullbackPDDerivation (γ₂ := γ₂) (γ₁ := γ₁) (tR := tR) (t := t)
      (ht_alg := ht_alg) (ht_ideal := ht_ideal) (ht_gamma := ht_gamma)))
      (universalPDDerivation A₂ γ₂ x) =
      universalPDDerivation A₁ γ₁ (t x)
  rw [PDDerivation.toLinearMap_apply]
  rfl

end DerivationDefs

end GenericPullback

/-! ## 5. The degree-1 restriction and its `d`-compatibility -/

noncomputable def restrictionOne (n : ℕ) : by
    letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
      truncatedWittAlg p hR hZ (n + 1)
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (PDDifferential (TruncatedWittVector p n R) (truncVerschiebungIdealPD n hZ)) := by
      exact Module.compHom (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ)) (truncSHom p n)
    exact PDDifferential (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (n + 1) hZ) →ₗ[TruncatedWittVector p (n + 1) S]
      PDDifferential (TruncatedWittVector p n R) (truncVerschiebungIdealPD n hZ) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (PDDifferential (TruncatedWittVector p n R) (truncVerschiebungIdealPD n hZ)) := by
    exact Module.compHom (PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD n hZ)) (truncSHom p n)
  exact pullRestrictionOne (A₂ := TruncatedWittVector p (n + 1) R)
      (B₂ := TruncatedWittVector p (n + 1) S)
      (A₁ := TruncatedWittVector p n R) (B₁ := TruncatedWittVector p n S)
      (γ₂ := truncVerschiebungIdealPD (n + 1) hZ)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (tR := truncRHom p n) (t := truncSHom p n)
      (ht_alg := truncAlgEq p hR hZ n)
      (ht_ideal := truncIdealMem p hZ n)
      (ht_gamma := truncGammaEq p hZ n)

theorem restrictionOne_d (n : ℕ) : by
    letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
      truncatedWittAlg p hR hZ (n + 1)
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    letI : Module (TruncatedWittVector p (n + 1) S)
        (PDDifferential (TruncatedWittVector p n R) (truncVerschiebungIdealPD n hZ)) := by
      exact Module.compHom (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ)) (truncSHom p n)
    exact ∀ x : TruncatedWittVector p (n + 1) S,
      restrictionOne p hR hZ n (universalPDDerivation (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (n + 1) hZ) x) =
        universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ) (truncSHom p n x) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (PDDifferential (TruncatedWittVector p n R) (truncVerschiebungIdealPD n hZ)) := by
    exact Module.compHom (PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD n hZ)) (truncSHom p n)
  intro x
  exact pullRestrictionOne_d (A₂ := TruncatedWittVector p (n + 1) R)
      (B₂ := TruncatedWittVector p (n + 1) S)
      (A₁ := TruncatedWittVector p n R) (B₁ := TruncatedWittVector p n S)
      (γ₂ := truncVerschiebungIdealPD (n + 1) hZ)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (tR := truncRHom p n) (t := truncSHom p n)
      (ht_alg := truncAlgEq p hR hZ n)
      (ht_ideal := truncIdealMem p hZ n)
      (ht_gamma := truncGammaEq p hZ n) x

/-! ## 6. The all-degree restriction transport -/

/-- The `W_{n+1}(S)`-module structure on level-n PD-differentials via truncSHom. -/
noncomputable def restrictionModuleInst
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : Module (TruncatedWittVector p (n + 1) S)
        (@PDDifferential (TruncatedWittVector p n S) _ (TruncatedWittVector p n R) _
          (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
          (truncVerschiebungIdealPD n hZ)) :=
  Module.compHom (@PDDifferential (TruncatedWittVector p n S) _
      (TruncatedWittVector p n R) _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)) (truncSHom p n)

/-- The `W_{n+1}(S)`-algebra structure on `W_n(S)` via `truncSHom`: this is
the middle-ring action for the *restriction* tower (restriction lowers levels,
so the scalar action descends by truncation, unlike the Frobenius tower which
uses `frobAlgebra`). -/
noncomputable def restrictionAlgebra (n : ℕ) :
    Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) :=
  (truncSHom p n).toAlgebra

/-- The scalar tower for the W_{n+1}(S)-module structure on level-n
PD-differentials via `restrictionModuleInst`. -/
noncomputable def restrictionTowerInst
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : by
      letI : Algebra (TruncatedWittVector p (n + 1) S)
          (TruncatedWittVector p n S) := restrictionAlgebra p n
      letI : Module (TruncatedWittVector p (n + 1) S)
          (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
      exact IsScalarTower (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) (frobPDiff p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  show IsScalarTower (TruncatedWittVector p (n + 1) S)
    (TruncatedWittVector p n S) (frobPDiff p hR hZ n)
  exact IsScalarTower.of_compHom (TruncatedWittVector p (n + 1) S)
    (TruncatedWittVector p n S) (frobPDiff p hR hZ n)

/-- The restriction transport at positive degrees is the genuine all-degrees
lift: the cross-ring exterior-power map induced by the degree-1 restriction
`restrictionOne` (the pullback PD-derivation along the truncation square). -/
noncomputable def restrictionTransport
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) :
    @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) →
    @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
      (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) (q + 1) := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  intro x
  exact (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n)
    (restrictionOne p hR hZ n)) x

/-- Unfolding of `restrictionTransport` to the cross-ring exterior-power map
(the definition body, up to defeq). -/
theorem restrictionTransport_def
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ)
    (x : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    restrictionTransport p hR hZ n q x =
      (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p n S) _ (restrictionAlgebra p n) (frobPDiff p hR hZ n) _ _
        (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (restrictionModuleInst p hR hZ n)
        (restrictionTowerInst p hR hZ n)
        (restrictionOne p hR hZ n)) x := rfl

/-- The defining law on exterior-power generators: the restriction transport
of a wedge of PD-1-forms is the wedge of their images under `restrictionOne`. -/
theorem restrictionTransport_ιMulti
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ)
    (v : Fin (q + 1) → frobPDiff p hR hZ (n + 1)) :
    restrictionTransport p hR hZ n q
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1) v) =
    exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
      (fun i => restrictionOne p hR hZ n (v i)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  change (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n) (restrictionOne p hR hZ n))
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1) v) =
    exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
      (fun i => restrictionOne p hR hZ n (v i))
  exact @exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n) (restrictionOne p hR hZ n) v

/-- The restriction transport preserves zero in every positive degree. -/
theorem restrictionTransport_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) :
    restrictionTransport p hR hZ n q
      (0 : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) = 0 := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  exact map_zero _

/-- The restriction transport is additive in every positive degree. -/
theorem restrictionTransport_add
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ)
    (ω η : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    restrictionTransport p hR hZ n q (ω + η) =
      restrictionTransport p hR hZ n q ω + restrictionTransport p hR hZ n q η := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  exact map_add _ ω η

/-- The restriction transport preserves negation in every positive degree. -/
theorem restrictionTransport_neg
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ)
    (ω : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    restrictionTransport p hR hZ n q (-ω) =
      -restrictionTransport p hR hZ n q ω := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  exact map_neg _ ω

/-- Scalar-multiplication compatibility of the restriction transport:
`R(b • η) = truncate(b) • R(η)` — the `W_{n+1}(S)`-linearity of the
cross-ring exterior-power map, with the target action along `truncSHom`. -/
theorem restrictionTransport_smul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (b : TruncatedWittVector p (n + 1) S)
    (η : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    restrictionTransport p hR hZ n q (b • η) =
      (truncSHom p n b) • restrictionTransport p hR hZ n q η := by
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  exact LinearMap.map_smul _ b η

end DRW

end
