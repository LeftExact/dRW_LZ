import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import MyProject.Witt_n.TruncatedFV
import MyProject.dRW_LZ.DividedPowers
import MyProject.dRW_LZ.LevelOne
import MyProject.dRW_LZ.PDFunct
import MyProject.dRW_LZ.FVProComplex
import MyProject.dRW_LZ.Standard

open WittVector
-- The file defines its own `pdDeRhamDifferential_zero_of_zero`, `pdDeRhamDifferential_add`,
-- `pdDeRhamDifferential_smul_leibniz` and `pdDSWedge_eq_pdOmegaMul` (root / private), so the
-- identically-named theorems later declared in `DRW` (`PDFunct.lean`) are hidden to avoid
-- ambiguous-name errors on the unqualified references below.
open DRW hiding pdDeRhamDifferential_zero_of_zero pdDeRhamDifferential_add
  pdDeRhamDifferential_smul_leibniz pdDSWedge_eq_pdOmegaMul

/-! ## Cross-level Truncated Algebra Maps -/

/-- The canonical ring homomorphism TruncatedWittVector p m R →+* TruncatedWittVector p n R
    for n ≤ m, induced by `TruncatedWittVector.truncate`. -/
noncomputable def truncAlgMapCross {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R]
    {n m : ℕ} [Algebra R (TruncatedWittVector p n R)] [Algebra R (TruncatedWittVector p m R)]
    (_hZ : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hnm : n ≤ m) :
    TruncatedWittVector p m R →+* TruncatedWittVector p n R :=
  TruncatedWittVector.truncate hnm

/-- The cross-level algebra instance: TruncatedWittVector p m R makes
    TruncatedWittVector p n R into an algebra for n ≤ m. -/
noncomputable def truncAlgebraCross {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R]
    {n m : ℕ} [Algebra R (TruncatedWittVector p n R)] [Algebra R (TruncatedWittVector p m R)]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hnm : n ≤ m) :
    Algebra (TruncatedWittVector p m R) (TruncatedWittVector p n R) :=
  (truncAlgMapCross hZ hnm).toAlgebra

/-- Helper: every RingHom between commutative rings is a Z-algebra hom. -/
@[reducible] noncomputable def ringHomToAlgInt {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : R →ₐ[ℤ] S where
  toFun := f
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_add' := f.map_add
  map_zero' := f.map_zero
  commutes' := fun n => by show f (n : R) = (n : S); exact map_intCast f n

/-- Restriction PDMap: `TruncatedWittVector.truncate` is a RingHom
from W_{n+1}(S) to W_n(S), hence a Z-algebra hom. -/
noncomputable def restrictPDMap {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S]
    (n : ℕ) (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    PDMap ℤ (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (truncVerschiebungIdealPD n hZ) where
  toAlgHom := ringHomToAlgInt (TruncatedWittVector.truncate (m := n + 1) (Nat.le_succ n))
  map_ideal := fun b hb => by
    obtain ⟨a, ha, hta⟩ := truncVerschiebungIdeal_mem.mp hb
    rw [truncVerschiebungIdeal_mem]
    exact ⟨a, ha, by
      rw [←hta]
      exact (TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) a).symm⟩
  map_gamma := by
    intro k b
    dsimp [ringHomToAlgInt, truncGammaVerschiebung, truncVerschiebungIdealPD]
    rw [TruncatedWittVector.truncate_wittVector_truncate]
    apply gammaVerschiebung_truncate_eq
    rw [← TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n),
      truncRep_spec', truncRep_spec']

/-- Frobenius map on truncated Witt vectors via truncation of the Witt-level Frobenius. -/
noncomputable def truncFrobenius {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S]
    (n : ℕ) : TruncatedWittVector p n S → TruncatedWittVector p n S :=
  fun x => WittVector.truncate n (WittVector.frobenius x.out)

/-- The restriction map on the PD de Rham complex: at degree 0 this is
`TruncatedWittVector.truncate : W_{n+1}(S) → W_n(S)`, and at positive
degrees the map is zero since `PDDifferential W_n(S) γ_n = 0` when
`A = B = W_n(S)` (Kähler differentials of a ring over itself are zero).

Defined separately so that helper lemmas can be proved outside the
`FVProComplex` `where` block. -/
noncomputable def pdOmegaRestriction
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) :
    @PDOmega (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p (n + 1) S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) i →
    @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i :=
  match i with
  | 0 => TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)
  | q + 1 => fun _ => (0 : @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1))

/-- At degree 0, `pdOmegaRestriction` is the truncation map. -/
theorem pdOmegaRestriction_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    @pdOmegaRestriction p _ S _ hZ n 0 =
      TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n) := by
  rfl

/-- At positive degree, `pdOmegaRestriction` maps everything to 0. -/
theorem pdOmegaRestriction_succ
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) :
    @pdOmegaRestriction p _ S _ hZ n (q + 1) =
      (fun _ => (0 : @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
        _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1))) := by
  rfl

/-- When the algebra is `Algebra.id` (i.e., `A = B`), every element `b : B` equals
`algebraMap A B b`, so `universalPDDerivation A γ b = 0` by `universalPDDerivation_algebraMap`. -/
theorem universalPDDerivation_id_eq_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (b : TruncatedWittVector p n S) :
    universalPDDerivation (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) b = 0 := by
  show Submodule.mkQ _ (KaehlerDifferential.D _ _ b) = 0
  rw [← (Submodule.mkQ _).map_zero]
  congr 1
  exact (KaehlerDifferential.D _ _).map_algebraMap b

/-- The ιMulti expression at degree 1 from universalPDDerivation is zero
when A = B (i.e. Algebra.id), since universalPDDerivation is zero. -/
theorem ιMulti_one_universalPD_eq_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ω : TruncatedWittVector p n S) :
    exteriorPower.ιMulti (TruncatedWittVector p n S) 1
      (fun _ => universalPDDerivation (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ) ω) = 0 := by
  show exteriorPower.ιMulti (TruncatedWittVector p n S) 1
    (fun _ => universalPDDerivation (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) ω) = 0
  rw [show (fun _ : Fin 1 => universalPDDerivation (TruncatedWittVector p n S)
    (truncVerschiebungIdealPD n hZ) ω) = (0 : Fin 1 → PDDifferential
      (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) from by
    funext x; exact universalPDDerivation_id_eq_zero hZ n ω]
  exact @ιMulti_one_zero (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ)

/-! ## PDDifferential is Subsingleton when A=B

When A=B with `Algebra.id`, `Ω[A/A]` is Subsingleton by
`KaehlerDifferential.subsingleton_of_surjective` (since `algebraMap A A = id` is surjective).
Hence `PDDifferential A γ = Ω[A/A] ⧸ pdRelation` is Subsingleton (quotient of Subsingleton).

This gives: when A=B, `PDOmega A A γ (q+1) = ⋀[B]^(q+1) (PDDifferential A γ)` has
a Subsingleton instance, so `Subsingleton.elim` closes any equation. -/

/-- `Ω[A/A]` is Subsingleton (Kähler differentials of a ring over itself are zero). -/
theorem kaehlerDifferential_self_subsingleton (A : Type*) [CommRing A] :
    Subsingleton (Ω[A⁄A]) :=
  @KaehlerDifferential.subsingleton_of_surjective A A _ _ _ (fun y => ⟨y, rfl⟩)

/-- `PDDifferential A γ` is Subsingleton when A=B (quotient of Subsingleton Ω[A/A]). -/
theorem pdDiff_self_subsingleton {A : Type*} [CommRing A]
    {I : Ideal A} (γ : PDStructure I) :
    Subsingleton (PDDifferential A γ) := by
  have _ := kaehlerDifferential_self_subsingleton A
  constructor
  intro x y
  obtain ⟨x', hx'⟩ := Submodule.mkQ_surjective (pdRelation A γ) x
  obtain ⟨y', hy'⟩ := Submodule.mkQ_surjective (pdRelation A γ) y
  rw [← hx', ← hy']
  exact congrArg (Submodule.mkQ (pdRelation A γ)) (Subsingleton.elim x' y')

/-- A linear map from a Subsingleton module is zero. -/
theorem linearMap_subsingleton_zero
    {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [Subsingleton M] (f : M →ₗ[R] N) : f = 0 := by
  ext x
  show f x = 0
  rw [Subsingleton.elim x 0, map_zero]

/-- `jetOfPDDeRham A A γ = 0` when A=B, because PDDifferential is Subsingleton. -/
theorem jetOfPDDeRham_id_zero {A : Type*} [CommRing A]
    {I : Ideal A} (γ : PDStructure I) :
    jetOfPDDeRham A A γ = 0 :=
  @linearMap_subsingleton_zero _ _ _ _ _ _ _ _ (pdDiff_self_subsingleton γ) (jetOfPDDeRham A A γ)

/-- When PDDifferential A γ is Subsingleton (as happens when A = B with Algebra.id),
    the exterior power ⋀[A]^n (PDDifferential A γ) is Subsingleton for all n ≥ 1.

    Proof: exteriorPower A n M = (range (ι A)) ^ n. When M is Subsingleton,
    range (ι A) = ⊥ (since ι is linear and M = {0}). Then ⊥^n = ⊥ by
    `Submodule.bot_pow`. Finally `Submodule.subsingleton_iff_eq_bot` gives the result.
-/
theorem pdOmega_succ_subsingleton
    {A : Type*} [CommRing A] [Algebra A A]
    {I : Ideal A} {γ : PDStructure I}
    [hPDDiff : Subsingleton (PDDifferential A γ)]
    (q : ℕ) :
    Subsingleton (PDOmega A A γ (q + 1)) := by
  cases q with
  | zero =>
    have h := exteriorPower.oneEquiv A (PDDifferential A γ)
    exact ⟨fun x y => h.injective (Subsingleton.elim (h x) (h y))⟩
  | succ q =>
    exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt
      (fun _ => (0 : PDDifferential A γ))
      (by ext x; constructor
          · intro _; exact trivial
          · intro _; rw [Subsingleton.elim x 0]
            exact Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))      (q + 2) (by have : Nat.card (Fin 1) = 1 := Nat.card_fin _; omega)

/-- `PDOmega A A γ n` is Subsingleton for any positive `n` (not just `q + 1`).
    This is needed when the degree is a complex expression like `(j+1) + (i+1)`
    that doesn't syntactically match `q + 1`. -/
theorem pdOmega_subsingleton_of_pos
    {A : Type*} [CommRing A] [Algebra A A]
    {I : Ideal A} {γ : PDStructure I}
    [hPDDiff : Subsingleton (PDDifferential A γ)]
    {n : ℕ} (hn : 0 < n) :
    Subsingleton (PDOmega A A γ n) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ n => exact pdOmega_succ_subsingleton n



/-- `pdDeRhamDifferential` at positive degree is zero when A=B.
    Proof: factors through `jetOfPDDeRham = 0`, then `exteriorPower.map` of zero
    is zero, so the whole composition is zero. -/
theorem pdDeRhamDifferential_id_succ_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (ω : @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) (q + 1)) :
    @pdDeRhamDifferential (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ _ _ (truncVerschiebungIdealPD n hZ) (q + 1) ω = 0 := by
  haveI : Subsingleton (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
    pdDiff_self_subsingleton (truncVerschiebungIdealPD n hZ)
  exact @Subsingleton.elim _ (pdOmega_succ_subsingleton (q + 1)) _ _

/-! ## Standalone d_add and d_mul lemmas -/

/-- `pdDeRhamDifferential` is additive at degree 0. -/
theorem pdDeRhamDifferential_add_zero
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (b c : B) :
    pdDeRhamDifferential A B γ 0 (b + c) =
    pdDeRhamDifferential A B γ 0 b + pdDeRhamDifferential A B γ 0 c := by
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero,
    pdDeRhamDifferential_zero, universalPDDerivation_add]
  exact ιMulti_one_add A B γ (fun _ => universalPDDerivation A γ b)
    (fun _ => universalPDDerivation A γ c)

/-- `pdDeRhamDifferential` is additive at positive degree. -/
theorem pdDeRhamDifferential_add_succ
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (q : ℕ) (u v : PDOmega A B γ (q + 1)) :
    pdDeRhamDifferential A B γ (q + 1) (u + v) =
    pdDeRhamDifferential A B γ (q + 1) u + pdDeRhamDifferential A B γ (q + 1) v := by
  change (pdJetWedgeLM A B γ q
      (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) (u + v))).der =
    (pdJetWedgeLM A B γ q
      (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) u)).der +
    (pdJetWedgeLM A B γ q
      (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) v)).der
  simp only [LinearMap.map_add]
  exact (pdJetDerLM A B γ q).map_add _ _

/-- `pdDeRhamDifferential` is additive at all degrees. -/
theorem pdDeRhamDifferential_add
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (q : ℕ) (u v : PDOmega A B γ q) :
    pdDeRhamDifferential A B γ q (u + v) =
    pdDeRhamDifferential A B γ q u + pdDeRhamDifferential A B γ q v := by
  cases q with
  | zero => exact pdDeRhamDifferential_add_zero γ u v
  | succ q => exact pdDeRhamDifferential_add_succ γ q u v

/-! ### Graded commutativity: pdWedgeLeft a ω = (-1)^(n+1) • pdOmegaMul ω (ιMulti a) -/


/-! ### Transport toolkit: casts commute with d -/

private lemma pdDeRhamDifferential_pdOmegaCast {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (ω : PDOmega A B γ a) :
    pdOmegaCast A B γ (congrArg Nat.succ h) (pdDeRhamDifferential A B γ a ω) =
      pdDeRhamDifferential A B γ b (pdOmegaCast A B γ h ω) := by
  cases h; rfl

lemma pdOmegaCast_coe_transport {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a + 1 = b + 1)
    (x : PDOmega A B γ (a + 1)) :
    (pdOmegaCast A B γ h x : ExteriorAlgebra B (PDDifferential A γ)) =
      (x : ExteriorAlgebra B (PDDifferential A γ)) := by
  cases h; rfl

@[simp]
theorem eq_mp_eq_pdOmegaCast {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (x : PDOmega A B γ a) :
    Eq.mp (congrArg (PDOmega A B γ) h) x = pdOmegaCast A B γ h x := by
  rfl

/-! ### Exterior algebra graded commutativity -/

private lemma ExteriorAlgebra_ι_mul_ιMulti {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (a : PDDifferential A γ)
    (v : Fin (q + 1) → PDDifferential A γ) :
    ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B (q + 1) v =
      ExteriorAlgebra.ιMulti B (q + 2) (Fin.cons a v) := by
  conv_rhs => rw [ExteriorAlgebra.ιMulti_succ_apply]
  rw [Fin.cons_zero]
  rw [show Matrix.vecTail (Fin.cons a v) = v by funext i; rfl]

private lemma ExteriorAlgebra_ιMulti_mul_ι {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (v : Fin (q + 1) → PDDifferential A γ) (a : PDDifferential A γ) :
    ExteriorAlgebra.ιMulti B (q + 1) v * ExteriorAlgebra.ι B a =
      ((-1 : B) ^ (q + 1)) • (ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B (q + 1) v) := by
  induction q with
  | zero =>
    change ExteriorAlgebra.ιMulti B 1 v * ExteriorAlgebra.ι B a =
      ((-1 : B) ^ 1) • (ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B 1 v)
    rw [show ExteriorAlgebra.ιMulti B 1 v = ExteriorAlgebra.ι B (v 0) by
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]]
    have hswap : ExteriorAlgebra.ι B (v 0) * ExteriorAlgebra.ι B a =
        -(ExteriorAlgebra.ι B a * ExteriorAlgebra.ι B (v 0)) := by
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := B) (v 0) a)
    rw [hswap, show -(ExteriorAlgebra.ι B a * ExteriorAlgebra.ι B (v 0)) =
        (-1 : B) • (ExteriorAlgebra.ι B a * ExteriorAlgebra.ι B (v 0)) from
        (neg_one_smul B _).symm, pow_one]
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rw [mul_assoc]
    rw [ih (Matrix.vecTail v)]
    haveI : SMulCommClass B (ExteriorAlgebra B (PDDifferential A γ))
        (ExteriorAlgebra B (PDDifferential A γ)) :=
      Algebra.to_smulCommClass
    rw [mul_smul_comm]
    rw [← mul_assoc]
    have hswap : ExteriorAlgebra.ι B (v 0) * ExteriorAlgebra.ι B a =
        -(ExteriorAlgebra.ι B a * ExteriorAlgebra.ι B (v 0)) := by
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := B) (v 0) a)
    rw [hswap]
    have hneg : -(ExteriorAlgebra.ι B a * ExteriorAlgebra.ι B (v 0)) *
        ExteriorAlgebra.ιMulti B (q + 1) (Matrix.vecTail v) =
        -(ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B (q + 2) v) := by
      rw [neg_mul, mul_assoc, ← ExteriorAlgebra.ιMulti_succ_apply]
    rw [hneg]
    rw [← ExteriorAlgebra.ιMulti_succ_apply]
    suffices h : ∀ z : ExteriorAlgebra B (PDDifferential A γ), (-1 : B) ^ (q + 1) • (-z) = (-1 : B) ^ (q + 1 + 1) • z from h _
    intro z
    have h1 : (-z : ExteriorAlgebra B (PDDifferential A γ)) = (-1 : B) • z := (neg_one_smul B z).symm
    rw [h1]
    exact (smul_smul ((-1 : B) ^ (q + 1)) (-1) z).symm ▸ by
      congr 1
      ring

lemma exterior_commute_1form {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (x : ExteriorAlgebra B (PDDifferential A γ))
    (hx : x ∈ ⋀[B]^(q + 1) (PDDifferential A γ)) (a : PDDifferential A γ) :
    x * ExteriorAlgebra.ι B a =
      ((-1 : B) ^ (q + 1)) • (ExteriorAlgebra.ι B a * x) := by
  letI : Module B (PDDifferential A γ) := inferInstance
  letI : Module B (ExteriorAlgebra B (PDDifferential A γ)) := Algebra.toModule
  letI : Algebra B (ExteriorAlgebra B (PDDifferential A γ)) := inferInstance
  haveI : SMulCommClass B (ExteriorAlgebra B (PDDifferential A γ))
      (ExteriorAlgebra B (PDDifferential A γ)) :=
    Algebra.to_smulCommClass
  haveI : IsScalarTower B (ExteriorAlgebra B (PDDifferential A γ))
      (ExteriorAlgebra B (PDDifferential A γ)) := IsScalarTower.right
  have hmem : x ∈ Submodule.span B
      (Set.range (ExteriorAlgebra.ιMulti (R := B) (n := q + 1) (M := PDDifferential A γ))
        : Set (ExteriorAlgebra B (PDDifferential A γ))) := by
    have key := ExteriorAlgebra.ιMulti_span_fixedDegree (R := B) (n := q + 1) (M := PDDifferential A γ)
    rw [← key] at hx
    exact hx
  exact Submodule.span_induction
    (fun y hy => by obtain ⟨v, rfl⟩ := hy; exact ExteriorAlgebra_ιMulti_mul_ι q v a)
    (by simp only [zero_mul, mul_zero, smul_zero])
    (fun y z _ _ h1 h2 => by
      rw [add_mul, h1, h2]
      rw [mul_add]
      simp [smul_add])
    (fun c y _ h1 => by
      calc
        (c • y) * ExteriorAlgebra.ι B a = c • (y * ExteriorAlgebra.ι B a) := by rw [smul_mul_assoc]
        _ = c • ((-1 : B) ^ (q + 1) • (ExteriorAlgebra.ι B a * y)) := by rw [h1]
        _ = ((-1 : B) ^ (q + 1)) • (c • (ExteriorAlgebra.ι B a * y)) := by
              rw [smul_smul, smul_smul, mul_comm]
        _ = ((-1 : B) ^ (q + 1)) • (ExteriorAlgebra.ι B a * (c • y)) := by
              rw [Algebra.mul_smul_comm])
    hmem

/-- A homogeneous exterior form commutes past an arbitrary homogeneous form
with the Koszul sign. The proof first moves past the generators of a pure
wedge, then extends across the fixed-degree spanning family. -/
theorem exterior_commute_homogeneous {A : Type _} {B : Type _}
    [CommRing A] [CommRing B] [Algebra A B] {I : Ideal B}
    {γ : PDStructure I} (i j : ℕ)
    (x : ExteriorAlgebra B (PDDifferential A γ))
    (hx : x ∈ ⋀[B]^(i + 1) (PDDifferential A γ))
    (y : ExteriorAlgebra B (PDDifferential A γ))
    (hy : y ∈ ⋀[B]^(j + 1) (PDDifferential A γ)) :
    x * y = ((-1 : B) ^ ((i + 1) * (j + 1))) • (y * x) := by
  let s : B := (-1 : B) ^ ((i + 1) * (j + 1))
  have hpure : ∀ k (v : Fin (k + 1) → PDDifferential A γ),
      x * ExteriorAlgebra.ιMulti B (k + 1) v =
        ((-1 : B) ^ ((i + 1) * (k + 1))) •
          (ExteriorAlgebra.ιMulti B (k + 1) v * x) := by
    intro k
    induction k with
    | zero =>
        intro v
        simpa [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]
          using exterior_commute_1form (A := A) (B := B) (γ := γ) i x hx (v 0)
    | succ k ih =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply]
        have hfirst := exterior_commute_1form (A := A) (B := B) (γ := γ)
          i x hx (v 0)
        let s₁ : B := (-1 : B) ^ (i + 1)
        let s₂ : B := (-1 : B) ^ ((i + 1) * (k + 1))
        calc
          x * (ExteriorAlgebra.ι B (v 0) *
              ExteriorAlgebra.ιMulti B (k + 1) (Matrix.vecTail v))
              = (x * ExteriorAlgebra.ι B (v 0)) *
                  ExteriorAlgebra.ιMulti B (k + 1) (Matrix.vecTail v) := by
                    rw [← mul_assoc]
          _ = (s₁ • (ExteriorAlgebra.ι B (v 0) * x)) *
                ExteriorAlgebra.ιMulti B (k + 1) (Matrix.vecTail v) := by
                  rw [hfirst]
          _ = s₁ • (ExteriorAlgebra.ι B (v 0) *
                (x * ExteriorAlgebra.ιMulti B (k + 1) (Matrix.vecTail v))) := by
                  rw [smul_mul_assoc, mul_assoc]
          _ = s₁ • (ExteriorAlgebra.ι B (v 0) *
                (s₂ • (ExteriorAlgebra.ιMulti B (k + 1)
                  (Matrix.vecTail v) * x))) := by rw [ih]
          _ = ((-1 : B) ^ ((i + 1) * (k + 2))) •
                ((ExteriorAlgebra.ι B (v 0) *
                    ExteriorAlgebra.ιMulti B (k + 1) (Matrix.vecTail v)) * x) := by
                  have hcoef : s₁ * s₂ = (-1 : B) ^ ((i + 1) * (k + 2)) := by
                    dsimp [s₁, s₂]
                    rw [← pow_add]
                    congr 1
                    ring
                  rw [Algebra.mul_smul_comm, smul_smul, hcoef]
                  congr 1
                  rw [← mul_assoc]
  have hspan : y ∈ Submodule.span B
      (Set.range (ExteriorAlgebra.ιMulti B (j + 1) :
        (Fin (j + 1) → PDDifferential A γ) → ExteriorAlgebra B
          (PDDifferential A γ))) := by
    change y ∈ ⋀[B]^(j + 1) (PDDifferential A γ) at hy
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree (R := B)
      (n := j + 1) (M := PDDifferential A γ)] at hy
    exact hy
  exact Submodule.span_induction
    (p := fun z _ => x * z = s • (z * x))
    (fun z hz => by
      obtain ⟨v, rfl⟩ := hz
      simpa [s] using hpure j v)
    (by simp)
    (by
      intro z w _ _ hz hw
      rw [mul_add, hz, hw, add_mul, smul_add])
    (by
      intro c z _ hz
      calc
        x * (c • z) = c • (x * z) := Algebra.mul_smul_comm _ _ _
        _ = c • (s • (z * x)) := congrArg (fun t => c • t) hz
        _ = s • (c • (z * x)) := by rw [smul_smul, smul_smul, mul_comm c s]
        _ = s • ((c • z) * x) := by rw [smul_mul_assoc])
    hspan

set_option maxHeartbeats 400000 in
private lemma exterior_ι_left_commute {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (x : ExteriorAlgebra B (PDDifferential A γ))
    (hx : x ∈ ⋀[B]^(q + 1) (PDDifferential A γ)) (a : PDDifferential A γ) :
    ExteriorAlgebra.ι B a * x = ((-1 : B) ^ (q + 1)) • (x * ExteriorAlgebra.ι B a) := by
  have h := exterior_commute_1form (A := A) (B := B) (γ := γ) q x hx a
  have hsign : (-1 : B) ^ (q + 1) * (-1 : B) ^ (q + 1) = 1 := by
    rw [← pow_add]
    rw [show (q + 1) + (q + 1) = 2 * (q + 1) by omega]
    rw [pow_mul]
    norm_num
  -- h : x * ι a = (-1)^(q+1) • (ι a * x)
  calc
    ExteriorAlgebra.ι B a * x
        = ((-1 : B) ^ (q + 1) * (-1 : B) ^ (q + 1)) • (ExteriorAlgebra.ι B a * x) := by
            rw [hsign, one_smul]
    _ = (-1 : B) ^ (q + 1) • ((-1 : B) ^ (q + 1) • (ExteriorAlgebra.ι B a * x)) := by
            rw [← smul_smul]
    _ = (-1 : B) ^ (q + 1) • (x * ExteriorAlgebra.ι B a) := by
            rw [← h]

set_option maxHeartbeats 400000 in
private lemma d0_form_mul_comm {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (η : B) (ω : PDOmega A B γ (q + 1)) :
    ((pdDeRhamDifferential A B γ 0 η) : ExteriorAlgebra B (PDDifferential A γ)) *
        (ω : ExteriorAlgebra B (PDDifferential A γ)) =
      ((-1 : B) ^ (q + 1)) •
        ((ω : ExteriorAlgebra B (PDDifferential A γ)) *
          (pdDeRhamDifferential A B γ 0 η : ExteriorAlgebra B (PDDifferential A γ))) := by
  have h := exterior_ι_left_commute (A := A) (B := B) (γ := γ) q
      (ω : ExteriorAlgebra B (PDDifferential A γ)) ω.property
      (universalPDDerivation A γ η)
  -- h : ι (uPD η) * ω = (-1)^(q+1) • (ω * ι (uPD η))
  simpa [pdDeRhamDifferential_zero] using h

/-! ### B-linearity of pdOmegaMul in the second argument -/

/-- `pdOmegaMul` is homogeneous in the second argument: `pdOmegaMul x (c • y) = c • pdOmegaMul x y`.
Follows from the B-bilinearity of the exterior algebra product. -/
theorem pdOmegaMul_smul_right
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I}
    {i j : ℕ} (x : PDOmega A B γ i) (c : B) (y : PDOmega A B γ j) :
    pdOmegaMul A B γ x (c • y) = c • pdOmegaMul A B γ x y := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          -- x, y : B, degree 0 (the module action on B is multiplication)
          simp [pdOmegaMul, smul_eq_mul]
          ring
      | succ j =>
          -- x : B, y : PDOmega (j+1)
          simp [pdOmegaMul]
          rw [smul_smul, smul_smul, mul_comm]
  | succ i =>
      cases j with
      | zero =>
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast_coe_succ, smul_smul, mul_comm]
      | succ j =>
          apply Subtype.ext
          change (x.1 : ExteriorAlgebra B (PDDifferential A γ)) *
              (c • (y.1 : ExteriorAlgebra B (PDDifferential A γ))) =
            c • ((x.1 : ExteriorAlgebra B (PDDifferential A γ)) *
              (y.1 : ExteriorAlgebra B (PDDifferential A γ)))
          exact Algebra.mul_smul_comm c x.1 y.1

/-- `pdOmegaMul` is homogeneous in the first argument: `pdOmegaMul (c • x) y = c • pdOmegaMul x y`. -/
theorem pdOmegaMul_smul_left
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I}
    {i j : ℕ} (c : B) (x : PDOmega A B γ i) (y : PDOmega A B γ j) :
    pdOmegaMul A B γ (c • x) y = c • pdOmegaMul A B γ x y := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          -- x, y : B, degree 0
          simp [pdOmegaMul, smul_eq_mul]
          ring
      | succ j =>
          -- x : B, y : PDOmega (j+1): (c • x) • y = c • (x • y)
          simp [pdOmegaMul]
          exact (smul_smul c x y).symm
  | succ i =>
      cases j with
      | zero =>
          -- y • (c • x) = c • (y • x)
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast_coe_succ]
          exact smul_comm y c x.1
      | succ j =>
          apply Subtype.ext
          change (c • (x.1 : ExteriorAlgebra B (PDDifferential A γ))) *
              (y.1 : ExteriorAlgebra B (PDDifferential A γ)) =
            c • ((x.1 : ExteriorAlgebra B (PDDifferential A γ)) *
              (y.1 : ExteriorAlgebra B (PDDifferential A γ)))
          exact smul_mul_assoc c x.1 y.1

private lemma pdOmegaMul_ιMulti_one_left {A : Type _} {B : Type _} [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (a : PDDifferential A γ)
    (v : Fin (q + 1) → PDDifferential A γ) :
    pdOmegaMul A B γ (i := 1) (j := q + 1)
      (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => a))
      (exteriorPower.ιMulti B (q + 1) v) =
      exteriorPower.ιMulti B (q + 2) (Fin.cons a v) := by
  apply Subtype.ext
  rw [pdOmegaMul]
  dsimp
  change ExteriorAlgebra.ιMulti B 1 (fun _ : Fin 1 => a) * ExteriorAlgebra.ιMulti B (q + 1) v =
    ExteriorAlgebra.ιMulti B (q + 2) (Fin.cons a v)
  rw [show ExteriorAlgebra.ιMulti B 1 (fun _ : Fin 1 => a) = ExteriorAlgebra.ι B a by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]]
  exact ExteriorAlgebra_ι_mul_ιMulti (A := A) (B := B) (γ := γ) q a v

/-- Multiplying an exact wedge on the left by a degree-one exact generator
concatenates that generator with the wedge. This public wrapper is used to
prove uniqueness of maps out of the raw PD de Rham algebra by induction on
the number of universal differentials in an exact wedge. -/
theorem pdOmegaMul_ιMulti_one_left_public {A : Type _} {B : Type _}
    [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I}
    (q : ℕ) (a : PDDifferential A γ)
    (v : Fin (q + 1) → PDDifferential A γ) :
    pdOmegaMul A B γ (i := 1) (j := q + 1)
      (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => a))
      (exteriorPower.ιMulti B (q + 1) v) =
      exteriorPower.ιMulti B (q + 2) (Fin.cons a v) :=
  pdOmegaMul_ιMulti_one_left q a v

private theorem pdDSWedge_eq_pdOmegaMul
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (n : ℕ) (s : B) (ω : PDOmega A B γ (n + 1)) :
    pdDSWedge A B γ n s ω =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 s) ω := by
  let f : PDOmega A B γ (n + 1) →ₗ[B] PDOmega A B γ (n + 2) :=
    pdWedgeLeft A B γ n (universalPDDerivation A γ s)
  let g : PDOmega A B γ (n + 1) →ₗ[B] PDOmega A B γ (n + 2) :=
    { toFun := fun ω => pdOmegaMul A B γ (i := 1) (j := n + 1)
        (pdDeRhamDifferential A B γ 0 s) ω
      map_add' := by
        intro x y
        exact pdOmegaMul_add A B γ (pdDeRhamDifferential A B γ 0 s) x y
      map_smul' := by
        intro b x
        apply Subtype.ext
        show
          ExteriorAlgebra.ιMulti B 1 _ * (b • x).1 =
            b • (ExteriorAlgebra.ιMulti B 1 _ * x.1)
        exact Algebra.mul_smul_comm _ _ _ }
  have hfg : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change pdWedgeLeft A B γ n (universalPDDerivation A γ s) (exteriorPower.ιMulti B (n + 1) v) =
      pdOmegaMul A B γ (i := 1) (j := n + 1)
        (pdDeRhamDifferential A B γ 0 s) (exteriorPower.ιMulti B (n + 1) v)
    rw [pdWedgeLeft_ιMulti]
    rw [pdDeRhamDifferential_zero]
    exact (pdOmegaMul_ιMulti_one_left (A := A) (B := B) (γ := γ) n
      (universalPDDerivation A γ s) v).symm
  dsimp [g] at hfg
  exact DFunLike.congr_fun hfg ω

/-! ### Transport of the graded-Leibniz statement across degree casts -/

/-- `pdOmegaCast` along a degree equality commutes with addition. -/
private lemma pdOmegaCast_add {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (x y : PDOmega A B γ a) :
    pdOmegaCast A B γ h (x + y) = pdOmegaCast A B γ h x + pdOmegaCast A B γ h y := by
  cases h
  rfl

/-- `pdOmegaCast` along a degree equality commutes with the integer scalar action. -/
private lemma pdOmegaCast_zsmul {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (z : ℤ) (x : PDOmega A B γ a) :
    pdOmegaCast A B γ h (z • x) = z • pdOmegaCast A B γ h x := by
  cases h
  rfl

/-- `pdOmegaCast` along a degree equality commutes with the `B`-scalar action. -/
private lemma pdOmegaCast_smul {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (c : B) (x : PDOmega A B γ a) :
    pdOmegaCast A B γ h (c • x) = c • pdOmegaCast A B γ h x := by
  cases h
  rfl

/-- The degree cast preserves zero. -/
@[simp] private lemma pdOmegaCast_zero {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b) :
    pdOmegaCast A B γ h (0 : PDOmega A B γ a) = (0 : PDOmega A B γ b) := by
  cases h
  rfl

/-- The exterior derivative vanishes on zero at every degree. -/
@[simp] private lemma pdDeRhamDifferential_zero_of_zero
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {n : ℕ} :
    pdDeRhamDifferential A B γ n (0 : PDOmega A B γ n) = 0 := by
  cases n with
  | zero =>
      simp only [pdDeRhamDifferential]
      rw [show (fun _ : Fin 1 => universalPDDerivation A γ (0 : B)) =
          (0 : Fin 1 → PDDifferential A γ) from by
        funext i; exact map_zero (universalPDDerivation A γ)]
      exact ιMulti_one_zero A B γ
  | succ n => simp [pdDeRhamDifferential]

/-- Transport along a degree equality preserves addition. -/
private lemma eq_mp_congrArg_add {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (x y : PDOmega A B γ a) :
    Eq.mp (congrArg (PDOmega A B γ) h) (x + y) =
      Eq.mp (congrArg (PDOmega A B γ) h) x + Eq.mp (congrArg (PDOmega A B γ) h) y := by
  cases h
  rfl

/-- Transport along a degree equality commutes with the `B`-scalar action. -/
private lemma eq_mp_congrArg_smul {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (c : B) (x : PDOmega A B γ a) :
    Eq.mp (congrArg (PDOmega A B γ) h) (c • x) =
      c • Eq.mp (congrArg (PDOmega A B γ) h) x := by
  cases h
  rfl

/-- Transport along a degree equality commutes with the integer scalar action. -/
private lemma eq_mp_congrArg_zsmul {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b)
    (z : ℤ) (x : PDOmega A B γ a) :
    Eq.mp (congrArg (PDOmega A B γ) h) (z • x) =
      z • Eq.mp (congrArg (PDOmega A B γ) h) x := by
  cases h
  rfl

/-- Transport along a degree equality preserves zero. -/
private lemma eq_mp_congrArg_zero {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b) :
    Eq.mp (congrArg (PDOmega A B γ) h) (0 : PDOmega A B γ a) =
      (0 : PDOmega A B γ b) := by
  cases h
  rfl

/-- Transport along a degree equality preserves zero, in the `cast` form. -/
private lemma cast_congrArg_zero {α : ℕ → Type*} [∀ n, Zero (α n)] {a b : ℕ} (h : a = b) :
    cast (congrArg α h) (0 : α a) = (0 : α b) := by
  cases h
  rfl

/-- The integer scalar action commutes with the `B`-scalar action. -/
private lemma zsmul_smul_comm {B M : Type _} [CommRing B] [AddCommGroup M] [Module B M]
    (z : ℤ) (c : B) (x : M) : z • (c • x) = c • (z • x) := by
  rw [← Int.cast_smul_eq_zsmul (R := B), smul_comm, Int.cast_smul_eq_zsmul]

/-- Twisted `B`-linearity of the exterior derivative at every degree:
`d (b • u) = (d b) · u + b • d u`. -/
private lemma pdDeRhamDifferential_smul_leibniz
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (n : ℕ) (b : B) (u : PDOmega A B γ n) :
    pdDeRhamDifferential A B γ n (b • u) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 b) u +
        b • pdDeRhamDifferential A B γ n u := by
  cases n with
  | zero =>
      change pdDeRhamDifferential A B γ 0 (b * u) =
        pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 b) u +
          b • pdDeRhamDifferential A B γ 0 u
      rw [pdDeRhamDifferential_leibniz_zero (A := A) (B := B) (γ := γ) (b := b) (s := u)]
      congr 1
      apply Subtype.ext
      simp only [pdOmegaMul]
      rw [pdOmegaCast_coe_succ]
      rw [Submodule.coe_smul]
      rw [pdDeRhamDifferential_zero]
      rw [show (fun _ : Fin 1 => u • universalPDDerivation A γ b) =
          u • (fun _ : Fin 1 => universalPDDerivation A γ b) from by
        funext; rfl]
      rw [ιMulti_one_smul]
      rw [Submodule.coe_smul]
  | succ n =>
      rw [pdDeRhamDifferential_leibniz_succ (γ := γ) (q := n) (b := b) (ω := u)]
      rw [pdDSWedge_eq_pdOmegaMul (γ := γ) (n := n) (s := b) (ω := u)]

/-- The exterior derivative vanishes on exact wedges at every degree. -/
private lemma pdDeRhamDifferential_pdExactWedge_eq_zero
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I) (n : ℕ) (h : Fin n → B) :
    pdDeRhamDifferential A B γ n (pdExactWedge A B γ n h) = 0 := by
  cases n with
  | zero =>
      change pdDeRhamDifferential A B γ 0 (0 : B) = 0
      simp only [pdDeRhamDifferential]
      rw [show (fun _ : Fin 1 => universalPDDerivation A γ (0 : B)) =
          (0 : Fin 1 → PDDifferential A γ) from by
        funext i; exact map_zero (universalPDDerivation A γ)]
      exact ιMulti_one_zero A B γ
  | succ n =>
      simpa [pdExactWedge] using pdDeRhamDifferential_exact_iMulti A B γ n h

/-- The degree cast is injective (it is a transport along an equality). -/
private lemma pdOmegaCast_injective {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} {γ : PDStructure I} {a b : ℕ} (h : a = b) :
    Function.Injective (pdOmegaCast A B γ h) := by
  cases h
  intro x y hxy
  simpa [pdOmegaCast] using hxy

set_option maxHeartbeats 600000 in
/-- The wedge of two exact wedges is an exact wedge (up to the degree commutation). -/
private lemma pdOmegaMul_pdExactWedge
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (g : Fin (i + 1) → B) (h : Fin (j + 1) → B) :
    pdOmegaCast A B γ (by omega : (j + 1) + (i + 1) = (i + 1) + (j + 1))
      (pdOmegaMul A B γ (pdExactWedge A B γ (i + 1) g) (pdExactWedge A B γ (j + 1) h)) =
      pdExactWedge A B γ ((i + 1) + (j + 1)) (Fin.append g h) := by
  apply Subtype.ext
  rw [pdOmegaCast_coe_succ]
  rw [pdOmegaMul_coe]
  simp only [pdExactWedge]
  simp only [exteriorPower.ιMulti_apply_coe]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext k
  by_cases hk : (k : ℕ) < i + 1
  · simp [Fin.append, Fin.addCases, hk]
  · simp [Fin.append, Fin.addCases, hk]

/-- The differential of the wedge of two exact wedges vanishes. -/
private lemma pdDeRhamDifferential_mul_pdExactWedge
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (g : Fin (i + 1) → B) (h : Fin (j + 1) → B) :
    pdDeRhamDifferential A B γ ((j + 1) + (i + 1))
      (pdOmegaMul A B γ (pdExactWedge A B γ (i + 1) g) (pdExactWedge A B γ (j + 1) h)) = 0 := by
  have hdeg : (j + 1) + (i + 1) = (i + 1) + (j + 1) := by omega
  have hd : pdDeRhamDifferential A B γ ((i + 1) + (j + 1))
      (pdOmegaCast A B γ hdeg
        (pdOmegaMul A B γ (pdExactWedge A B γ (i + 1) g) (pdExactWedge A B γ (j + 1) h))) = 0 := by
    rw [pdOmegaMul_pdExactWedge]
    exact pdDeRhamDifferential_pdExactWedge_eq_zero γ ((i + 1) + (j + 1)) (Fin.append g h)
  have hcomm := pdDeRhamDifferential_pdOmegaCast (h := hdeg)
    (pdOmegaMul A B γ (pdExactWedge A B γ (i + 1) g) (pdExactWedge A B γ (j + 1) h))
  rw [← hcomm] at hd
  rw [← pdOmegaCast_zero (h := congrArg Nat.succ hdeg)] at hd
  exact (pdOmegaCast_injective (congrArg Nat.succ hdeg)) hd

/-- Wedging with a degree-zero differential is associative on the left:
`(d c) · (ω · η) = ((d c) · ω) · η`. -/
private theorem pdOmegaMul_d0_left_assoc
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (c : B) (ω : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) :
    pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) (pdOmegaMul A B γ ω η) =
      pdOmegaMul A B γ (pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) ω) η := by
  have h := pdOmegaMul_assoc A B γ (x := pdDeRhamDifferential A B γ 0 c) (y := ω) (z := η)
    (i := 1) (j := i + 1) (k := j + 1)
    (by omega : (j + 1) + ((i + 1) + 1) = ((j + 1) + (i + 1)) + 1)
  simpa using h.symm

/-- Moving a degree-zero differential past a `(i+1)`-form to the right introduces
the sign `(-1)^(i+1)`: `(d c) · (ω · η) = (-1)^(i+1) • (ω · ((d c) · η))`. -/
private theorem pdOmegaMul_d0_right_comm
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (c : B) (ω : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) :
    pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) (pdOmegaMul A B γ ω η) =
      Eq.mp (congrArg (PDOmega A B γ) (by omega : ((j + 1) + 1) + (i + 1) = ((j + 1) + (i + 1)) + 1))
        ((-1 : ℤ) ^ (i + 1) • pdOmegaMul A B γ ω
          (pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) η)) := by
  apply Subtype.ext
  rw [eq_mp_eq_pdOmegaCast]
  rw [pdOmegaCast_coe_transport]
  rw [← Int.cast_smul_eq_zsmul (R := B)]
  rw [Submodule.coe_smul]
  rw [pdOmegaMul_coe, pdOmegaMul_coe, pdOmegaMul_coe, pdOmegaMul_coe]
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  calc
    (pdDeRhamDifferential A B γ 0 c : ExteriorAlgebra B (PDDifferential A γ)) * (ω.1 * η.1)
        = ((pdDeRhamDifferential A B γ 0 c : ExteriorAlgebra B (PDDifferential A γ)) * ω.1) * η.1 := by
            rw [← mul_assoc]
    _ = (((-1 : B) ^ (i + 1)) • (ω.1 * (pdDeRhamDifferential A B γ 0 c : ExteriorAlgebra B (PDDifferential A γ)))) * η.1 := by
            rw [d0_form_mul_comm]
    _ = ((-1 : B) ^ (i + 1)) • ((ω.1 * (pdDeRhamDifferential A B γ 0 c : ExteriorAlgebra B (PDDifferential A γ))) * η.1) := by
            rw [smul_mul_assoc]
    _ = ((-1 : B) ^ (i + 1)) • (ω.1 * ((pdDeRhamDifferential A B γ 0 c : ExteriorAlgebra B (PDDifferential A γ)) * η.1)) := by
            rw [mul_assoc]
  omega

/-- The graded-Leibniz defect at degrees `(i+1, j+1)`. -/
private def leibDefect
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (ω : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) : Prop :=
  pdDeRhamDifferential A B γ ((j + 1) + (i + 1)) (pdOmegaMul A B γ ω η) =
    pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η +
      Eq.mp (congrArg (PDOmega A B γ) (by omega : ((j + 1) + 1) + (i + 1) = ((j + 1) + (i + 1)) + 1))
        ((-1 : ℤ) ^ (i + 1) • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ (j + 1) η))

private lemma leibDefect_zero_left
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (η : PDOmega A B γ (j + 1)) :
    leibDefect γ i j 0 η := by
  unfold leibDefect
  rw [pdOmegaMul_zero_left]
  rw [pdDeRhamDifferential_zero_of_zero]
  rw [pdDeRhamDifferential_zero_of_zero]
  rw [pdOmegaMul_zero_left]
  rw [pdOmegaMul_zero_left]
  rw [smul_zero]
  rw [eq_mp_congrArg_zero]
  simp
  omega

private lemma leibDefect_zero_right
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (ω : PDOmega A B γ (i + 1)) :
    leibDefect γ i j ω 0 := by
  unfold leibDefect
  rw [pdOmegaMul_zero_right]
  rw [pdDeRhamDifferential_zero_of_zero]
  rw [pdDeRhamDifferential_zero_of_zero]
  rw [pdOmegaMul_zero_right]
  rw [pdOmegaMul_zero_right]
  rw [smul_zero]
  rw [eq_mp_congrArg_zero]
  simp
  omega

private lemma leibDefect_add_left
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (ω₁ ω₂ : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) :
    leibDefect γ i j ω₁ η → leibDefect γ i j ω₂ η → leibDefect γ i j (ω₁ + ω₂) η := by
  intro h₁ h₂
  unfold leibDefect at h₁ h₂ ⊢
  rw [pdOmegaMul_add_left]
  rw [pdDeRhamDifferential_add]
  rw [show pdDeRhamDifferential A B γ (i + 1) (ω₁ + ω₂) =
      pdDeRhamDifferential A B γ (i + 1) ω₁ + pdDeRhamDifferential A B γ (i + 1) ω₂ from
    pdDeRhamDifferential_add γ (i + 1) ω₁ ω₂]
  rw [pdOmegaMul_add_left]
  rw [show pdOmegaMul A B γ (ω₁ + ω₂) (pdDeRhamDifferential A B γ (j + 1) η) =
      pdOmegaMul A B γ ω₁ (pdDeRhamDifferential A B γ (j + 1) η) +
      pdOmegaMul A B γ ω₂ (pdDeRhamDifferential A B γ (j + 1) η) from
    pdOmegaMul_add_left A B γ ω₁ ω₂ (pdDeRhamDifferential A B γ (j + 1) η)]
  rw [smul_add]
  rw [eq_mp_congrArg_add]
  rw [h₁, h₂]
  abel
  omega

private lemma leibDefect_add_right
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (ω : PDOmega A B γ (i + 1)) (η₁ η₂ : PDOmega A B γ (j + 1)) :
    leibDefect γ i j ω η₁ → leibDefect γ i j ω η₂ → leibDefect γ i j ω (η₁ + η₂) := by
  intro h₁ h₂
  unfold leibDefect at h₁ h₂ ⊢
  rw [pdOmegaMul_add]
  rw [pdDeRhamDifferential_add]
  rw [show pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) (η₁ + η₂) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η₁ +
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η₂ from
    pdOmegaMul_add A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η₁ η₂]
  rw [show pdDeRhamDifferential A B γ (j + 1) (η₁ + η₂) =
      pdDeRhamDifferential A B γ (j + 1) η₁ + pdDeRhamDifferential A B γ (j + 1) η₂ from
    pdDeRhamDifferential_add γ (j + 1) η₁ η₂]
  rw [pdOmegaMul_add]
  rw [smul_add]
  rw [eq_mp_congrArg_add]
  rw [h₁, h₂]
  abel
  omega

private lemma leibDefect_smul_left
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (c : B) (ω : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) :
    leibDefect γ i j ω η → leibDefect γ i j (c • ω) η := by
  intro h
  unfold leibDefect at h ⊢
  rw [show pdOmegaMul A B γ (c • ω) η = c • pdOmegaMul A B γ ω η from
    pdOmegaMul_smul_left c ω η]
  rw [pdDeRhamDifferential_smul_leibniz γ ((j + 1) + (i + 1)) c (pdOmegaMul A B γ ω η)]
  rw [show pdDeRhamDifferential A B γ (i + 1) (c • ω) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) ω + c • pdDeRhamDifferential A B γ (i + 1) ω from
    pdDeRhamDifferential_smul_leibniz γ (i + 1) c ω]
  rw [pdOmegaMul_add_left]
  rw [show pdOmegaMul A B γ (c • pdDeRhamDifferential A B γ (i + 1) ω) η =
      c • pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η from
    pdOmegaMul_smul_left c (pdDeRhamDifferential A B γ (i + 1) ω) η]
  rw [show pdOmegaMul A B γ (c • ω) (pdDeRhamDifferential A B γ (j + 1) η) =
      c • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ (j + 1) η) from
    pdOmegaMul_smul_left c ω (pdDeRhamDifferential A B γ (j + 1) η)]
  rw [pdOmegaMul_d0_left_assoc]
  have hc : c • pdDeRhamDifferential A B γ ((j + 1) + (i + 1)) (pdOmegaMul A B γ ω η) =
      c • pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η +
        Eq.mp (congrArg (PDOmega A B γ) (by omega : ((j + 1) + 1) + (i + 1) = ((j + 1) + (i + 1)) + 1))
          ((-1 : ℤ) ^ (i + 1) • (c • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ (j + 1) η))) := by
    rw [h]
    rw [smul_add]
    congr 1
    rw [← eq_mp_congrArg_smul]
    rw [← zsmul_smul_comm]
    omega
  rw [hc]
  abel

private lemma leibDefect_smul_right
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (c : B) (ω : PDOmega A B γ (i + 1)) (η : PDOmega A B γ (j + 1)) :
    leibDefect γ i j ω η → leibDefect γ i j ω (c • η) := by
  intro h
  unfold leibDefect at h ⊢
  rw [show pdOmegaMul A B γ ω (c • η) = c • pdOmegaMul A B γ ω η from
    pdOmegaMul_smul_right ω c η]
  rw [pdDeRhamDifferential_smul_leibniz γ ((j + 1) + (i + 1)) c (pdOmegaMul A B γ ω η)]
  rw [show pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) (c • η) =
      c • pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η from
    pdOmegaMul_smul_right (pdDeRhamDifferential A B γ (i + 1) ω) c η]
  rw [show pdDeRhamDifferential A B γ (j + 1) (c • η) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 c) η + c • pdDeRhamDifferential A B γ (j + 1) η from
    pdDeRhamDifferential_smul_leibniz γ (j + 1) c η]
  rw [pdOmegaMul_add]
  rw [show pdOmegaMul A B γ ω (c • pdDeRhamDifferential A B γ (j + 1) η) =
      c • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ (j + 1) η) from
    pdOmegaMul_smul_right ω c (pdDeRhamDifferential A B γ (j + 1) η)]
  rw [pdOmegaMul_d0_right_comm]
  rw [smul_add]
  rw [eq_mp_congrArg_add]
  have hc : c • pdDeRhamDifferential A B γ ((j + 1) + (i + 1)) (pdOmegaMul A B γ ω η) =
      c • pdOmegaMul A B γ (pdDeRhamDifferential A B γ (i + 1) ω) η +
        Eq.mp (congrArg (PDOmega A B γ) (by omega : ((j + 1) + 1) + (i + 1) = ((j + 1) + (i + 1)) + 1))
          ((-1 : ℤ) ^ (i + 1) • (c • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ (j + 1) η))) := by
    rw [h]
    rw [smul_add]
    congr 1
    rw [← eq_mp_congrArg_smul]
    rw [← zsmul_smul_comm]
    omega
  rw [hc]
  abel
  omega

private lemma leibDefect_pdExactWedge
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (g : Fin (i + 1) → B) (h : Fin (j + 1) → B) :
    leibDefect γ i j (pdExactWedge A B γ (i + 1) g) (pdExactWedge A B γ (j + 1) h) := by
  unfold leibDefect
  rw [pdDeRhamDifferential_mul_pdExactWedge]
  rw [pdDeRhamDifferential_pdExactWedge_eq_zero]
  rw [pdDeRhamDifferential_pdExactWedge_eq_zero]
  simp [pdOmegaMul_zero_left, pdOmegaMul_zero_right, eq_mp_congrArg_zero]
  · rw [cast_congrArg_zero]
    omega

/-- The graded Leibniz rule for `pdDeRhamDifferential` with `pdOmegaMul`, all degrees.

**All cases proved, 0 sorrys.**

Case (0,0): Uses `pdDeRhamDifferential_leibniz_zero` and `ιMulti_one_smul`.
Case (0,j+1): Uses `pdDeRhamDifferential_leibniz_succ` and `pdWedgeLeft_ιMulti`.
Case (i+1,0): Uses `pdDeRhamDifferential_leibniz_succ`, `pdDSWedge_eq_pdOmegaMul`,
  and `d0_form_mul_comm` (graded commutativity of a 1-form with an (i+1)-form)
  to resolve the sign issue.
Case (i+1,j+1): Double span induction over the exact-wedge spanning sets.
  The LeibDefect is B-bilinear, so it suffices to check it on generators
  `ιMulti i g` and `ιMulti j h`, where it follows from `leibDefect_pdExactWedge`.

(The sign `(-1)^{|ω|}` in the statement is the standard DGA one; the
`FVProComplex.d_mul` axiom carries the same sign, so no convention fix is
needed.) -/
theorem pdDeRhamDifferential_mul
    {A : Type _} {B : Type _} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I)
    (i j : ℕ) (ω : PDOmega A B γ i) (η : PDOmega A B γ j) :
    pdDeRhamDifferential A B γ (j + i) (pdOmegaMul A B γ ω η) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ i ω) η +
      Eq.mp (congrArg (PDOmega A B γ) (by omega : (j + 1) + i = (j + i) + 1))
        ((-1 : ℤ) ^ i • pdOmegaMul A B γ ω (pdDeRhamDifferential A B γ j η)) := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      -- Case (0, 0): ω, η : B
      simp only [pdDeRhamDifferential, pdOmegaMul, smul_eq_mul]
      rw [universalPDDerivation_leibniz]
      change exteriorPower.ιMulti B 1
          ((fun _ : Fin 1 => ω • universalPDDerivation A γ η) +
           (fun _ : Fin 1 => η • universalPDDerivation A γ ω)) = _
      rw [ιMulti_one_add]
      show _ = _
      rw [show (fun _ : Fin 1 => ω • universalPDDerivation A γ η) = ω • (fun _ => universalPDDerivation A γ η) from by
          funext; rfl,
        show (fun _ : Fin 1 => η • universalPDDerivation A γ ω) = η • (fun _ => universalPDDerivation A γ ω) from by
          funext; rfl]
      rw [ιMulti_one_smul, ιMulti_one_smul]
      simp only [pdOmegaCast, eq_mp_self, zpow_zero, neg_one_smul]
      abel_nf
    | succ j =>
      -- Case (0, j+1): ω : B, η : PDOmega (j+1)
      rw [show pdOmegaMul A B γ ω η = ω • η by rfl]
      rw [pdDeRhamDifferential_leibniz_succ (A := A) (B := B) (γ := γ) j ω η]
      rw [pdDSWedge_eq_pdOmegaMul (γ := γ) (n := j) (s := ω) (ω := η)]
      simp [pow_zero, one_smul, Nat.add_zero, eq_mp_self]
      rfl
  | succ i =>
    cases j with
    | zero =>
      -- Case (i+1, 0): ω : PDOmega (i+1), η : B
      unfold pdOmegaMul
      rw [← pdDeRhamDifferential_pdOmegaCast (h := by omega) (ω := η • ω)]
      rw [pdDeRhamDifferential_leibniz_succ (A := A) (B := B) (γ := γ) (q := i) (b := η) (ω := ω)]
      rw [pdDSWedge_eq_pdOmegaMul (γ := γ) (n := i) (s := η) (ω := ω)]
      apply Subtype.ext
      simp only [pdOmegaCast_coe_transport, eq_mp_eq_pdOmegaCast,
        Submodule.coe_add, Submodule.coe_smul]
      rw [pdOmegaMul_coe]
      rw [eq_mp_eq_pdOmegaCast]
      rw [pdOmegaCast_coe_transport]
      rw [d0_form_mul_comm]
      rw [add_comm]
      rw [← Int.cast_smul_eq_zsmul (R := B)]
      rw [Submodule.coe_smul]
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      omega
    | succ j =>
      -- Case (i+1, j+1): ω : PDOmega (i+1), η : PDOmega (j+1)
      -- The jet-module exterior derivative is a derivation of the graded
      -- algebra: prove the Leibniz defect vanishes by double span induction
      -- over the exact-wedge spanning sets, using its B-bilinearity.
      have hspan_i : Submodule.span B
          (Set.range fun g : Fin (i + 1) → B =>
            (exteriorPower.ιMulti B (i + 1) fun k => universalPDDerivation A γ (g k) :
              PDOmega A B γ (i + 1))) = ⊤ :=
        span_pdOmega_exact_eq_top A B γ i
      have hspan_j : Submodule.span B
          (Set.range fun h : Fin (j + 1) → B =>
            (exteriorPower.ιMulti B (j + 1) fun k => universalPDDerivation A γ (h k) :
              PDOmega A B γ (j + 1))) = ⊤ :=
        span_pdOmega_exact_eq_top A B γ j
      -- Fix an exact wedge in the second slot: the defect vanishes for all
      -- first-slot elements by span induction on the first slot.
      have hsecond : ∀ (h : Fin (j + 1) → B) (u : PDOmega A B γ (i + 1)),
          leibDefect γ i j u (pdExactWedge A B γ (j + 1) h) := by
        intro h u
        refine Submodule.span_induction (R := B)
          (s := Set.range fun g : Fin (i + 1) → B =>
            (exteriorPower.ιMulti B (i + 1) fun k => universalPDDerivation A γ (g k) :
              PDOmega A B γ (i + 1)))
          (p := fun u _ => leibDefect γ i j u (pdExactWedge A B γ (j + 1) h)) ?_ ?_ ?_ ?_ ?_
        · rintro _ ⟨g, rfl⟩
          simpa [pdExactWedge] using leibDefect_pdExactWedge γ i j g h
        · exact leibDefect_zero_left γ i j (pdExactWedge A B γ (j + 1) h)
        · intro u v _ _ hu hv
          exact leibDefect_add_left γ i j u v (pdExactWedge A B γ (j + 1) h) hu hv
        · intro c u _ hu
          exact leibDefect_smul_left γ i j c u (pdExactWedge A B γ (j + 1) h) hu
        · rw [hspan_i]
          trivial
      -- Now span-induct on the second slot.
      have hmain : ∀ (u : PDOmega A B γ (i + 1)) (v : PDOmega A B γ (j + 1)),
          leibDefect γ i j u v := by
        intro u v
        refine Submodule.span_induction (R := B)
          (s := Set.range fun h : Fin (j + 1) → B =>
            (exteriorPower.ιMulti B (j + 1) fun k => universalPDDerivation A γ (h k) :
              PDOmega A B γ (j + 1)))
          (p := fun v _ => leibDefect γ i j u v) ?_ ?_ ?_ ?_ ?_
        · rintro _ ⟨h, rfl⟩
          simpa [pdExactWedge] using hsecond h u
        · exact leibDefect_zero_right γ i j u
        · intro v w _ _ hv hw
          exact leibDefect_add_right γ i j u v w hv hw
        · intro c v _ hv
          exact leibDefect_smul_right γ i j c u v hv
        · rw [hspan_j]
          trivial
      exact hmain ω η

/-! A wedge of closed one-forms is closed. -/
universe u
theorem pdDeRhamDifferential_ιMulti_closed
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I) :
    ∀ n (v : Fin (n + 1) → PDDifferential A γ),
      (∀ i, pdDeRhamDifferential A B γ 1
        (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => v i)) = 0) →
      pdDeRhamDifferential A B γ (n + 1)
        (exteriorPower.ιMulti B (n + 1) v) = 0 := by
  intro n
  induction n with
  | zero =>
      intro v hv
      exact hv 0
  | succ n ih =>
      intro v hv
      let tail : Fin (n + 1) → PDDifferential A γ := fun i => v i.succ
      have htail :
          pdDeRhamDifferential A B γ (n + 1)
            (exteriorPower.ιMulti B (n + 1) tail) = 0 := by
        apply ih tail
        intro i
        exact hv i.succ
      have hcons : Fin.cons (v 0) tail = v := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · rfl
      have hsplit :
          pdOmegaMul A B γ (i := 1) (j := n + 1)
              (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => v 0))
              (exteriorPower.ιMulti B (n + 1) tail) =
            exteriorPower.ιMulti B (n + 2) v := by
        rw [← hcons]
        exact pdOmegaMul_ιMulti_one_left (A := A) (B := B) (γ := γ) n
          (v 0) tail
      rw [← hsplit]
      rw [pdDeRhamDifferential_mul (A := A) (B := B) γ 1 (n + 1)]
      rw [hv 0, htail]
      simp

/-- The Frobenius map on the PD de Rham complex: at degree 0 this is
`truncFrobenius n : W_{n+1}(S) → W_n(S)`, and at positive degrees the map is zero
since `PDOmega W_{n+1}(S) W_{n+1}(S) γ_{n+1} (q+1) = 0` when `A = B`. -/

@[reducible] noncomputable def pdOmegaFrobenius
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) :
    @PDOmega (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p (n + 1) S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) i →
    @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i :=
  match i with
  | 0 => TruncatedWittVector.truncFrobenius n
  | q + 1 => fun _ => (0 : @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1))

/-- At degree 0, `pdOmegaFrobenius` is the truncated Witt Frobenius. -/
theorem pdOmegaFrobenius_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    @pdOmegaFrobenius p _ S _ hZ n 0 =
      TruncatedWittVector.truncFrobenius n := by
  rfl

/-- At positive degree, `pdOmegaFrobenius` maps everything to 0. -/
theorem pdOmegaFrobenius_succ
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) :
    @pdOmegaFrobenius p _ S _ hZ n (q + 1) =
      (fun _ => (0 : @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
        _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1))) := by
  rfl

/-- The Verschiebung map on the PD de Rham complex: at degree 0 this is
`truncVerschiebung n : W_n(S) → W_{n+1}(S)`, and at positive degrees the map is zero. -/

@[reducible] noncomputable def pdOmegaVerschiebung
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) :
    @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i →
    @PDOmega (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p (n + 1) S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) i :=
  match i with
  | 0 => TruncatedWittVector.truncVerschiebung n
  | q + 1 => fun _ => (0 : @PDOmega (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p (n + 1) S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) (q + 1))

/-- At degree 0, `pdOmegaVerschiebung` is the truncated Witt Verschiebung. -/
theorem pdOmegaVerschiebung_zero
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    @pdOmegaVerschiebung p _ S _ hZ n 0 =
      TruncatedWittVector.truncVerschiebung n := by
  rfl

/-- At positive degree, `pdOmegaVerschiebung` maps everything to 0. -/
theorem pdOmegaVerschiebung_succ
    {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) :
    @pdOmegaVerschiebung p _ S _ hZ n (q + 1) =
      (fun _ => (0 : @PDOmega (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p (n + 1) S)
        _ _ (Algebra.id _) (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) (q + 1))) := by
  rfl



/-- The PD de Rham complex on TruncatedWittVector carries an FV-Pro-Complex structure. -/
noncomputable def pdOmegaFVProComplex {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S]
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    FVProComplex p S S where
  P := fun n i => @PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
      _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i
  addCommGroup := fun n i => @pdOmegaAddCommGroup (TruncatedWittVector p n S)
      (TruncatedWittVector p n S) _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) i
  module := fun n i => @pdOmegaModuleB (TruncatedWittVector p n S)
      (TruncatedWittVector p n S) _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) i
  mul := fun {n} => @pdOmegaMul (TruncatedWittVector p n S)
      (TruncatedWittVector p n S) _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ)
  one := fun n => @pdOmegaOne (TruncatedWittVector p n S)
      (TruncatedWittVector p n S) _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ)
  d := fun {n i} => @pdDeRhamDifferential (TruncatedWittVector p n S)
      (TruncatedWittVector p n S) _ _ (Algebra.id _) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) i
  R := fun {n i} => pdOmegaRestriction hZ n i
  R_zero := by
    intro n i
    dsimp only [pdOmegaRestriction]
    cases i with
    | zero => exact (TruncatedWittVector.truncate (Nat.le_succ n)).map_zero
    | succ i => rfl
  R_neg := by
    intro n i x
    dsimp only [pdOmegaRestriction]
    cases i with
    | zero => exact (TruncatedWittVector.truncate (Nat.le_succ n)).map_neg x
    | succ i => exact neg_zero.symm
  R_add := by
    intro n i x y
    dsimp only [pdOmegaRestriction]
    cases i with
    | zero => exact (TruncatedWittVector.truncate (Nat.le_succ n)).map_add x y
    | succ i => exact (add_zero _).symm
  R_mul := by
    intro n i j x y
    simp only [pdOmegaRestriction]
    split
    · split
      · exact (TruncatedWittVector.truncate (Nat.le_succ n)).map_mul x y
      · rw [pdOmegaMul_zero_right]
    · rw [pdOmegaMul_zero_left]
  R_one := by
    intro n
    simp only [pdOmegaRestriction]
    exact (TruncatedWittVector.truncate (Nat.le_succ n)).map_one
  R_d := by
    intro n i x
    cases i with
    | zero =>
      dsimp only [pdOmegaRestriction]
      simp only [pdDeRhamDifferential_zero]
      rw [← ιMulti_one_zero]
      congr 1
      funext i
      exact (universalPDDerivation_id_eq_zero hZ n (TruncatedWittVector.truncate (Nat.le_succ n) x)).symm
    | succ i =>
      dsimp only [pdOmegaRestriction]
      symm
      simp [pdDeRhamDifferential, map_zero]
  F := fun {n i} => pdOmegaFrobenius hZ n i
  V := fun {n i} => pdOmegaVerschiebung hZ n i
  R_F := by
    intro n i x
    cases i with
    | zero =>
      change TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)
          (TruncatedWittVector.truncFrobenius (n + 1) x) =
        TruncatedWittVector.truncFrobenius n
          (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2) (Nat.le_succ (n + 1)) x)
      unfold TruncatedWittVector.truncFrobenius
      rw [TruncatedWittVector.truncate_wittVector_truncate]
      have hout : (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
          (Nat.le_succ (n + 1)) x).out = WittVector.init (n + 1) x.out := by
        rw [truncate_out]
        change (WittVector.truncateFun (n + 1) x.out).out = WittVector.init (n + 1) x.out
        exact WittVector.out_truncateFun (n := n + 1) x.out
      rw [hout]
      exact (DRWWittVector.frobenius_init_truncate (p := p) (R := S) n x.out).symm
    | succ i =>
      simp only [pdOmegaFrobenius_succ, pdOmegaRestriction_succ, add_zero]
  R_V := by
    intro n i x
    cases i with
    | zero => exact TruncatedWittVector.truncate_truncVerschiebung (n + 1) x
    | succ i => rfl
  scalar := fun n x => x
  R_scalar := by
    intro n x
    rfl
  scalar_mul := by intro n x y; rfl
  scalar_one := by intro n; rfl
  d_sq := by
    intro n i ω
    exact @pdDeRhamDifferential_sq (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i ω
  d_add := by
    intro n i ω η
    exact @pdDeRhamDifferential_add (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i ω η
  mul_add := by
    intro n i j ω η ζ
    exact @pdOmegaMul_add (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i j ω η ζ
  add_mul := by
    intro n i j ω η ζ
    exact @pdOmegaMul_add_left (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i j ω η ζ
  one_mul := by
    intro n i ω
    exact @pdOmegaMul_one (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i ω
  mul_one := by
    intro n i ω
    exact @pdOmegaMul_one_right (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i ω (by omega)
  mul_assoc := by
    intro n i j k ω η ζ
    exact @pdOmegaMul_assoc (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ) i j k ω η ζ (by omega : k + (j + i) = (k + j) + i)
  d_mul := by
    intro n i j ω η
    haveI : Subsingleton (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
      pdDiff_self_subsingleton _
    exact @Subsingleton.elim _ (pdOmega_succ_subsingleton (j + i)) _ _
  F_add := by
    intro n i ω η
    cases i with
    | zero =>
      change TruncatedWittVector.truncFrobenius n (ω + η) =
        TruncatedWittVector.truncFrobenius n ω + TruncatedWittVector.truncFrobenius n η
      exact truncFrobenius_add p S n ω η
    | succ i => simp only [pdOmegaFrobenius, add_zero]
  V_add := by
    intro n i ω η
    cases i with
    | zero =>
      change TruncatedWittVector.truncVerschiebung n (ω + η) =
        TruncatedWittVector.truncVerschiebung n ω + TruncatedWittVector.truncVerschiebung n η
      exact truncVerschiebung_add p S n ω η
    | succ i => simp only [pdOmegaVerschiebung, add_zero]
  F_mul := by
    intro n i j ω η
    cases i with
    | zero =>
      cases j with
      | zero =>
        change TruncatedWittVector.truncFrobenius n (ω * η) =
          TruncatedWittVector.truncFrobenius n ω * TruncatedWittVector.truncFrobenius n η
        exact truncFrobenius_mul p S n ω η
      | succ j => simp only [pdOmegaFrobenius, pdOmegaMul_zero_right]
    | succ i => simp only [pdOmegaFrobenius, pdOmegaMul_zero_left]
  FV := by
    intro n i ω
    cases i with
    | zero =>
      change TruncatedWittVector.truncFrobenius n
          (TruncatedWittVector.truncVerschiebung n ω) =
        (p : TruncatedWittVector p n S) • ω
      have hsmul : ∀ k : ℕ, (k : TruncatedWittVector p n S) • ω = k • ω := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
      rw [hsmul p]
      exact DRWWittVector.truncFV (p := p) (R := S) n ω
    | succ i =>
      simp only [pdOmegaFrobenius, pdOmegaVerschiebung, smul_zero]
      exact @Subsingleton.elim _ (@pdOmega_succ_subsingleton (TruncatedWittVector p n S) _ _ (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (pdDiff_self_subsingleton (truncVerschiebungIdealPD n hZ)) i) _ _
  FdV := by
    intro n i ω
    cases i with
    | zero =>
      symm
      exact ιMulti_one_universalPD_eq_zero hZ n ω
    | succ i =>
      show (0 : PDOmega (TruncatedWittVector p n S) (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ) (i + 2)) =
        @pdDeRhamDifferential (TruncatedWittVector p n S) (TruncatedWittVector p n S)
          _ _ _ _ (truncVerschiebungIdealPD n hZ) (i + 1) ω
      exact @Subsingleton.elim _ (@pdOmega_succ_subsingleton (TruncatedWittVector p n S) _ _ (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (pdDiff_self_subsingleton (truncVerschiebungIdealPD n hZ)) (i+1)) _ _
  proj := by
    intro n i j ω η
    cases i with
    | zero =>
      cases j with
      | zero =>
        change TruncatedWittVector.truncVerschiebung n
            (ω * TruncatedWittVector.truncFrobenius n η) =
          TruncatedWittVector.truncVerschiebung n ω * η
        exact DRWWittVector.truncVerschiebung_mul_truncFrobenius (p := p) (R := S) n ω η
      | succ j =>
        exact @Subsingleton.elim _ (@pdOmega_succ_subsingleton (TruncatedWittVector p (n+1) S) _ _ (truncVerschiebungIdeal (n+1) hZ) (truncVerschiebungIdealPD (n+1) hZ) (pdDiff_self_subsingleton (truncVerschiebungIdealPD (n+1) hZ)) j) _ _
    | succ i =>
      cases j with
      | zero =>
        simp only [pdOmegaVerschiebung_succ, pdOmegaFrobenius_succ, pdOmegaMul_zero_left, pdOmegaMul_zero_right, zero_smul, smul_zero]
      | succ j =>
        simp only [pdOmegaVerschiebung_succ, pdOmegaFrobenius_succ, pdOmegaMul_zero_left, pdOmegaMul_zero_right, zero_smul, smul_zero]
  FdTeich := by
    intro n a
    symm
    show (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a)) ^ (p - 1) •
      pdDeRhamDifferential (TruncatedWittVector p n S) (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ) 0
        (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a)) = 0
    show (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a)) ^ (p - 1) •
      exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ => universalPDDerivation (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ)
          (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a))) = 0
    rw [show exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ => universalPDDerivation (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ)
          (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a))) = 0 from
      ιMulti_one_universalPD_eq_zero hZ n
        (WittVector.truncate (p := p) (n := n) (WittVector.teichmuller p a))]
    exact smul_zero _
  scalar_mul' := by
    intro n i a ω
    rfl
  d_scalar_p := by
    intro n
    show pdDeRhamDifferential _ _ _ 0 (p : TruncatedWittVector p n S) = 0
    show exteriorPower.ιMulti _ _ (fun _ => universalPDDerivation _ _ (p : TruncatedWittVector p n S)) = 0
    simp only [universalPDDerivation_id_eq_zero hZ n]
    show exteriorPower.ιMulti _ 1 (0 : Fin 1 → _) = 0
    exact @ιMulti_one_zero (TruncatedWittVector p n S) (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ)
  dV_one_zero := by
    intro n
    show exteriorPower.ιMulti _ _ (fun _ => universalPDDerivation _ _ _) = 0
    exact ιMulti_one_universalPD_eq_zero hZ (n + 1)
      (TruncatedWittVector.truncVerschiebung n
        (pdOmegaOne (TruncatedWittVector p n S) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ)))
  F_scalar := by
    intro n x
    show pdOmegaFrobenius hZ n 0 x = TruncatedWittVector.truncFrobenius n x
    rfl
  V_scalar := by
    intro n x
    show pdOmegaVerschiebung hZ n 0 x = TruncatedWittVector.truncVerschiebung n x
    rfl
