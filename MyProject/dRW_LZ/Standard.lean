import MyProject.dRW_LZ.FVProComplex
import MyProject.dRW_LZ.LevelDGA
import Mathlib.RingTheory.Etale.Basic

/-!
# The standard construction (Section 5.4 of `Short.tex`)

Theorem 5.6 of `Short.tex` (LZ Proposition 1.6) constructs the initial
`F`-`V`-pro-complex by induction on the Witt level.  At level `n + 1` the
paper first quotients the universal PD de Rham algebra by the relations
transported by Verschiebung, and then quotients by the projection-formula
relations.

This file exposes the **abstract** quotient-stage interface
(`GradedDGAIdeal`, `QuotientPresentation`, `StandardConstructionStep`,
`LevelStandardConstructionStep`) and a legacy packaging of initiality.

## Public Theorem 5.6 (R9)

The paper-correct public statement is **`DRW.relativeDRW_isInitial`** returning
`RelativeDRWConclusion`, defined in `RelativeDRWInitialGlobal.lean`.  That conclusion
uses:

* genuine levelwise `LevelStandardConstructionStep` (I/J quotients);
* `FVProComplex.IsInitialAmong` over `RelativeDRWTarget` admissibility
  (relative / central / PD / alternating object laws).

Bare `FVProComplex.IsInitial` (no admissibility predicate) is overbroad
relative to the paper.  The legacy `StandardConstructionConclusion` below
therefore carries an explicit `Admissible` field and states initiality via
`IsInitialAmong`.  Taking `Admissible := fun _ => True` recovers the old
overbroad claim; that trivial-admissibility packaging is **not** Theorem 5.6
(use `DRW.relativeDRW_isInitial` / `RelativeDRWConclusion`).  It remains only as an abstract
helper for non-public consumers.
-/

noncomputable section

namespace DRW

universe u v

variable (p : ℕ) [Fact p.Prime]

/-- A graded differential ideal in an `F`-`V`-pro-complex, additionally closed
under the restriction, Frobenius and Verschiebung maps so that the quotient
inherits the full `F`-`V`-pro-complex structure. -/
structure GradedDGAIdeal {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (C : FVProComplex.{u, v, v} p R S) where
  carrier : ∀ n i, Submodule (TruncatedWittVector p n S) (C.P n i)
  mul_left_mem : ∀ {n i j} {x : C.P n i} {y : C.P n j},
    y ∈ carrier n j → C.mul x y ∈ carrier n (j + i)
  mul_right_mem : ∀ {n i j} {x : C.P n i} {y : C.P n j},
    x ∈ carrier n i → C.mul x y ∈ carrier n (j + i)
  d_mem : ∀ {n i} {x : C.P n i},
    x ∈ carrier n i → C.d x ∈ carrier n (i + 1)
  R_mem : ∀ {n i} {x : C.P (n + 1) i},
    x ∈ carrier (n + 1) i → C.R x ∈ carrier n i
  F_mem : ∀ {n i} {x : C.P (n + 1) i},
    x ∈ carrier (n + 1) i → C.F x ∈ carrier n i
  V_mem : ∀ {n i} {x : C.P n i},
    x ∈ carrier n i → C.V x ∈ carrier (n + 1) i

/-- A quotient presentation by a graded differential ideal.  The quotient
map preserves the full `F`-`V`-pro-complex structure; `factor` and
`factor_unique` express the quotient's universal property. -/
structure QuotientPresentation {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (C D : FVProComplex.{u, v, v} p R S)
    (I : GradedDGAIdeal p C) where
  quotient : FVProComplex.Hom p C D
  kills : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i →
    quotient.toFun n i x = 0
  /-- The factorization equation is part of the quotient universal property. -/
  factor_comp : ∀ (E : FVProComplex.{u, v, v} p R S)
    (f : FVProComplex.Hom p C E)
    (_hf : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i → f.toFun n i x = 0),
    ∃ g : FVProComplex.Hom p D E, FVProComplex.Hom.comp p g quotient = f
  factor_unique : ∀ (E : FVProComplex.{u, v, v} p R S)
    (f : FVProComplex.Hom p C E)
    (_hf : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i → f.toFun n i x = 0)
    (g h : FVProComplex.Hom p D E),
    (∀ {n i} (x : C.P n i),
      g.toFun n i (quotient.toFun n i x) = f.toFun n i x) →
    (∀ {n i} (x : C.P n i),
      h.toFun n i (quotient.toFun n i x) = f.toFun n i x) → g = h
  /-- Any two bundled factorizations through the quotient are equal. -/
  factor_unique_comp : ∀ (E : FVProComplex.{u, v, v} p R S)
    (f : FVProComplex.Hom p C E)
    (g h : FVProComplex.Hom p D E),
    FVProComplex.Hom.comp p g quotient = f →
    FVProComplex.Hom.comp p h quotient = f → g = h

/-- One inductive level of the Langer--Zink construction.  `raw` is the
universal PD de Rham object, `overline` is the first quotient by the
Verschiebung relations, and `final` is the second quotient by the projection
formula relations. -/
structure StandardConstructionStep (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] where
  previous : FVProComplex.{u, v, v} p R S
  raw : FVProComplex.{u, v, v} p R S
  overline : FVProComplex.{u, v, v} p R S
  final : FVProComplex.{u, v, v} p R S
  I : GradedDGAIdeal p raw
  J : GradedDGAIdeal p overline
  quotient_I : QuotientPresentation p raw overline I
  quotient_J : QuotientPresentation p overline final J
  /-- The recursive level is connected to the preceding level by a morphism. -/
  previous_to_raw : FVProComplex.Hom p previous raw
  /-- The two quotient maps are the actual maps used in the recursive step. -/
  raw_to_overline : FVProComplex.Hom p raw overline
  overline_to_final : FVProComplex.Hom p overline final
  quotient_I_is_raw_to_overline : raw_to_overline = quotient_I.quotient
  quotient_J_is_overline_to_final : overline_to_final = quotient_J.quotient
  degree_zero : ∀ n, final.P n 0 ≃ TruncatedWittVector p n S

/-- The actual finite-level induction witness used by the quotient construction
(and by public `RelativeDRWConclusion.step`).
Unlike the legacy whole-pro-complex `StandardConstructionStep`, its four
objects live at the single adjacent Witt levels involved in one `I`/`J`
quotient step. -/
structure LevelStandardConstructionStep {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) where
  previous : LevelDGA.{v, v} p S n
  raw : LevelDGA.{v, v} p S (n + 1)
  overline : LevelDGA.{v, v} p S (n + 1)
  final : LevelDGA.{v, v} p S (n + 1)
  raw_to_overline : LevelDGA.Hom raw overline
  overline_to_final : LevelDGA.Hom overline final
  /-- The first map is the quotient map by the canonical Verschiebung ideal. -/
  raw_to_overline_surjective : ∀ i, Function.Surjective (raw_to_overline.toFun i)
  /-- The second map is the quotient map by the canonical projection ideal. -/
  overline_to_final_surjective : ∀ i, Function.Surjective (overline_to_final.toFun i)

/-- All levelwise quotient and compatibility data needed to assemble the
initial pro-complex. -/
structure StandardConstructionData (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] where
  complex : FVProComplex.{u, v, v} p R S
  degree_zero : ∀ n, complex.P n 0 ≃ TruncatedWittVector p n S
  step : ∀ n, StandardConstructionStep p R S
  step_final : ∀ (n : ℕ), (step n).final = complex
  /-- Consecutive recursive stages use the preceding final object. -/
  step_previous : ∀ n, (step (n + 1)).previous = (step n).final
  /-- The actual universal arrow into every target complex. -/
  factor : ∀ E : FVProComplex.{u, v, v} p R S,
    FVProComplex.Hom p complex E
  /-- The global universal arrow is unique. -/
  factor_unique : ∀ (E : FVProComplex.{u, v, v} p R S)
    (f g : FVProComplex.Hom p complex E), f = g

/-- Legacy abstract packaging of a Theorem 5.6-style conclusion.

Prefer the public `DRW.relativeDRW_isInitial` / `RelativeDRWConclusion` in
`RelativeDRWInitialGlobal.lean` (honest `LevelStandardConstructionStep` +
`IsInitialAmong` over `RelativeDRWTarget`).

This structure keeps the older whole-pro-complex `StandardConstructionStep`
shape (`step_final : final = complex`).  The field `Admissible` names the
full subcategory in which `initial` is claimed; `Admissible := fun _ => True`
recovers bare `IsInitial` and is **overbroad** vs the paper. -/
structure StandardConstructionConclusion (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] where
  complex : FVProComplex.{u, v, v} p R S
  degree_zero : ∀ n, complex.P n 0 ≃ TruncatedWittVector p n S
  /-- The quotient stages used to construct the standard object. -/
  step : ∀ n, StandardConstructionStep p R S
  /-- Each recursive stage ends in the assembled complex. -/
  step_final : ∀ n, (step n).final = complex
  /-- Consecutive stages are linked through the preceding final object. -/
  step_previous : ∀ n, (step (n + 1)).previous = (step n).final
  /-- Object laws of the intended target category (paper: `RelativeDRWTarget`). -/
  Admissible : FVProComplex.{u, v, v} p R S → Prop
  /-- Initiality among `Admissible` targets (`IsInitialAmong`, not bare
  `IsInitial`). -/
  initial : FVProComplex.IsInitialAmong p Admissible complex

/-- Assembly of legacy `StandardConstructionData` into a conclusion whose
admissibility predicate is trivial (`fun _ => True`).  This recovers the
historical overbroad `IsInitial` claim and is **not** the public Theorem 5.6
result — use `DRW.relativeDRW_isInitial` instead. -/
def standardConstruction_of_data {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionData p R S) :
    StandardConstructionConclusion p R S :=
  { complex := D.complex
    degree_zero := D.degree_zero
    step := D.step
    step_final := D.step_final
    step_previous := D.step_previous
    Admissible := fun _ => True
    initial := by
      intro E _
      exact ⟨⟨D.factor E⟩, D.factor_unique E⟩ }

/-- The unique morphism into an admissible target. -/
noncomputable def StandardConstructionConclusion.to {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    (E : FVProComplex.{u, v, v} p R S)
    (hE : D.Admissible E) : FVProComplex.Hom p D.complex E :=
  Classical.choice (D.initial E hE).1

/-- Every morphism out of the standard construction into an admissible target
is the canonical one. -/
theorem StandardConstructionConclusion.to_eq {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    (E : FVProComplex.{u, v, v} p R S)
    (hE : D.Admissible E)
    (f : FVProComplex.Hom p D.complex E) :
    f = StandardConstructionConclusion.to p D E hE :=
  (D.initial E hE).2 f (StandardConstructionConclusion.to p D E hE)

/-- Legacy assembly with trivial admissibility.  Not the public Theorem 5.6;
see `DRW.relativeDRW_isInitial` / `RelativeDRWConclusion`. -/
def standardConstruction {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionData p R S) :
    StandardConstructionConclusion p R S :=
  standardConstruction_of_data p D

/-- Level objects attached to a genuine Theorem 5.6 conclusion.
(An `abbrev`, so that `WnOmegaOf p D n i` is definitionally equal to
`D.complex.P n i` and `rw`/`simp` can see through it.) -/
abbrev WnOmegaOf {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (n i : ℕ) : Type v :=
  D.complex.P n i

/-- Projective-limit object of Definition 5.7. -/
def WOmegaOf {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : Type v :=
  { ω : (n : ℕ) → WnOmegaOf p D n i //
    ∀ n, D.complex.R (ω (n + 1)) = ω n }

/-- The projective-limit compatibility predicate. -/
def WOmegaOf.Compatible {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : (n : ℕ) → WnOmegaOf p D n i) : Prop :=
  ∀ n, D.complex.R (ω (n + 1)) = ω n

/-- The canonical inclusion of compatible level families into the limit. -/
def WOmegaOf.mk {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : (n : ℕ) → WnOmegaOf p D n i)
    (hω : WOmegaOf.Compatible p D i ω) : WOmegaOf p D i :=
  ⟨ω, hω⟩

noncomputable def WOmegaOf.π {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    (i n : ℕ) : WOmegaOf p D i → WnOmegaOf p D n i :=
  fun ω => ω.val n

/-- The defining compatibility equation for a projective-limit projection. -/
theorem WOmegaOf.π_compatible {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    (i n : ℕ) (ω : WOmegaOf p D i) :
    D.complex.R (WOmegaOf.π p D i (n + 1) ω) = WOmegaOf.π p D i n ω :=
  ω.property n

/-- Projections recover the compatible family used to construct the limit. -/
theorem WOmegaOf.π_mk {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    (i n : ℕ) (ω : (n : ℕ) → WnOmegaOf p D n i)
    (hω : WOmegaOf.Compatible p D i ω) :
    WOmegaOf.π p D i n (WOmegaOf.mk p D i ω hω) = ω n :=
  rfl

/-- Every compatible family determines a unique projective-limit element. -/
theorem WOmegaOf.exists_unique {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : (n : ℕ) → WnOmegaOf p D n i)
    (hω : WOmegaOf.Compatible p D i ω) :
    ∃! ξ : WOmegaOf p D i, ∀ n, WOmegaOf.π p D i n ξ = ω n := by
  refine ⟨WOmegaOf.mk p D i ω hω, ?_, ?_⟩
  · intro n
    exact WOmegaOf.π_mk p D i n ω hω
  · intro ξ hξ
    apply Subtype.ext
    funext n
    change WOmegaOf.π p D i n ξ =
      WOmegaOf.π p D i n (WOmegaOf.mk p D i ω hω)
    exact (hξ n).trans (WOmegaOf.π_mk p D i n ω hω).symm

/-- Extensionality for the inverse-limit object. -/
theorem WOmegaOf.ext {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    {ω η : WOmegaOf p D i}
    (h : ∀ n, WOmegaOf.π p D i n ω = WOmegaOf.π p D i n η) :
    ω = η := by
  cases ω with
  | mk ω hω =>
    cases η with
    | mk η hη =>
      simp only [WOmegaOf.π] at h
      congr
      funext n
      exact h n

/-- Transport a projective-limit object along an equality of degrees. -/
noncomputable def WOmegaOf.cast {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    {i j : ℕ} (h : i = j) : WOmegaOf p D i → WOmegaOf p D j :=
  fun ω => Eq.mp (congrArg (WOmegaOf p D) h) ω

/-- Degree transport does not change any level projection. -/
theorem WOmegaOf.cast_val {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    {i j : ℕ} (h : i = j) (ω : WOmegaOf p D i) (n : ℕ) :
    (WOmegaOf.cast p D h ω).val n =
      Eq.mp (congrArg (fun q => WnOmegaOf p D n q) h) (ω.val n) := by
  cases h
  rfl

/-- The zero element in the projective limit. -/
noncomputable def WOmegaOf.zero {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : WOmegaOf p D i := by
  letI : ∀ n i, AddCommGroup (D.complex.P n i) := D.complex.addCommGroup
  exact WOmegaOf.mk (p := p) (D := D) (i := i)
    (fun n => (0 : D.complex.P n i)) (by
      intro n
      exact D.complex.R_zero)

instance {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : Zero (WOmegaOf p D i) :=
  ⟨WOmegaOf.zero p D i⟩

/-- Addition in the projective limit is defined levelwise. -/
noncomputable def WOmegaOf.add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω η : WOmegaOf p D i) : WOmegaOf p D i := by
  letI : ∀ n i, AddCommGroup (D.complex.P n i) := D.complex.addCommGroup
  exact WOmegaOf.mk (p := p) (D := D) (i := i)
    (fun n =>
      (D.complex.addCommGroup n i).add (ω.val n) (η.val n)) (by
      intro n
      change D.complex.R
          ((D.complex.addCommGroup (n + 1) i).add (ω.val (n + 1)) (η.val (n + 1))) =
        (D.complex.addCommGroup n i).add (ω.val n) (η.val n)
      calc
        D.complex.R
            ((D.complex.addCommGroup (n + 1) i).add (ω.val (n + 1)) (η.val (n + 1))) =
            D.complex.R (ω.val (n + 1)) + D.complex.R (η.val (n + 1)) := by
              exact D.complex.R_add (ω.val (n + 1)) (η.val (n + 1))
        _ = (D.complex.addCommGroup n i).add (ω.val n) (η.val n) := by
              rw [ω.property n, η.property n]
              rfl)

instance {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : Add (WOmegaOf p D i) :=
  ⟨WOmegaOf.add p D i⟩

/-- Negation in the projective limit is defined levelwise. -/
noncomputable def WOmegaOf.neg {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) : WOmegaOf p D i := by
  letI : ∀ n i, AddCommGroup (D.complex.P n i) := D.complex.addCommGroup
  exact WOmegaOf.mk (p := p) (D := D) (i := i)
    (fun n => (D.complex.addCommGroup n i).neg (ω.val n)) (by
      intro n
      change D.complex.R ((D.complex.addCommGroup (n + 1) i).neg (ω.val (n + 1))) =
        (D.complex.addCommGroup n i).neg (ω.val n)
      calc
        D.complex.R ((D.complex.addCommGroup (n + 1) i).neg (ω.val (n + 1))) =
            (D.complex.addCommGroup n i).neg (D.complex.R (ω.val (n + 1))) := by
              exact D.complex.R_neg (ω.val (n + 1))
        _ = (D.complex.addCommGroup n i).neg (ω.val n) := by rw [ω.property n])

instance {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : Neg (WOmegaOf p D i) :=
  ⟨WOmegaOf.neg p D i⟩

/-- Scalar multiplication by integers on the projective limit, defined levelwise. -/
noncomputable def WOmegaOf.zsmul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (c : ℤ) (ω : WOmegaOf p D i) : WOmegaOf p D i := by
  letI : ∀ n i, AddCommGroup (D.complex.P n i) := D.complex.addCommGroup
  exact WOmegaOf.mk (p := p) (D := D) (i := i)
    (fun n => (D.complex.addCommGroup n i).zsmul c (ω.val n)) (by
      intro n
      show D.complex.R (c • ω.val (n + 1)) = c • ω.val n
      rw [FVProComplex.R_zsmul p D.complex c (ω.val (n + 1)), ω.property n])

instance {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ) : SMul ℤ (WOmegaOf p D i) :=
  ⟨WOmegaOf.zsmul p D i⟩

/-- Projection of the explicit levelwise addition. -/
theorem WOmegaOf.π_add_def {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ)
    (ω η : WOmegaOf p D i) :
    WOmegaOf.π p D i n (WOmegaOf.add p D i ω η) =
      (D.complex.addCommGroup n i).add (ω.val n) (η.val n) := by
  rfl

/-- Projection of the explicit levelwise negation. -/
theorem WOmegaOf.π_neg {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.π p D i n (WOmegaOf.neg p D i ω) =
      (D.complex.addCommGroup n i).neg (ω.val n) := by
  rfl

/-- Associativity of addition in the projective limit. -/
theorem WOmegaOf.add_assoc {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω η ζ : WOmegaOf p D i) :
    WOmegaOf.add p D i (WOmegaOf.add p D i ω η) ζ =
      WOmegaOf.add p D i ω (WOmegaOf.add p D i η ζ) := by
  apply Subtype.ext
  funext n
  change
    (D.complex.addCommGroup n i).add
      ((D.complex.addCommGroup n i).add (ω.val n) (η.val n)) (ζ.val n) =
    (D.complex.addCommGroup n i).add (ω.val n)
      ((D.complex.addCommGroup n i).add (η.val n) (ζ.val n))
  exact (D.complex.addCommGroup n i).add_assoc _ _ _

/-- Commutativity of addition in the projective limit. -/
theorem WOmegaOf.add_comm {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω η : WOmegaOf p D i) :
    WOmegaOf.add p D i ω η = WOmegaOf.add p D i η ω := by
  apply WOmegaOf.ext p D i
  intro n
  change
    (D.complex.addCommGroup n i).add (ω.val n) (η.val n) =
      (D.complex.addCommGroup n i).add (η.val n) (ω.val n)
  exact (D.complex.addCommGroup n i).add_comm _ _

/-- The zero family is a left identity for projective-limit addition. -/
theorem WOmegaOf.zero_add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.add p D i (WOmegaOf.zero p D i) ω = ω := by
  apply WOmegaOf.ext p D i
  intro n
  rw [WOmegaOf.π_add_def]
  change (D.complex.addCommGroup n i).add 0 (ω.val n) = ω.val n
  exact (D.complex.addCommGroup n i).zero_add _

/-- The zero family is a right identity for projective-limit addition. -/
theorem WOmegaOf.add_zero {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.add p D i ω (WOmegaOf.zero p D i) = ω := by
  apply WOmegaOf.ext p D i
  intro n
  rw [WOmegaOf.π_add_def]
  change (D.complex.addCommGroup n i).add (ω.val n) 0 = ω.val n
  exact (D.complex.addCommGroup n i).add_zero _

/-- Negation is an additive inverse in the projective limit. -/
theorem WOmegaOf.add_neg {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.add p D i ω (WOmegaOf.neg p D i ω) = WOmegaOf.zero p D i := by
  apply WOmegaOf.ext p D i
  intro n
  change
    (D.complex.addCommGroup n i).add (ω.val n)
      ((D.complex.addCommGroup n i).neg (ω.val n)) =
      (0 : D.complex.P n i)
  exact add_neg_cancel _

/-- Projection of an addition whose two operands have been transported to a common degree. -/
theorem WOmegaOf.π_add_cast {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    {i j m : ℕ} (h₁ : i = m) (h₂ : j = m)
    (n : ℕ) (ω : WOmegaOf p D i) (η : WOmegaOf p D j) :
    WOmegaOf.π p D m n
        (WOmegaOf.add p D m
          (WOmegaOf.cast p D h₁ ω) (WOmegaOf.cast p D h₂ η)) =
      (D.complex.addCommGroup n m).add
        (Eq.mp (congrArg (fun q => WnOmegaOf p D n q) h₁) (ω.val n))
        (Eq.mp (congrArg (fun q => WnOmegaOf p D n q) h₂) (η.val n)) := by
  cases h₁
  cases h₂
  rfl

/-- Multiplication in the projective limit is the levelwise graded product. -/
noncomputable def WOmegaOf.mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j : ℕ)
    (ω : WOmegaOf p D i) (η : WOmegaOf p D j) : WOmegaOf p D (j + i) :=
  WOmegaOf.mk (p := p) (D := D) (i := j + i)
    (fun n => D.complex.mul (ω.val n) (η.val n)) (by
      intro n
      rw [D.complex.R_mul, ω.property n, η.property n])

/-- Projection of a multiplication followed by a degree transport. -/
theorem WOmegaOf.π_cast_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S)
    {i j m : ℕ} (h : j + i = m)
    (n : ℕ) (ω : WOmegaOf p D i) (η : WOmegaOf p D j) :
    WOmegaOf.π p D m n
        (WOmegaOf.cast p D h (WOmegaOf.mul p D i j ω η)) =
      Eq.mp (congrArg (fun q => WnOmegaOf p D n q) h)
        (D.complex.mul (ω.val n) (η.val n)) := by
  cases h
  rfl

/-- The unit in degree zero of the projective limit. -/
noncomputable def WOmegaOf.one {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) : WOmegaOf p D 0 :=
  WOmegaOf.mk (p := p) (D := D) (i := 0)
    (fun n => D.complex.one n) (by
      intro n
      exact D.complex.R_one n)

/-- The exterior differential on the projective limit. -/
noncomputable def WOmegaOf.d {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) : WOmegaOf p D (i + 1) :=
  WOmegaOf.mk (p := p) (D := D) (i := i + 1)
    (fun n => D.complex.d (ω.val n)) (by
      intro n
      rw [D.complex.R_d, ω.property n])

/-- Projection of the levelwise zero. -/
theorem WOmegaOf.π_zero {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ) :
    WOmegaOf.π p D i n (0 : WOmegaOf p D i) = (0 : D.complex.P n i) := by
  change (0 : D.complex.P n i) = 0
  rfl

/-- Projection of levelwise addition. -/
theorem WOmegaOf.π_add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ)
    (ω η : WOmegaOf p D i) :
    WOmegaOf.π p D i n (ω + η) =
      (D.complex.addCommGroup n i).add
        (WOmegaOf.π p D i n ω) (WOmegaOf.π p D i n η) := by
  letI : ∀ n i, AddCommGroup (D.complex.P n i) := D.complex.addCommGroup
  change
    (D.complex.addCommGroup n i).add (ω.val n) (η.val n) =
      (D.complex.addCommGroup n i).add (ω.val n) (η.val n)
  rfl

/-- Projection of levelwise multiplication. -/
theorem WOmegaOf.π_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j n : ℕ)
    (ω : WOmegaOf p D i) (η : WOmegaOf p D j) :
    WOmegaOf.π p D (j + i) n (WOmegaOf.mul p D i j ω η) =
      D.complex.mul (WOmegaOf.π p D i n ω) (WOmegaOf.π p D j n η) := by
  change D.complex.mul (ω.val n) (η.val n) =
    D.complex.mul (ω.val n) (η.val n)
  rfl

/-- Projection commutes with the exterior differential. -/
theorem WOmegaOf.π_d {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.π p D (i + 1) n (WOmegaOf.d p D i ω) =
      D.complex.d (WOmegaOf.π p D i n ω) := by
  change D.complex.d (ω.val n) = D.complex.d (ω.val n)
  rfl

/-- Frobenius on the projective limit is defined by shifting the family one
level upward and applying the levelwise Frobenius. -/
noncomputable def WOmegaOf.F {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) : WOmegaOf p D i :=
  WOmegaOf.mk (p := p) (D := D) (i := i)
    (fun n => D.complex.F (ω.val (n + 1))) (by
      intro n
      rw [D.complex.R_F, ω.property (n + 1)])

/-- Projection of the projective-limit Frobenius. -/
theorem WOmegaOf.π_F {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i n : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.π p D i n (WOmegaOf.F p D i ω) =
      D.complex.F (WOmegaOf.π p D i (n + 1) ω) := by
  rfl

/-- Frobenius is additive on the projective limit. -/
theorem WOmegaOf.F_add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω η : WOmegaOf p D i) :
    WOmegaOf.F p D i (WOmegaOf.add p D i ω η) =
      WOmegaOf.add p D i (WOmegaOf.F p D i ω) (WOmegaOf.F p D i η) := by
  apply WOmegaOf.ext p D i
  intro n
  change D.complex.F
      ((D.complex.addCommGroup (n + 1) i).add (ω.val (n + 1)) (η.val (n + 1))) =
    (D.complex.addCommGroup n i).add
      (D.complex.F (ω.val (n + 1))) (D.complex.F (η.val (n + 1)))
  exact D.complex.F_add (ω.val (n + 1)) (η.val (n + 1))

/-- Frobenius is multiplicative on the projective limit. -/
theorem WOmegaOf.F_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j : ℕ)
    (ω : WOmegaOf p D i) (η : WOmegaOf p D j) :
    WOmegaOf.F p D (j + i) (WOmegaOf.mul p D i j ω η) =
      WOmegaOf.mul p D i j (WOmegaOf.F p D i ω) (WOmegaOf.F p D j η) := by
  apply WOmegaOf.ext p D (j + i)
  intro n
  change D.complex.F (D.complex.mul (ω.val (n + 1)) (η.val (n + 1))) =
    D.complex.mul (D.complex.F (ω.val (n + 1))) (D.complex.F (η.val (n + 1)))
  exact D.complex.F_mul (ω.val (n + 1)) (η.val (n + 1))

/-- The differential squares to zero on the projective limit. -/
theorem WOmegaOf.d_sq {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.d p D (i + 1) (WOmegaOf.d p D i ω) = WOmegaOf.zero p D (i + 2) := by
  apply WOmegaOf.ext p D (i + 2)
  intro n
  change D.complex.d (D.complex.d (ω.val n)) =
    (0 : D.complex.P n (i + 2))
  exact D.complex.d_sq (ω.val n)

/-- The differential is additive on the projective limit. -/
theorem WOmegaOf.d_add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω η : WOmegaOf p D i) :
    WOmegaOf.d p D i (WOmegaOf.add p D i ω η) =
      WOmegaOf.add p D (i + 1)
        (WOmegaOf.d p D i ω) (WOmegaOf.d p D i η) := by
  apply WOmegaOf.ext p D (i + 1)
  intro n
  change D.complex.d
      ((D.complex.addCommGroup n i).add (ω.val n) (η.val n)) =
    (D.complex.addCommGroup n (i + 1)).add
      (D.complex.d (ω.val n)) (D.complex.d (η.val n))
  exact D.complex.d_add (ω.val n) (η.val n)

/-- The product is additive in the right factor on the projective limit. -/
theorem WOmegaOf.mul_add {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j : ℕ)
    (ω : WOmegaOf p D i) (η ζ : WOmegaOf p D j) :
    WOmegaOf.mul p D i j ω (WOmegaOf.add p D j η ζ) =
      WOmegaOf.add p D (j + i)
        (WOmegaOf.mul p D i j ω η) (WOmegaOf.mul p D i j ω ζ) := by
  apply WOmegaOf.ext p D (j + i)
  intro n
  change D.complex.mul (ω.val n)
      ((D.complex.addCommGroup n j).add (η.val n) (ζ.val n)) =
    (D.complex.addCommGroup n (j + i)).add
      (D.complex.mul (ω.val n) (η.val n))
      (D.complex.mul (ω.val n) (ζ.val n))
  exact D.complex.mul_add (ω.val n) (η.val n) (ζ.val n)

/-- The product is additive in the left factor on the projective limit. -/
theorem WOmegaOf.add_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j : ℕ)
    (ω η : WOmegaOf p D i) (ζ : WOmegaOf p D j) :
    WOmegaOf.mul p D i j (WOmegaOf.add p D i ω η) ζ =
      WOmegaOf.add p D (j + i)
        (WOmegaOf.mul p D i j ω ζ) (WOmegaOf.mul p D i j η ζ) := by
  apply WOmegaOf.ext p D (j + i)
  intro n
  change D.complex.mul
      ((D.complex.addCommGroup n i).add (ω.val n) (η.val n)) (ζ.val n) =
    (D.complex.addCommGroup n (j + i)).add
      (D.complex.mul (ω.val n) (ζ.val n))
      (D.complex.mul (η.val n) (ζ.val n))
  exact D.complex.add_mul (ω.val n) (η.val n) (ζ.val n)

/-- The unit acts as a left identity in the projective limit. -/
theorem WOmegaOf.one_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.mul p D 0 i (WOmegaOf.one p D) ω = ω := by
  apply WOmegaOf.ext p D i
  intro n
  change D.complex.mul (D.complex.one n) (ω.val n) = ω.val n
  exact D.complex.one_mul (ω.val n)

/-- The unit acts as a right identity in the projective limit. -/
theorem WOmegaOf.mul_one {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i : ℕ)
    (ω : WOmegaOf p D i) :
    WOmegaOf.cast p D (by omega : 0 + i = i)
      (WOmegaOf.mul p D i 0 ω (WOmegaOf.one p D)) = ω := by
  apply WOmegaOf.ext p D i
  intro n
  change (WOmegaOf.cast p D (by omega : 0 + i = i)
      (WOmegaOf.mul p D i 0 ω (WOmegaOf.one p D))).val n = ω.val n
  rw [WOmegaOf.cast_val]
  change Eq.mp (congrArg (D.complex.P n) (by omega : 0 + i = i))
      (D.complex.mul (ω.val n) (D.complex.one n)) = ω.val n
  exact D.complex.mul_one (ω.val n)

/-- Associativity of the graded product in the projective limit. -/
theorem WOmegaOf.mul_assoc {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j k : ℕ)
    (ω : WOmegaOf p D i) (η : WOmegaOf p D j) (ζ : WOmegaOf p D k) :
    WOmegaOf.cast p D (by omega : k + (j + i) = (k + j) + i)
      (WOmegaOf.mul p D (j + i) k (WOmegaOf.mul p D i j ω η) ζ) =
      WOmegaOf.mul p D i (k + j) ω (WOmegaOf.mul p D j k η ζ) := by
  apply WOmegaOf.ext p D ((k + j) + i)
  intro n
  change (WOmegaOf.cast p D (by omega : k + (j + i) = (k + j) + i)
      (WOmegaOf.mul p D (j + i) k (WOmegaOf.mul p D i j ω η) ζ)).val n =
    (WOmegaOf.mul p D i (k + j) ω (WOmegaOf.mul p D j k η ζ)).val n
  rw [WOmegaOf.cast_val]
  change Eq.mp (congrArg (D.complex.P n)
      (by omega : k + (j + i) = (k + j) + i))
      (D.complex.mul (D.complex.mul (ω.val n) (η.val n)) (ζ.val n)) =
    D.complex.mul (ω.val n) (D.complex.mul (η.val n) (ζ.val n))
  exact D.complex.mul_assoc (ω.val n) (η.val n) (ζ.val n)

/-- The Leibniz rule on the projective limit (with graded sign). -/
theorem WOmegaOf.d_mul {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (D : StandardConstructionConclusion p R S) (i j : ℕ)
    (ω : WOmegaOf p D i) (η : WOmegaOf p D j) :
    WOmegaOf.d p D (j + i) (WOmegaOf.mul p D i j ω η) =
      WOmegaOf.add p D (j + i + 1)
        (WOmegaOf.cast p D (by omega : j + (i + 1) = j + i + 1)
          (WOmegaOf.mul p D (i + 1) j (WOmegaOf.d p D i ω) η))
        (WOmegaOf.cast p D (by omega : j + 1 + i = j + i + 1)
          (WOmegaOf.zsmul p D (j + 1 + i) ((-1 : ℤ) ^ i)
            (WOmegaOf.mul p D i (j + 1) ω (WOmegaOf.d p D j η)))) := by
  apply WOmegaOf.ext p D (j + i + 1)
  intro n
  change D.complex.d (D.complex.mul (ω.val n) (η.val n)) =
    WOmegaOf.π p D (j + i + 1) n
      (WOmegaOf.add p D (j + i + 1)
        (WOmegaOf.cast p D (by omega : j + (i + 1) = j + i + 1)
          (WOmegaOf.mul p D (i + 1) j (WOmegaOf.d p D i ω) η))
        (WOmegaOf.cast p D (by omega : j + 1 + i = j + i + 1)
          (WOmegaOf.zsmul p D (j + 1 + i) ((-1 : ℤ) ^ i)
            (WOmegaOf.mul p D i (j + 1) ω (WOmegaOf.d p D j η)))))
  rw [WOmegaOf.π_add_cast]
  change D.complex.d (D.complex.mul (ω.val n) (η.val n)) =
    D.complex.mul (D.complex.d (ω.val n)) (η.val n) +
      Eq.mp (congrArg (D.complex.P n)
        (by omega : (j + 1) + i = (j + i) + 1))
        ((-1 : ℤ) ^ i • D.complex.mul (ω.val n) (D.complex.d (η.val n)))
  exact D.complex.d_mul (ω.val n) (η.val n)

/-- A levelwise base-change isomorphism with all operations of the
`F`-`V`-pro-complex transported across it.  This is the exact algebraic data
used by the étale base-change theorem; the construction of these data from an
étale ring map is the separate Witt-vector input in Langer--Zink. -/
structure EtaleBaseChangeData {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T) where
  /-- The underlying étale extension. -/
  algebraMapST : S →ₐ[R] T
  etale : Algebra.Etale S T
  /-- The induced maps on truncated Witt-vector scalars. -/
  wittMap : ∀ n, TruncatedWittVector p n S →+* TruncatedWittVector p n T
  wittMap_nat : ∀ n x,
    wittMap n (TruncatedWittVector.truncFrobenius n x) =
      TruncatedWittVector.truncFrobenius n (wittMap (n + 1) x)
  levelEquiv : ∀ n i, C.complex.P n i ≃ D.complex.P n i
  map_add : ∀ {n i} (x y : C.complex.P n i),
    levelEquiv n i (x + y) = levelEquiv n i x + levelEquiv n i y
  map_mul : ∀ {n i j} (x : C.complex.P n i) (y : C.complex.P n j),
    levelEquiv n (j + i) (C.complex.mul x y) =
      D.complex.mul (levelEquiv n i x) (levelEquiv n j y)
  map_one : ∀ n, levelEquiv n 0 (C.complex.one n) = D.complex.one n
  map_d : ∀ {n i} (x : C.complex.P n i),
    levelEquiv n (i + 1) (C.complex.d x) = D.complex.d (levelEquiv n i x)
  map_R : ∀ {n i} (x : C.complex.P (n + 1) i),
    levelEquiv n i (C.complex.R x) = D.complex.R (levelEquiv (n + 1) i x)
  map_F : ∀ {n i} (x : C.complex.P (n + 1) i),
    levelEquiv n i (C.complex.F x) = D.complex.F (levelEquiv (n + 1) i x)
  map_V : ∀ {n i} (x : C.complex.P n i),
    levelEquiv (n + 1) i (C.complex.V x) = D.complex.V (levelEquiv n i x)
  map_scalar : ∀ {n} (x : TruncatedWittVector p n S),
    levelEquiv n 0 (C.complex.scalar n x) = D.complex.scalar n (wittMap n x)
  /-- The base-change map is the canonical map on degree-zero scalars. -/
  wittMap_scalar : ∀ n x,
    levelEquiv n 0 (C.complex.scalar n x) =
      D.complex.scalar n (wittMap n x)

/-- The levelwise étale maps assemble to an equivalence on the
projective-limit objects.  The `map_R` field is exactly what is needed to
send compatible families to compatible families. -/
noncomputable def etale_base_change_limitEquiv {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i : ℕ) :
    WOmegaOf p C i ≃ WOmegaOf p D i :=
  { toFun := fun ω =>
      WOmegaOf.mk (p := p) (D := D) (i := i)
        (fun n => h.levelEquiv n i (ω.val n)) (by
          intro n
          rw [← h.map_R, ω.property n])
    invFun := fun η =>
      WOmegaOf.mk (p := p) (D := C) (i := i)
        (fun n => (h.levelEquiv n i).symm (η.val n)) (by
          intro n
          apply (h.levelEquiv n i).injective
          change (h.levelEquiv n i)
              (C.complex.R ((h.levelEquiv (n + 1) i).symm (η.val (n + 1)))) =
            (h.levelEquiv n i) ((h.levelEquiv n i).symm (η.val n))
          rw [h.map_R]
          simp only [Equiv.apply_symm_apply]
          exact η.property n)
    left_inv := by
      intro ω
      apply WOmegaOf.ext p C i
      intro n
      change (h.levelEquiv n i).symm (h.levelEquiv n i (ω.val n)) = ω.val n
      exact (h.levelEquiv n i).left_inv _
    right_inv := by
      intro η
      apply WOmegaOf.ext p D i
      intro n
      change h.levelEquiv n i ((h.levelEquiv n i).symm (η.val n)) = η.val n
      exact (h.levelEquiv n i).right_inv _ }

/-- Projection formula for the inverse-limit étale equivalence. -/
theorem etale_base_change_limitEquiv_π {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i n : ℕ)
    (ω : WOmegaOf p C i) :
    WOmegaOf.π p D i n (etale_base_change_limitEquiv p C D h i ω) =
      h.levelEquiv n i (WOmegaOf.π p C i n ω) := by
  rfl

/-- The limit equivalence preserves addition. -/
theorem etale_base_change_limitEquiv_add {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i : ℕ)
    (ω η : WOmegaOf p C i) :
    etale_base_change_limitEquiv p C D h i (WOmegaOf.add p C i ω η) =
      WOmegaOf.add p D i
        (etale_base_change_limitEquiv p C D h i ω)
        (etale_base_change_limitEquiv p C D h i η) := by
  apply WOmegaOf.ext p D i
  intro n
  change h.levelEquiv n i
      ((C.complex.addCommGroup n i).add (ω.val n) (η.val n)) =
    (D.complex.addCommGroup n i).add
      (h.levelEquiv n i (ω.val n)) (h.levelEquiv n i (η.val n))
  exact h.map_add (ω.val n) (η.val n)

/-- The limit equivalence preserves the graded product. -/
theorem etale_base_change_limitEquiv_mul {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i j : ℕ)
    (ω : WOmegaOf p C i) (η : WOmegaOf p C j) :
    etale_base_change_limitEquiv p C D h (j + i)
        (WOmegaOf.mul p C i j ω η) =
      WOmegaOf.mul p D i j
        (etale_base_change_limitEquiv p C D h i ω)
        (etale_base_change_limitEquiv p C D h j η) := by
  apply WOmegaOf.ext p D (j + i)
  intro n
  change h.levelEquiv n (j + i)
      (C.complex.mul (ω.val n) (η.val n)) =
    D.complex.mul (h.levelEquiv n i (ω.val n)) (h.levelEquiv n j (η.val n))
  exact h.map_mul (ω.val n) (η.val n)

/-- The limit equivalence preserves the zero family. -/
theorem etale_base_change_limitEquiv_zero {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i : ℕ) :
    etale_base_change_limitEquiv p C D h i (WOmegaOf.zero p C i) =
      WOmegaOf.zero p D i := by
  apply WOmegaOf.ext p D i
  intro n
  change h.levelEquiv n i (0 : C.complex.P n i) =
    (0 : D.complex.P n i)
  apply FVProComplex.eq_self_add_self
  simpa using h.map_add (0 : C.complex.P n i) (0 : C.complex.P n i)

/-- The limit equivalence preserves the degree-zero unit. -/
theorem etale_base_change_limitEquiv_one {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) :
    etale_base_change_limitEquiv p C D h 0 (WOmegaOf.one p C) =
      WOmegaOf.one p D := by
  apply WOmegaOf.ext p D 0
  intro n
  change h.levelEquiv n 0 (C.complex.one n) = D.complex.one n
  exact h.map_one n

/-- The limit equivalence commutes with the exterior differential. -/
theorem etale_base_change_limitEquiv_d {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i : ℕ)
    (ω : WOmegaOf p C i) :
    etale_base_change_limitEquiv p C D h (i + 1)
        (WOmegaOf.d p C i ω) =
      WOmegaOf.d p D i
        (etale_base_change_limitEquiv p C D h i ω) := by
  apply WOmegaOf.ext p D (i + 1)
  intro n
  change h.levelEquiv n (i + 1) (C.complex.d (ω.val n)) =
    D.complex.d (h.levelEquiv n i (ω.val n))
  exact h.map_d (ω.val n)

/-- The limit equivalence commutes with Frobenius. -/
theorem etale_base_change_limitEquiv_F {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) (i : ℕ)
    (ω : WOmegaOf p C i) :
    etale_base_change_limitEquiv p C D h i
        (WOmegaOf.F p C i ω) =
      WOmegaOf.F p D i
        (etale_base_change_limitEquiv p C D h i ω) := by
  apply WOmegaOf.ext p D i
  intro n
  change h.levelEquiv n i (C.complex.F (ω.val (n + 1))) =
    D.complex.F (h.levelEquiv (n + 1) i (ω.val (n + 1)))
  exact h.map_F (ω.val (n + 1))

/-- Theorem 5.8, in its precise Lean form: once the étale Witt-vector
base-change construction supplies `EtaleBaseChangeData`, the canonical
levelwise maps are isomorphisms of `F`-`V`-pro-complexes. -/
noncomputable def etale_base_change {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) :
    ∀ n i, C.complex.P n i ≃ D.complex.P n i :=
  h.levelEquiv

/-- The étale base-change isomorphism exists at every level and degree. -/
theorem etale_base_change_exists {R : Type u} {S T : Type v}
    [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T]
    (C : StandardConstructionConclusion p R S)
    (D : StandardConstructionConclusion p R T)
    (h : EtaleBaseChangeData p C D) :
    ∀ n i, Nonempty (C.complex.P n i ≃ D.complex.P n i) := by
  intro n i
  exact ⟨etale_base_change p C D h n i⟩

end DRW
