import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import MyProject.Witt_n.TruncatedFV

/-!
# `F`-`V`-pro-complexes (Section 5.1 of `Short.tex`)

This file formalizes Definition 5.1 of `Short.tex` (LZ Definition 1.4): an
`F`-`V`-pro-complex over `S/R` is a projective system
`⋯ → Pₙ₊₁ → Pₙ → ⋯ → P₁` of differential graded `W_n(S)/W_n(R)`-algebras
equipped with Frobenius maps `F : Pₙ₊₁ → Pₙ` and Verschiebung maps
`V : Pₙ → Pₙ₊₁` satisfying axioms (i)–(vi).
-/

noncomputable section

universe u v w w' w''

namespace DRW

variable (p : ℕ) [Fact p.Prime]

/-- An `F`-`V`-pro-complex over `S/R` (Definition 5.1 of `Short.tex`). -/
structure FVProComplex (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] where
  /-- The degree-`i` component at level `n`. -/
  P : ℕ → ℕ → Type w
  [addCommGroup : ∀ n i, AddCommGroup (P n i)]
  [module : ∀ n i, Module (TruncatedWittVector p n S) (P n i)]
  /-- Multiplication `Pₙⁱ → Pₙʲ → Pₙ^{j+i}`.  The sum is written `j + i`
  (second degree plus first degree) so that, with Lean 4's `Nat.add`, the
  unit law and the Leibniz rule are cast-free. -/
  mul : ∀ {n i j : ℕ}, P n i → P n j → P n (j + i)
  /-- The unit `1 ∈ Pₙ⁰`. -/
  one : ∀ n, P n 0
  /-- The differential `d : Pₙⁱ → Pₙⁱ⁺¹`. -/
  d : ∀ {n i : ℕ}, P n i → P n (i + 1)
  /-- Restriction `P_{n+1}ⁱ → Pₙⁱ`. -/
  R : ∀ {n i : ℕ}, P (n + 1) i → P n i
  /-- Restriction preserves zero. -/
  R_zero : ∀ {n i : ℕ}, R (0 : P (n + 1) i) = 0
  /-- Restriction preserves negation. -/
  R_neg : ∀ {n i : ℕ} (x : P (n + 1) i), R (-x) = -R x
  /-- Restriction preserves addition. -/
  R_add : ∀ {n i : ℕ} (x y : P (n + 1) i), R (x + y) = R x + R y
  /-- Restriction preserves multiplication. -/
  R_mul : ∀ {n i j : ℕ} (x : P (n + 1) i) (y : P (n + 1) j),
    R (mul x y) = mul (R x) (R y)
  /-- Restriction preserves the unit. -/
  R_one : ∀ n, R (one (n + 1)) = one n
  /-- Restriction commutes with the differential. -/
  R_d : ∀ {n i : ℕ} (x : P (n + 1) i), R (d x) = d (R x)
  /-- Frobenius `P_{n+1}ⁱ → Pₙⁱ`. -/
  F : ∀ {n i : ℕ}, P (n + 1) i → P n i
  /-- Verschiebung `Pₙⁱ → P_{n+1}ⁱ`. -/
  V : ∀ {n i : ℕ}, P n i → P (n + 1) i
  /-- Restriction commutes with Frobenius. -/
  R_F : ∀ {n i : ℕ} (x : P (n + 2) i), R (F x) = F (R x)
  /-- Restriction commutes with Verschiebung, on squares involving only
  positive levels (source level at least 2; level 0 is the zero module). -/
  R_V : ∀ {n i : ℕ} (x : P (n + 2) i), R (V x) = V (R x)
  /-- The structure map `W_n(S) → Pₙ⁰`. -/
  scalar : ∀ n, TruncatedWittVector p n S → P n 0
  /-- Restriction is compatible with the structure maps from truncated Witt
  vectors. This is part of being a projective system of
  `Wₙ(S)`-algebras, and is needed for the universal property of the standard
  construction. -/
  R_scalar : ∀ n (x : TruncatedWittVector p (n + 1) S),
    R (scalar (n + 1) x) = scalar n
      (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
        (Nat.le_succ n) x)
  /-- The structure map is multiplicative. -/
  scalar_mul : ∀ (n : ℕ) (x y : TruncatedWittVector p n S),
    mul (scalar n x) (scalar n y) = scalar n (x * y)
  /-- The structure map sends `1` to `1`. -/
  scalar_one : ∀ n, scalar n 1 = one n
  /-- `d² = 0`. -/
  d_sq : ∀ {n i : ℕ} (ω : P n i), d (d ω) = 0
  /-- The differential is additive. -/
  d_add : ∀ {n i : ℕ} (ω η : P n i), d (ω + η) = d ω + d η
  /-- Right distributivity of the multiplication. -/
  mul_add : ∀ {n i j : ℕ} (ω : P n i) (η ζ : P n j), mul ω (η + ζ) = mul ω η + mul ω ζ
  /-- Left distributivity of the multiplication. -/
  add_mul : ∀ {n i j : ℕ} (ω η : P n i) (ζ : P n j), mul (ω + η) ζ = mul ω ζ + mul η ζ
  /-- dga: `1·ω = ω`. -/
  one_mul : ∀ {n i : ℕ} (ω : P n i), mul (one n) ω = ω
  /-- dga: `ω·1 = ω`. -/
  mul_one : ∀ {n i : ℕ} (ω : P n i),
    Eq.mp (congrArg (P n) (by omega : 0 + i = i)) (mul ω (one n)) = ω
  /-- dga associativity. -/
  mul_assoc : ∀ {n i j k : ℕ} (ω : P n i) (η : P n j) (ζ : P n k),
    Eq.mp (congrArg (P n) (by omega : k + (j + i) = (k + j) + i))
      (mul (mul ω η) ζ) =
    mul ω (mul η ζ)
  /-- dga Leibniz rule: `d(ω·η) = dω·η + (-1)^{|ω|} ω·dη`. -/
  d_mul : ∀ {n i j : ℕ} (ω : P n i) (η : P n j),
    d (mul ω η) =
      mul (d ω) η +
        Eq.mp (congrArg (P n) (by omega : (j + 1) + i = (j + i) + 1))
          ((-1 : ℤ) ^ i • mul ω (d η))
  /-- The Frobenius is additive. -/
  F_add : ∀ {n i : ℕ} (ω η : P (n + 1) i), F (ω + η) = F ω + F η
  /-- The Verschiebung is additive. -/
  V_add : ∀ {n i : ℕ} (ω η : P n i), V (ω + η) = V ω + V η
  /-- Axiom (i): `F` is a morphism of graded algebras. -/
  F_mul : ∀ {n i j : ℕ} (ω : P (n + 1) i) (η : P (n + 1) j),
    F (mul ω η) = mul (F ω) (F η)
  /-- Axiom (iii): `F ∘ V = p`. -/
  FV : ∀ {n i : ℕ} (ω : P n i), F (V ω) = (p : TruncatedWittVector p n S) • ω
  /-- Axiom (iv): `F d V = d`. -/
  FdV : ∀ {n i : ℕ} (ω : P n i), F (d (V ω)) = d ω
  /-- Axiom (vi), the projection formula: `V(ω·F(η)) = V(ω)·η`. -/
  proj : ∀ {n i j : ℕ} (ω : P n i) (η : P (n + 1) j), V (mul ω (F η)) = mul (V ω) η
  /-- Axiom (v): `F d[a] = [a]^{p-1} d[a]` for `a ∈ S`, read at level `n` -/
  FdTeich : ∀ (n : ℕ) (a : S),
    F (d (scalar (n + 1) (WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a)))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        d (scalar n (WittVector.truncate (p := p) n (WittVector.teichmuller p a)))
  /-- The module action agrees with the multiplication by the structure maps. -/
  scalar_mul' : ∀ {n i : ℕ} (a : TruncatedWittVector p n S) (ω : P n i),
    mul (scalar n a) ω = a • ω
  /-- The differential annihilates the constant `p ∈ Wₙ(S)`. -/
  d_scalar_p : ∀ n, d (scalar n (p : TruncatedWittVector p n S)) = 0
  /-- `d(V(1)) = 0`. -/
  dV_one_zero : ∀ n, d (V (one n)) = 0
  /-- Axiom (ii): Frobenius compatibility with structure maps. -/
  F_scalar : ∀ {n : ℕ} (x : TruncatedWittVector p (n + 1) S),
    F (scalar (n + 1) x) = scalar n (TruncatedWittVector.truncFrobenius n x)
  /-- Axiom (ii): Verschiebung compatibility with structure maps. -/
  V_scalar : ∀ {n : ℕ} (x : TruncatedWittVector p n S),
    V (scalar n x) = scalar (n + 1) (TruncatedWittVector.truncVerschiebung n x)

attribute [instance] FVProComplex.addCommGroup FVProComplex.module

namespace FVProComplex

/-- A morphism of `F`-`V`-pro-complexes.  The maps preserve the graded
algebra structure, the differential, the restriction maps, and `F`/`V`.
This is the morphism notion needed to state the initial-object part of
Theorem 5.6. -/
structure Hom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (C : FVProComplex.{u, v, w} p R S)
    (D : FVProComplex.{u, v, w'} p R S) where
  toFun : ∀ n i, C.P n i → D.P n i
  map_add : ∀ {n i} (x y : C.P n i), toFun n i (x + y) = toFun n i x + toFun n i y
  map_mul : ∀ {n i j} (x : C.P n i) (y : C.P n j),
    toFun n (j + i) (C.mul x y) = D.mul (toFun n i x) (toFun n j y)
  map_one : ∀ n, toFun n 0 (C.one n) = D.one n
  map_d : ∀ {n i} (x : C.P n i),
    toFun n (i + 1) (C.d x) = D.d (toFun n i x)
  map_R : ∀ {n i} (x : C.P (n + 1) i),
    toFun n i (C.R x) = D.R (toFun (n + 1) i x)
  map_F : ∀ {n i} (x : C.P (n + 1) i),
    toFun n i (C.F x) = D.F (toFun (n + 1) i x)
  map_V : ∀ {n i} (x : C.P n i),
    toFun (n + 1) i (C.V x) = D.V (toFun n i x)
  map_scalar : ∀ {n} (x : TruncatedWittVector p n S),
    toFun n 0 (C.scalar n x) = D.scalar n x

/-- `C` is initial among `F`-`V`-pro-complexes over the same `S/R`.
The uniqueness clause is intentionally stated on the bundled morphisms,
so later constructions can use the universal property without choosing a
particular representation of graded maps. -/
def Hom.id {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (C : FVProComplex.{u, v, w} p R S) : Hom p C C where
  toFun := fun _ _ x => x
  map_add := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl
  map_d := by intros; rfl
  map_R := by intros; rfl
  map_F := by intros; rfl
  map_V := by intros; rfl
  map_scalar := by intros; rfl

/-- Composition of morphisms. -/
def Hom.comp {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {C : FVProComplex.{u, v, w} p R S}
    {D : FVProComplex.{u, v, w'} p R S}
    {E : FVProComplex.{u, v, w''} p R S}
    (g : Hom p D E) (f : Hom p C D) : Hom p C E where
  toFun := fun n i x => g.toFun n i (f.toFun n i x)
  map_add := by
    intro n i x y
    rw [f.map_add, g.map_add]
  map_mul := by
    intro n i j x y
    rw [f.map_mul, g.map_mul]
  map_one := by
    intro n
    rw [f.map_one, g.map_one]
  map_d := by
    intro n i x
    rw [f.map_d, g.map_d]
  map_R := by
    intro n i x
    rw [f.map_R, g.map_R]
  map_F := by
    intro n i x
    rw [f.map_F, g.map_F]
  map_V := by
    intro n i x
    rw [f.map_V, g.map_V]
  map_scalar := by
    intro n x
    rw [f.map_scalar, g.map_scalar]

/-- Extensionality for morphisms of `F`-`V`-pro-complexes: equality of the
underlying graded maps implies equality of the bundled morphisms (remaining
fields are proofs). -/
@[ext]
theorem Hom.ext {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {C : FVProComplex.{u, v, w} p R S}
    {D : FVProComplex.{u, v, w'} p R S} {f g : Hom p C D}
    (h : ∀ n i (x : C.P n i), f.toFun n i x = g.toFun n i x) : f = g := by
  cases f with
  | mk ftoFun fmap_add fmap_mul fmap_one fmap_d fmap_R fmap_F fmap_V fmap_scalar =>
    cases g with
    | mk gtoFun gmap_add gmap_mul gmap_one gmap_d gmap_R gmap_F gmap_V gmap_scalar =>
      have hf : ftoFun = gtoFun := by
        funext n i x
        exact h n i x
      subst hf
      congr

/-- `C` is initial among `F`-`V`-pro-complexes over the same `S/R`.
The uniqueness clause is intentionally stated on the bundled morphisms,
so later constructions can use the universal property without choosing a
particular representation of graded maps. -/
def IsInitial {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (C : FVProComplex.{u, v, w} p R S) : Prop :=
  ∀ D : FVProComplex.{u, v, w} p R S,
    Nonempty (Hom p C D) ∧ ∀ f g : Hom p C D, f = g

/-- Initiality in an explicitly specified full subcategory of
`FVProComplex`. The predicate records the object laws of that category; its
morphisms remain the ordinary `FVProComplex.Hom` maps. -/
def IsInitialAmong {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (Admissible : FVProComplex.{u, v, w'} p R S → Prop)
    (C : FVProComplex.{u, v, w} p R S) : Prop :=
  ∀ D : FVProComplex.{u, v, w'} p R S, Admissible D →
    Nonempty (Hom p C D) ∧ ∀ f g : Hom p C D, f = g

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (C : FVProComplex p R S)

/-- From `x = x + x` one gets `x = 0`. -/
lemma eq_self_add_self {α : Type*} [AddGroup α] {x : α} (h : x = x + x) : x = 0 := by
  have h' : x + x = x + 0 := by rw [← h, add_zero]
  exact add_left_cancel h'

/-- An additive map sends `0` to `0`. -/
lemma F_zero {n i : ℕ} : C.F (0 : C.P (n + 1) i) = 0 := by
  apply eq_self_add_self
  simpa using C.F_add (n := n) (i := i) (0 : C.P (n + 1) i) (0 : C.P (n + 1) i)

/-- An additive map sends `0` to `0`. -/
lemma V_zero {n i : ℕ} : C.V (0 : C.P n i) = 0 := by
  apply eq_self_add_self
  simpa using C.V_add (n := n) (i := i) (0 : C.P n i) (0 : C.P n i)

/-- The differential is additive, hence kills `0`. -/
lemma d_zero {n i : ℕ} : C.d (0 : C.P n i) = 0 := by
  apply eq_self_add_self
  simpa using C.d_add (n := n) (i := i) (0 : C.P n i) (0 : C.P n i)

/-- Additive maps preserve `ℕ`-scalars. -/
lemma F_nsmul (k : ℕ) {n i : ℕ} (ω : C.P (n + 1) i) : C.F (k • ω) = k • C.F ω := by
  induction k with
  | zero => simp [F_zero p C]
  | succ k ih =>
      rw [show (k + 1) • ω = k • ω + ω by rw [succ_nsmul]]
      rw [show (k + 1) • C.F ω = k • C.F ω + C.F ω by rw [succ_nsmul]]
      rw [C.F_add, ih]

/-- Additive maps preserve `ℕ`-scalars. -/
lemma V_nsmul (k : ℕ) {n i : ℕ} (ω : C.P n i) : C.V (k • ω) = k • C.V ω := by
  induction k with
  | zero => simp [V_zero p C]
  | succ k ih =>
      rw [show (k + 1) • ω = k • ω + ω by rw [succ_nsmul]]
      rw [show (k + 1) • C.V ω = k • C.V ω + C.V ω by rw [succ_nsmul]]
      rw [C.V_add, ih]

/-- The differential preserves `ℕ`-scalars. -/
lemma d_nsmul (k : ℕ) {n i : ℕ} (ω : C.P n i) : C.d (k • ω) = k • C.d ω := by
  induction k with
  | zero => simp [d_zero p C]
  | succ k ih =>
      rw [show (k + 1) • ω = k • ω + ω by rw [succ_nsmul]]
      rw [show (k + 1) • C.d ω = k • C.d ω + C.d ω by rw [succ_nsmul]]
      rw [C.d_add, ih]

/-- In a module over a ring, the ring action of `(k : R)` agrees with the
`ℕ`-action: `(k : R) • x = k • x`. -/
lemma nsmul_eq_smul_cast (k : ℕ) {n i : ℕ} (ω : C.P n i) :
    (k : TruncatedWittVector p n S) • ω = k • ω := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]

/-- `V` is linear over the natural-number action, so `V(p•ω) = p•V(ω)`. -/
lemma V_p_smul {n i : ℕ} (ω : C.P n i) :
    C.V ((p : TruncatedWittVector p n S) • ω) =
      (p : TruncatedWittVector p (n + 1) S) • C.V ω := by
  rw [nsmul_eq_smul_cast p C p ω, V_nsmul p C p ω, nsmul_eq_smul_cast p C p (C.V ω)]

/-- The differential is linear over the natural-number action. -/
lemma d_p_smul {n i : ℕ} (ω : C.P n i) :
    C.d ((p : TruncatedWittVector p n S) • ω) =
      (p : TruncatedWittVector p n S) • C.d ω := by
  rw [nsmul_eq_smul_cast p C p ω, d_nsmul p C p ω, nsmul_eq_smul_cast p C p (C.d ω)]

/-- Zero absorption on the right: `ω·0 = 0`. -/
lemma mul_zero_right {n i j : ℕ} (ω : C.P n i) : C.mul ω (0 : C.P n j) = 0 := by
  apply eq_self_add_self
  simpa using C.mul_add (n := n) (i := i) (j := j) ω (0 : C.P n j) (0 : C.P n j)

/-- Zero absorption on the left: `0·ω = 0`. -/
lemma mul_zero_left {n i j : ℕ} (ω : C.P n j) : C.mul (0 : C.P n i) ω = 0 := by
  apply eq_self_add_self
  simpa using C.add_mul (n := n) (i := i) (j := j) (0 : C.P n i) (0 : C.P n i) ω

/-- The differential sends `-ω` to `-dω`. -/
lemma d_neg {n i : ℕ} (ω : C.P n i) : C.d (-ω) = -C.d ω := by
  apply eq_neg_of_add_eq_zero_left
  calc
    C.d (-ω) + C.d ω = C.d (-ω + ω) := by rw [C.d_add]
    _ = C.d 0 := by rw [neg_add_cancel]
    _ = 0 := d_zero p C

/-- The differential sends a difference to the difference of the values. -/
lemma d_sub {n i : ℕ} (ω η : C.P n i) : C.d (ω - η) = C.d ω - C.d η := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.d_add, d_neg p C η]

/-- Frobenius sends `-ω` to `-Fω`. -/
lemma F_neg {n i : ℕ} (ω : C.P (n + 1) i) : C.F (-ω) = -C.F ω := by
  apply eq_neg_of_add_eq_zero_left
  calc
    C.F (-ω) + C.F ω = C.F (-ω + ω) := by rw [C.F_add]
    _ = C.F 0 := by rw [neg_add_cancel]
    _ = 0 := F_zero p C

/-- Frobenius sends a difference to the difference of the values. -/
lemma F_sub {n i : ℕ} (ω η : C.P (n + 1) i) : C.F (ω - η) = C.F ω - C.F η := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.F_add, F_neg p C η]

/-- Verschiebung sends `-ω` to `-Vω`. -/
lemma V_neg {n i : ℕ} (ω : C.P n i) : C.V (-ω) = -C.V ω := by
  apply eq_neg_of_add_eq_zero_left
  calc
    C.V (-ω) + C.V ω = C.V (-ω + ω) := by rw [C.V_add]
    _ = C.V 0 := by rw [neg_add_cancel]
    _ = 0 := V_zero p C

/-- Verschiebung sends a difference to the difference of the values. -/
lemma V_sub {n i : ℕ} (ω η : C.P n i) : C.V (ω - η) = C.V ω - C.V η := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.V_add, V_neg p C η]

/-- Restriction sends a difference to the difference of the values. -/
lemma R_sub {n i : ℕ} (ω η : C.P (n + 1) i) : C.R (ω - η) = C.R ω - C.R η := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.R_add, C.R_neg]

/-- Restriction preserves integer scalar multiplication.
    Follows from `R_zero`, `R_add`, and `R_neg`. -/
lemma R_zsmul {n i : ℕ} (c : ℤ) (ω : C.P (n + 1) i) : C.R (c • ω) = c • C.R ω := by
  -- R is an additive group homomorphism (R_zero, R_add, R_neg), hence ℤ-linear.
  -- Prove ℕ-case by induction, then deduce general ℤ-case.
  have hpos : ∀ k : ℕ, C.R ((k : ℤ) • ω) = (k : ℤ) • C.R ω := by
    intro k; induction k with
    | zero => simp [C.R_zero]
    | succ k ih =>
      show C.R ((k + 1 : ℤ) • ω) = (k + 1 : ℤ) • C.R ω
      rw [show (k + 1 : ℤ) = (k : ℤ) + 1 from by omega]
      rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, C.R_add, ih]
  cases c with
  | ofNat k => exact hpos k
  | negSucc k =>
    show C.R (Int.negSucc k • ω) = Int.negSucc k • C.R ω
    rw [show (Int.negSucc k : ℤ) = -((k : ℤ) + 1) from by simp [Int.negSucc_eq]]
    rw [neg_zsmul, neg_zsmul, C.R_neg]
    show -C.R (((k : ℤ) + 1) • ω) = -(((k : ℤ) + 1) • C.R ω)
    rw [show ((k : ℤ) + 1 : ℤ) = (↑(k + 1) : ℤ) from by omega]
    exact congrArg Neg.neg (hpos (k + 1))

/-- The multiplication is right-distributive over subtraction. -/
lemma mul_sub_right {n i j : ℕ} (ω : C.P n i) (η ζ : C.P n j) :
    C.mul ω (η - ζ) = C.mul ω η - C.mul ω ζ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.mul_add]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  calc
    C.mul ω (-ζ) + C.mul ω ζ = C.mul ω (-ζ + ζ) := by rw [C.mul_add]
    _ = C.mul ω 0 := by rw [neg_add_cancel]
    _ = 0 := mul_zero_right p C ω

/-- The multiplication is left-distributive over subtraction. -/
lemma mul_sub_left {n i j : ℕ} (ω η : C.P n i) (ζ : C.P n j) :
    C.mul (ω - η) ζ = C.mul ω ζ - C.mul η ζ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.add_mul]
  congr 1
  apply eq_neg_of_add_eq_zero_left
  calc
    C.mul (-η) ζ + C.mul η ζ = C.mul (-η + η) ζ := by rw [C.add_mul]
    _ = C.mul 0 ζ := by rw [neg_add_cancel]
    _ = 0 := mul_zero_left p C ζ/-! ## Transport along definitional index equalities -/

/-- The `congrArg`-cast along the (definitional) equality
`(j + 1) + 0 = (j + 0) + 1` is the identity. -/
lemma cast_succ_add_zero {α : ℕ → Type*} (j : ℕ) (x : α ((j + 1) + 0)) :
    Eq.mp (congrArg α (by omega : (j + 1) + 0 = (j + 0) + 1)) x = x := by
  cases (show (j + 1) + 0 = (j + 0) + 1 by omega) with
  | refl => rfl

/-- The `congrArg`-cast along the (definitional) equality
`k + (0 + 0) = (k + 0) + 0` is the identity. -/
lemma cast_add_zero_zero {α : ℕ → Type*} (k : ℕ) (x : α (k + (0 + 0))) :
    Eq.mp (congrArg α (by omega : k + (0 + 0) = (k + 0) + 0)) x = x := by
  cases (show k + (0 + 0) = (k + 0) + 0 by omega) with
  | refl => rfl

/-- The Leibniz rule at first degree `0` (cast-free). -/
lemma d_mul_zero_left (n i : ℕ) (ω : C.P (n + 1) 0) (η : C.P (n + 1) i) :
    C.d (C.mul ω η) = C.mul (C.d ω) η + C.mul ω (C.d η) := by
  simpa [cast_succ_add_zero] using C.d_mul (n := n + 1) (i := 0) (j := i) ω η

/-- Associativity at first two degrees `0` (cast-free). -/
lemma mul_assoc_zero_zero (n k : ℕ) (ω : C.P n 0) (η : C.P n 0) (ζ : C.P n k) :
    C.mul (C.mul ω η) ζ = C.mul ω (C.mul η ζ) := by
  simpa [cast_add_zero_zero] using C.mul_assoc (n := n) (i := 0) (j := 0) (k := k) ω η ζ

/-! ## The key identities -/

/-- Remark 5.2: `V(F(ω)) = V(1)·ω`. -/
lemma VF (n i : ℕ) (ω : C.P (n + 1) i) :
    C.V (C.F ω) = C.mul (C.V (C.one n)) ω := by
  simpa [C.one_mul] using C.proj (n := n) (i := 0) (j := i) (ω := C.one n) (η := ω)



/-- `d(V(1)·η) = V(1)·dη`. -/
lemma d_mul_Vone (n i : ℕ) (η : C.P (n + 1) i) :
    C.d (C.mul (C.V (C.one n)) η) = C.mul (C.V (C.one n)) (C.d η) := by
  rw [d_mul_zero_left p C n i (C.V (C.one n)) η]
  rw [C.dV_one_zero, mul_zero_left]
  simp

/-- Proposition 5.3(ii): `V d ω = p · d V ω`. -/
theorem Vd (n i : ℕ) (ω : C.P n i) :
    C.V (C.d ω) = (p : TruncatedWittVector p (n + 1) S) • C.d (C.V ω) := by
  have h1 : C.V (C.d ω) = C.mul (C.V (C.one n)) (C.d (C.V ω)) := by
    rw [show C.d ω = C.F (C.d (C.V ω)) by
      exact (C.FdV (n := n) (i := i) ω).symm]
    simpa [C.one_mul] using C.proj (n := n) (i := 0) (j := i + 1)
      (ω := C.one n) (η := C.d (C.V ω))
  have h2 : C.mul (C.V (C.one n)) (C.d (C.V ω)) =
      (p : TruncatedWittVector p (n + 1) S) • C.d (C.V ω) := by
    have hA : C.mul (C.V (C.one n)) (C.V ω) =
        (p : TruncatedWittVector p (n + 1) S) • C.V ω := by
      rw [show C.mul (C.V (C.one n)) (C.V ω) = C.V (C.mul (C.one n) (C.F (C.V ω))) by
        exact (C.proj (n := n) (i := 0) (j := i) (ω := C.one n) (η := C.V ω)).symm]
      rw [C.one_mul]
      rw [C.FV]
      exact V_p_smul p C ω
    have hdA : C.d (C.mul (C.V (C.one n)) (C.V ω)) =
        (p : TruncatedWittVector p (n + 1) S) • C.d (C.V ω) := by
      rw [hA, d_p_smul p C (C.V ω)]
    have hdL : C.d (C.mul (C.V (C.one n)) (C.V ω)) = C.mul (C.V (C.one n)) (C.d (C.V ω)) := by
      exact d_mul_Vone p C n i (C.V ω)
    rw [← hdL, hdA]
  exact h1.trans h2

/-- Cross-level constraint on the square of a scalar differential.

For `w = d(V(scalar x))`, the projection formula identifies
`V((d scalar x)^2)` with `V(1) * w^2`, while Proposition 5.3(ii) and the
degree-zero Leibniz rule identify it with `p * w^2`.  This relation is valid
without assuming degree-one alternation; it is a useful starting point for
the characteristic-two generator-square analysis. -/
theorem scalarDifferential_verschiebung_square_relation (n : ℕ)
    (x : TruncatedWittVector p n S) :
    C.mul (C.V (C.one n))
        (C.mul (C.d (C.V (C.scalar n x))) (C.d (C.V (C.scalar n x)))) =
      (p : TruncatedWittVector p (n + 1) S) •
        C.mul (C.d (C.V (C.scalar n x))) (C.d (C.V (C.scalar n x))) := by
  let dx := C.d (C.scalar n x)
  let w := C.d (C.V (C.scalar n x))
  have hF : C.F w = dx := by
    exact C.FdV (C.scalar n x)
  have hLeib : C.d (C.mul (C.scalar n x) dx) = C.mul dx dx := by
    have h := C.d_mul (n := n) (i := 0) (j := 1) (C.scalar n x) dx
    have hdx : C.d dx = 0 := C.d_sq (C.scalar n x)
    simpa [dx, hdx, cast_succ_add_zero, pow_zero,
      FVProComplex.mul_zero_right] using h
  have hVprod : C.V (C.mul (C.scalar n x) dx) =
      C.mul (C.V (C.scalar n x)) w := by
    rw [← hF]
    exact C.proj (n := n) (i := 0) (j := 1)
      (C.scalar n x) w
  have hdVprod : C.d (C.mul (C.V (C.scalar n x)) w) =
      C.mul w w := by
    have h := d_mul_zero_left p C n 1 (C.V (C.scalar n x)) w
    have hw : C.d w = 0 := C.d_sq (C.V (C.scalar n x))
    simpa [w, hw, FVProComplex.mul_zero_right] using h
  have hByVd : C.V (C.mul dx dx) =
      (p : TruncatedWittVector p (n + 1) S) • C.mul w w := by
    rw [← hLeib]
    have h := Vd p C n 1 (C.mul (C.scalar n x) dx)
    rw [hVprod, hdVprod] at h
    exact h
  have hByProjection : C.V (C.mul dx dx) =
      C.mul (C.V (C.one n)) (C.mul w w) := by
    have h := C.proj (n := n) (i := 0) (j := 2)
      (C.one n) (C.mul w w)
    rw [C.one_mul, C.F_mul, hF] at h
    exact h
  rw [hByProjection] at hByVd
  simpa [dx, w] using hByVd

/-- Proposition 5.3(iii): `d F ω = p · F d ω`. -/
theorem dF (n i : ℕ) (ω : C.P (n + 1) i) :
    C.d (C.F ω) = (p : TruncatedWittVector p n S) • C.F (C.d ω) := by
  rw [show C.d (C.F ω) = C.F (C.d (C.V (C.F ω))) by
    exact (C.FdV (n := n) (i := i) (ω := C.F ω)).symm]
  rw [VF p C n i ω]
  rw [d_mul_Vone p C n i ω]
  rw [C.F_mul]
  rw [C.FV]
  rw [show (p : TruncatedWittVector p n S) • C.one n =
      C.mul (C.scalar n (p : TruncatedWittVector p n S)) (C.one n) by
    exact (C.scalar_mul' (n := n) (i := 0) (p : TruncatedWittVector p n S) (C.one n)).symm]
  rw [mul_assoc_zero_zero p C n (i + 1) (C.scalar n (p : TruncatedWittVector p n S))
    (C.one n) (C.F (C.d ω))]
  rw [C.one_mul, C.scalar_mul']

/-- Proposition 5.3(v): `d V d ω = 0`. -/
theorem dVd (n i : ℕ) (ω : C.P n i) : C.d (C.V (C.d ω)) = 0 := by
  rw [Vd p C n i ω, d_p_smul p C (C.d (C.V ω)), C.d_sq]
  simp

/-- Proposition 5.3(v): `d F d ω = 0`. -/
theorem dFd (n i : ℕ) (ω : C.P (n + 1) i) : C.d (C.F (C.d ω)) = 0 := by
  rw [dF p C n (i + 1) (C.d ω), C.d_sq, F_zero p C]
  simp

/-! ## Further consequences of Proposition 5.3 -/

/-- Proposition 5.3(i) (two-factor case):
`V(ω₀ · dω₁ · dω₂) = V(ω₀) · dV(ω₁) · dV(ω₂)`. -/
theorem V_mul_d (n : ℕ) (ξ η : C.P n 0) :
    C.V (C.mul ξ (C.d η)) = C.mul (C.V ξ) (C.d (C.V η)) := by
  rw [show C.d η = C.F (C.d (C.V η)) from (C.FdV η).symm]
  exact C.proj (n := n) (i := 0) (j := 1) ξ (C.d (C.V η))

/-- Proposition 5.3(i) (two-factor case):
`V(ω₀ · dω₁ · dω₂) = V(ω₀) · dV(ω₁) · dV(ω₂)`. -/
theorem VddV (n i₁ i₂ : ℕ) (ω₀ : C.P n 0) (ω₁ : C.P n i₁) (ω₂ : C.P n i₂) :
    C.V (C.mul (C.mul ω₀ (C.d ω₁)) (C.d ω₂)) =
      C.mul (C.mul (C.V ω₀) (C.d (C.V ω₁))) (C.d (C.V ω₂)) := by
  show C.V (C.mul (C.mul ω₀ (C.d ω₁)) (C.d ω₂)) =
    C.mul (C.mul (C.V ω₀) (C.d (C.V ω₁))) (C.d (C.V ω₂))
  rw [show C.d ω₂ = C.F (C.d (C.V ω₂)) from (C.FdV ω₂).symm]
  rw [C.proj]
  rw [show C.d ω₁ = C.F (C.d (C.V ω₁)) from (C.FdV ω₁).symm]
  rw [C.proj]

/-- Proposition 5.3(iv): `V(ξ · [a]^{p-1}) · dV[a] = V(ξ) · d[a]`.

Proof chain (using only FVProComplex axioms):
  V(ξ·[a]^{p-1}) · dV[a]
= V(ξ·[a]^{p-1} · F(dV[a]))      [by proj]
= V(ξ·[a]^{p-1} · d[a])           [by FdV]
= V(ξ · ([a]^{p-1}·d[a]))         [by assoc]
= V(ξ · F(d[a]_{n+1}))            [by scalar_mul' + FdTeich]
= V(ξ) · d[a]_{n+1}               [by proj] -/
theorem V_xi_FdV (n : ℕ) (a : S) (ξ : C.P n 0) :
    C.mul
      (C.V (C.mul ξ
        (C.scalar n
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a) ^ (p - 1)))))
      (C.d (C.V
        (C.scalar n
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a))))) =
    C.mul (C.V ξ)
      (C.d (C.scalar (n + 1)
        (WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a)))) := by
  set teich_n :=
    WittVector.truncate (p := p) n (WittVector.teichmuller p a) with teich_n_def
  set teich_np1 :=
    WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a) with teich_np1_def
  -- We prove it term-by-term.
  -- h_proj1: proj applied in reverse direction
  have h_proj1 := C.proj (n := n) (i := 0) (j := 1)
    (ω := C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
    (η := C.d (C.V (C.scalar n teich_n)))
  -- h_fdv: FdV for [a]_n
  have h_fdv := C.FdV (n := n) (i := 0) (ω := C.scalar n teich_n)
  -- h_teichmul: [a]_n^{p-1} • d[a]_n = F(d[a]_{n+1})
  -- From scalar_mul': mul(scalar(a), ω) = a • ω
  -- So a • ω = mul(scalar(a), ω)
  -- And FdTeich: F(d([a]_{n+1})) = [a]_n^{p-1} • d([a]_n)
  have h_teichmul :
      C.mul (C.scalar n (teich_n ^ (p - 1))) (C.d (C.scalar n teich_n)) =
      C.F (C.d (C.scalar (n + 1) teich_np1)) := by
    rw [C.scalar_mul', ← C.FdTeich]
  -- h_proj2: proj forward direction
  have h_proj2 := C.proj (n := n) (i := 0) (j := 1)
    (ω := ξ) (η := C.d (C.scalar (n + 1) teich_np1))
  -- Now assemble: LHS = V(ξ·[a]^{p-1}) · dV[a]
  --   = V((ξ·[a]^{p-1}) · F(dV[a]))          by h_proj1.symm
  --   = V((ξ·[a]^{p-1}) · d[a])               by congrArg V (congrArg (mul ...) h_fdv)
  --   = V(ξ · ([a]^{p-1} · d[a]))             by mul_assoc
  --   = V(ξ · F(d[a]_{n+1}))                  by congrArg V (congrArg (mul ξ) h_teichmul)
  --   = V(ξ) · d[a]_{n+1}                     by h_proj2
  --   = RHS
  -- Directly prove the equality:
  -- The key difficulty is that the complex multiplication is not std multiplication,
  -- so we need to carefully unfold.
  -- Strategy: prove that the LHS and RHS are both equal to the same thing.
  -- Actually, let's use Eq.trans chain with explicit intermediate terms.
  -- LHS = V((ξ·[a]^{p-1}) · F(dV([a]_n)))  [by h_proj1]
  -- First rewrite: F(dV([a]_n)) → d([a]_n)
  -- C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) (C.F (C.d (C.V (C.scalar n teich_n)))))
  -- = C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) (C.d (C.scalar n teich_n)))
  -- This is a congrArg: C.V (C.mul X (C.F Y)) = C.V (C.mul X (C.d Z)) when Y = C.V Z and F(d(V Z)) = d(Z)
  -- We need: congrArg (fun e => C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) e)) h_fdv
  -- Wait, that gives us: C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) (C.F (C.d (C.V (C.scalar n teich_n)))))
  -- = C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) (C.d (C.scalar n teich_n)))
  -- But we need h_fdv to apply inside: h_fdv : C.F (C.d (C.V (C.scalar n teich_n))) = C.d (C.scalar n teich_n)
  -- So we need: C.V (C.mul _ (C.F (C.d (C.V (C.scalar n teich_n)))))
  --             = C.V (C.mul _ (C.d (C.scalar n teich_n)))
  -- which is congrArg (fun e => C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) e)) h_fdv
  -- But this creates a cast issue because F(d(V(x))) : P_n 1 and d(x) : P_n 1.
  -- Actually they should have the same type.
  -- Let me try:
  have step2 :
      C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
        (C.F (C.d (C.V (C.scalar n teich_n))))) =
      C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
        (C.d (C.scalar n teich_n))) :=
    congrArg (fun e => C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))) e)) h_fdv
  -- step3: replace the inner [a]^{p-1} · d[a] with F(d[a]_{n+1})
  have step3 :
      C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
        (C.d (C.scalar n teich_n))) =
      C.V (C.mul ξ
        (C.F (C.d (C.scalar (n + 1) teich_np1)))) := by
    -- associativity: (ξ · [a]^{p-1}) · d[a] = ξ · ([a]^{p-1} · d[a])
    -- then h_teichmul: [a]^{p-1} · d[a] = F(d[a]_{n+1})
    have h_assoc := C.mul_assoc ξ
      (C.scalar n (teich_n ^ (p - 1)))
      (C.d (C.scalar n teich_n))
    simp only [cast_add_zero_zero] at h_assoc
    rw [h_assoc, h_teichmul]
  have step4 := h_proj2
  -- Chain: LHS = step1 = step2 = step3 = step4 = RHS
  calc C.mul (C.V (C.mul ξ (C.scalar n (teich_n ^ (p - 1)))))
        (C.d (C.V (C.scalar n teich_n))) =
      C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
        (C.F (C.d (C.V (C.scalar n teich_n))))) := h_proj1.symm
    _ = C.V (C.mul (C.mul ξ (C.scalar n (teich_n ^ (p - 1))))
          (C.d (C.scalar n teich_n))) := step2
    _ = C.V (C.mul ξ
          (C.F (C.d (C.scalar (n + 1) teich_np1)))) := step3
    _ = C.mul (C.V ξ)
          (C.d (C.scalar (n + 1) teich_np1)) := h_proj2

/-- The Verschiebung image of a product of two Witt scalars multiplies by
`p`. This is the ring-level identity used in the Verschiebung induction of
Lemma 5.4. -/
theorem V_scalar_mul_V_scalar (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    C.mul (C.V (C.scalar n x)) (C.V (C.scalar n y)) =
      (p : TruncatedWittVector p (n + 1) S) •
        C.V (C.scalar n (x * y)) := by
  calc
    C.mul (C.V (C.scalar n x)) (C.V (C.scalar n y)) =
        C.V (C.mul (C.scalar n x) (C.F (C.V (C.scalar n y)))) := by
      exact (C.proj (n := n) (i := 0) (j := 0)
        (C.scalar n x) (C.V (C.scalar n y))).symm
    _ = C.V (C.scalar n ((p : TruncatedWittVector p n S) * (x * y))) := by
      congr 1
      rw [C.FV, ← C.scalar_mul' (n := n) (i := 0)
        (p : TruncatedWittVector p n S) (C.scalar n y)]
      calc
        C.mul (C.scalar n x)
            (C.mul (C.scalar n (p : TruncatedWittVector p n S))
              (C.scalar n y)) =
            C.mul (C.mul (C.scalar n x)
              (C.scalar n (p : TruncatedWittVector p n S)))
              (C.scalar n y) := by
                exact (mul_assoc_zero_zero p C n 0
                  (C.scalar n x)
                  (C.scalar n (p : TruncatedWittVector p n S))
                  (C.scalar n y)).symm
        _ = C.scalar n ((x * (p : TruncatedWittVector p n S)) * y) := by
          rw [C.scalar_mul, C.scalar_mul]
        _ = C.scalar n ((p : TruncatedWittVector p n S) * (x * y)) := by
          congr 1
          ring
    _ = (p : TruncatedWittVector p (n + 1) S) •
          C.V (C.scalar n (x * y)) := by
      have hscalar : C.scalar n ((p : TruncatedWittVector p n S) * (x * y)) =
          (p : TruncatedWittVector p n S) • C.scalar n (x * y) := by
        calc
          C.scalar n ((p : TruncatedWittVector p n S) * (x * y)) =
              C.mul (C.scalar n (p : TruncatedWittVector p n S))
                (C.scalar n (x * y)) := (C.scalar_mul n _ _).symm
          _ = (p : TruncatedWittVector p n S) • C.scalar n (x * y) :=
            C.scalar_mul' (n := n) (i := 0) _ _
      rw [hscalar]
      exact V_p_smul p C (C.scalar n (x * y))

/-- Lemma 5.4's first case: the level-`p` PD identity for a
Teichmüller Witt vector. The general Witt-vector case additionally needs
the additivity and Verschiebung induction from Langer–Zink. -/
theorem pd_condition_p_teich (n : ℕ) (a : S) :
    C.d (C.V (C.scalar n
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a) ^ p))) =
    C.mul (C.V (C.scalar n
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a) ^ (p - 1))))
      (C.d (C.V (C.scalar n
        (WittVector.truncate (p := p) n (WittVector.teichmuller p a))))) := by
  let t := WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a)
  have hpow : TruncatedWittVector.truncFrobenius n t =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ p := by
    exact DRWWittVector.truncF_teich (p := p) n a
  calc
    C.d (C.V (C.scalar n
        (WittVector.truncate (p := p) n (WittVector.teichmuller p a) ^ p))) =
      C.d (C.V (C.F (C.scalar (n + 1) t))) := by
        rw [C.F_scalar]
        exact congrArg (fun z : C.P n 0 => C.d (C.V z))
          (congrArg (C.scalar n) hpow.symm)
    _ = C.d (C.mul (C.V (C.one n)) (C.scalar (n + 1) t)) := by
      rw [FVProComplex.VF]
    _ = C.mul (C.V (C.one n)) (C.d (C.scalar (n + 1) t)) := by
      exact FVProComplex.d_mul_Vone (p := p) C n 0 (C.scalar (n + 1) t)
    _ = C.mul (C.V (C.scalar n
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a) ^ (p - 1))))
        (C.d (C.V (C.scalar n
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a))))) := by
      simpa only [FVProComplex.one_mul] using
        (FVProComplex.V_xi_FdV (p := p) C n a (C.one n)).symm

end FVProComplex
