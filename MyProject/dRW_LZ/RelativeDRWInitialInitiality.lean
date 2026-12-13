import MyProject.dRW_LZ.RelativeDRWInitialAssembly
import MyProject.dRW_LZ.LevelQuotient
import MyProject.dRW_LZ.ProjectionFormula
import MyProject.dRW_LZ.PDDerivation
import MyProject.dRW_LZ.PDOmegaLevelLift
import MyProject.dRW_LZ.ImageExteriorLift
import MyProject.dRW_LZ.RawPDLevel
import MyProject.dRW_LZ.CanonicalTruncatedWittAlgebra

/-!
# R7: levelwise universal arrows into an arbitrary FVProComplex

Roadmap gate: for each target E and each Witt level n, construct

* rawFactor : LevelDGA.Hom (rawPDLevel ... n) (levelOf E n)
* overlineFactor through the Verschiebung ideal I
* finalFactor through the projection ideal J

with finalFactor_R / finalFactor_F / finalFactor_V and finalFactor_unique.
Global FVProComplex.Hom packaging is R8.

This file starts with the target slice levelOf, then builds toward the
PD-derivation that induces rawFactor.
(FVProComplex.Hom.ext lives in FVProComplex.lean; R8 packaging is RelativeDRWInitialGlobal.)
-/

namespace DRW

noncomputable section

universe u v w


variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-! ## Target slice of an FVProComplex as a LevelDGA -/

/-- The degreewise n-slice of an FVProComplex, packaged as a LevelDGA.
All DGA laws are exactly the corresponding FVProComplex axioms at that level. -/
def FVProComplex.levelOf (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    LevelDGA p S n where
  P := fun i => E.P n i
  addCommGroup := fun i => E.addCommGroup n i
  module := fun i => E.module n i
  mul := fun {i j} x y => E.mul (n := n) (i := i) (j := j) x y
  one := E.one n
  d := fun {i} x => E.d (n := n) (i := i) x
  scalar := E.scalar n
  d_sq := fun {i} ω => E.d_sq (n := n) (i := i) ω
  d_add := fun {i} ω η => E.d_add (n := n) (i := i) ω η
  mul_add := fun {i j} ω η ζ => E.mul_add (n := n) (i := i) (j := j) ω η ζ
  add_mul := fun {i j} ω η ζ => E.add_mul (n := n) (i := i) (j := j) ω η ζ
  one_mul := fun {i} ω => E.one_mul (n := n) (i := i) ω
  mul_one := fun {i} ω => E.mul_one (n := n) (i := i) ω
  mul_assoc := fun {i j k} ω η ζ =>
    E.mul_assoc (n := n) (i := i) (j := j) (k := k) ω η ζ
  d_mul := fun {i j} ω η => E.d_mul (n := n) (i := i) (j := j) ω η
  scalar_mul := fun x y => E.scalar_mul n x y
  scalar_one := E.scalar_one n
  scalar_mul' := fun {i} a ω => E.scalar_mul' (n := n) (i := i) a ω

/-! ## Degree-zero part of the raw factor

On degree 0, rawPDLevel.scalar is the identity, so any DGA factor into
levelOf E n must send x to E.scalar n x. Recorded before the graded
rawFactor is assembled via the PD universal property. -/

/-- The unique degree-zero component forced by map_scalar. -/
def rawFactorDegreeZero (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    TruncatedWittVector p n S → (E.levelOf n).P 0 :=
  E.scalar n

theorem rawFactorDegreeZero_eq (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x : TruncatedWittVector p n S) :
    rawFactorDegreeZero (p := p) (R := R) (S := S) E n x = E.scalar n x :=
  rfl

theorem rawFactorDegreeZero_mul (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    rawFactorDegreeZero (p := p) (R := R) (S := S) E n (x * y) =
      (E.levelOf n).mul
        (rawFactorDegreeZero (p := p) (R := R) (S := S) E n x)
        (rawFactorDegreeZero (p := p) (R := R) (S := S) E n y) := by
  change E.scalar n (x * y) = E.mul (E.scalar n x) (E.scalar n y)
  exact (E.scalar_mul n x y).symm

theorem rawFactorDegreeZero_one (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    rawFactorDegreeZero (p := p) (R := R) (S := S) E n 1 = (E.levelOf n).one :=
  E.scalar_one n

/-- Candidate degree-one map on Witt coefficients: d composed with scalar. -/
def rawFactorDegreeOneOnScalar (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    TruncatedWittVector p n S → (E.levelOf n).P 1 :=
  fun x => (E.levelOf n).d (E.scalar n x)

/-- d composed with scalar is additive once scalar is. -/
theorem rawFactorDegreeOneOnScalar_add (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hscalar_add : ∀ x y : TruncatedWittVector p n S,
      E.scalar n (x + y) = E.scalar n x + E.scalar n y)
    (x y : TruncatedWittVector p n S) :
    rawFactorDegreeOneOnScalar (p := p) (R := R) (S := S) E n (x + y) =
      rawFactorDegreeOneOnScalar (p := p) (R := R) (S := S) E n x +
        rawFactorDegreeOneOnScalar (p := p) (R := R) (S := S) E n y := by
  simp only [rawFactorDegreeOneOnScalar, hscalar_add]
  exact (E.levelOf n).d_add _ _

/-! ## Additivity of `scalar`

From `scalar_mul'` and `mul_one`, `E.scalar n a = a • E.one n`, hence `scalar` is additive. -/

theorem FVProComplex.scalar_eq_smul_one (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (a : TruncatedWittVector p n S) :
    E.scalar n a = a • E.one n := by
  -- mul_one: Eq.mp (0+0=0) (mul (scalar a) one) = scalar a
  have h1 := E.mul_one (n := n) (i := 0) (E.scalar n a)
  -- scalar_mul': mul (scalar a) omega = a • omega
  have h2 := E.scalar_mul' (n := n) (i := 0) a (E.one n)
  -- At degree 0 the cast 0+0=0 is rfl, so:
  have hcast :
      Eq.mp (congrArg (E.P n) (by omega : (0 : ℕ) + 0 = 0))
        (E.mul (E.scalar n a) (E.one n)) =
      E.mul (E.scalar n a) (E.one n) := rfl
  calc
    E.scalar n a
        = Eq.mp (congrArg (E.P n) (by omega : (0 : ℕ) + 0 = 0))
            (E.mul (E.scalar n a) (E.one n)) := h1.symm
    _ = E.mul (E.scalar n a) (E.one n) := hcast
    _ = a • E.one n := h2

theorem FVProComplex.scalar_add (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    E.scalar n (x + y) = E.scalar n x + E.scalar n y := by
  simp only [FVProComplex.scalar_eq_smul_one, add_smul]

/-- Frobenius is semilinear for the truncated Witt scalar action. -/
theorem FVProComplex.F_smul (E : FVProComplex.{u, v, w} p R S) (n i : ℕ)
    (a : TruncatedWittVector p (n + 1) S) (x : E.P (n + 1) i) :
    E.F (a • x) =
      TruncatedWittVector.truncFrobenius n a • E.F x := by
  rw [← E.scalar_mul' a x, E.F_mul, E.F_scalar, E.scalar_mul']


/-! ## Relative differential hypothesis

A PD-derivation `W_n(S) → E.P n 1` over `W_n(R)` requires
`d (scalar (algebraMap r)) = 0`. This is part of the relative DGA structure
over `W_n(R)` in Langer–Zink, but is not yet a field of `FVProComplex`
(only `d_scalar_p` is). Until that axiom is added to all instances, R7
factors take it as an explicit hypothesis. -/

/-- `E` is relative over `W_n(R)` at level `n`: `d` kills the image of
`algebraMap W_n(R) W_n(S)` under `scalar`. -/
def FVProComplex.IsRelativeOverWitt (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)] : Prop :=
  ∀ r : TruncatedWittVector p n R,
    E.d (E.scalar n (algebraMap (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) r)) = 0



/-! ## `d(1) = 0` and centrality of scalars

These are the remaining DGA facts needed to promote `d \circ scalar` to a
`Derivation` (and then a `PDDerivation`) over `W_n(R)`. -/

/-- `d(1) = 0`, from Leibniz applied to `1 = 1 * 1`. -/
theorem FVProComplex.d_one (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    E.d (E.one n) = 0 := by
  have h := E.d_mul (n := n) (i := 0) (j := 0) (E.one n) (E.one n)
  -- d(mul 1 1) = mul (d 1) 1 + cast ((-1)^0 • mul 1 (d 1))
  have hone : E.mul (E.one n) (E.one n) = E.one n := E.one_mul (n := n) (i := 0) (E.one n)
  rw [hone] at h
  -- simplify the Leibniz RHS at degree 0
  have hpow : ((-1 : ℤ) ^ (0 : ℕ) : ℤ) = 1 := by norm_num
  -- Use mul_one / one_mul to collapse
  have h1 : E.mul (E.d (E.one n)) (E.one n) = E.d (E.one n) := by
    simpa using E.mul_one (n := n) (i := 1) (E.d (E.one n))
  have h2 : E.mul (E.one n) (E.d (E.one n)) = E.d (E.one n) :=
    E.one_mul (n := n) (i := 1) (E.d (E.one n))
  -- After casts at deg 0 the second summand is also d(1)
  -- Rewrite h to d(1) = d(1) + d(1)
  -- Concrete approach: apply add_left_cancel after rearranging
  -- d(1) = mul(d1)(1) + Eq.mp _ (1 • mul(1)(d1))
  change E.d (E.one n) =
      E.mul (E.d (E.one n)) (E.one n) +
        Eq.mp (congrArg (E.P n) (by omega : (0 + 1) + 0 = (0 + 0) + 1))
          (((-1 : ℤ) ^ (0 : ℕ) : ℤ) • E.mul (E.one n) (E.d (E.one n))) at h
  simp only [pow_zero, one_zsmul] at h
  -- cast (0+1)+0 = (0+0)+1 is rfl on Nat, and P n is equal
  have hcast :
      Eq.mp (congrArg (E.P n) (by omega : (0 + 1) + 0 = (0 + 0) + 1))
        (E.mul (E.one n) (E.d (E.one n))) =
      E.mul (E.one n) (E.d (E.one n)) := by
    simp
  rw [hcast, h1, h2] at h
  -- h : d(1) = d(1) + d(1)
  have h' : E.d (E.one n) + E.d (E.one n) = E.d (E.one n) := h.symm
  simpa [add_eq_left] using h'

/-- Degree-0 scalars act centrally from the right:
`mul ω (scalar a) = a • ω`. Required for the Leibniz identity of `d ∘ scalar`
as a Mathlib `Derivation` (which uses left module actions on both summands).

This is the degree-0 case of graded commutativity and is not yet a field of
`FVProComplex` / `LevelDGA`; R7 takes it as a hypothesis until it is promoted. -/
def FVProComplex.HasCentralScalars (E : FVProComplex.{u, v, w} p R S) (n : ℕ) : Prop :=
  ∀ {i : ℕ} (ω : E.P n i) (a : TruncatedWittVector p n S),
    Eq.mp (congrArg (E.P n) (by omega : 0 + i = i)) (E.mul ω (E.scalar n a)) = a • ω

/-- The differential of the scalar map preserves natural multiples. This is
the linearity step needed when the Verschiebung-power formula contributes
coefficients such as `p^(r-1)`. -/
theorem FVProComplex.d_scalar_nsmul (E : FVProComplex.{u, v, w} p R S)
    (n k : ℕ) (x : TruncatedWittVector p n S) :
  E.d (E.scalar n (k • x)) = k • E.d (E.scalar n x) := by
  induction k with
  | zero =>
      have hzero : E.scalar n (0 : TruncatedWittVector p n S) = 0 := by
        rw [FVProComplex.scalar_eq_smul_one]
        exact zero_smul _ _
      rw [zero_smul, hzero, E.d_zero]
      simp
  | succ k ih =>
      rw [show (k + 1 : ℕ) • x = k • x + x by rw [succ_nsmul],
        E.scalar_add, E.d_add,
        show (k + 1 : ℕ) • E.d (E.scalar n x) =
          k • E.d (E.scalar n x) + E.d (E.scalar n x) by rw [succ_nsmul], ih]

/-- The level-`p` differential identity is preserved by Verschiebung.
This is the `V`-closure step in the general PD identity: the two-step
truncated-Witt power formula contributes `p^(p-1)`, while `Vd` contributes
one factor of `p`; the remaining `p^(p-2)` moves across the product by
additivity and `scalar_mul'`. -/
def FVProComplex.PDOnVPower (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x : TruncatedWittVector p n S) : Prop :=
  E.d (E.V (E.scalar n (x ^ p))) =
    E.mul (E.V (E.scalar n (x ^ (p - 1))))
      (E.d (E.V (E.scalar n x)))

/-- The composite `d ∘ V ∘ scalar` is additive on truncated Witt vectors.
Bundling it as a hom lets the binomial expansion in Lemma 5.4 pass through
all three additive maps without repeated manual sum inductions. -/
def FVProComplex.dVScalarAddHom
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    TruncatedWittVector p n S →+ E.P (n + 1) 1 where
  toFun x := E.d (E.V (E.scalar n x))
  map_zero' := by
    rw [FVProComplex.scalar_eq_smul_one, zero_smul,
      FVProComplex.V_zero, FVProComplex.d_zero]
  map_add' x y := by
    rw [FVProComplex.scalar_add, E.V_add, E.d_add]

/-- The binomial theorem transported through `d ∘ V ∘ scalar`. -/
theorem FVProComplex.dVScalarAddHom_add_pow
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) (k : ℕ) :
    E.d (E.V (E.scalar n ((x + y) ^ k))) =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m) •
          E.d (E.V (E.scalar n (x ^ m * y ^ (k - m)))) := by
  change (E.dVScalarAddHom n) ((x + y) ^ k) = _
  rw [add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show x ^ m * y ^ (k - m) * (Nat.choose k m : TruncatedWittVector p n S) =
      (Nat.choose k m) • (x ^ m * y ^ (k - m)) by
        rw [mul_comm, ← nsmul_eq_mul]]
  rw [map_nsmul]
  rfl

/-- The degree-zero composite `V ∘ scalar` is additive; this is the other
factor in the product-side binomial expansion of Lemma 5.4. -/
def FVProComplex.VScalarAddHom
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    TruncatedWittVector p n S →+ E.P (n + 1) 0 where
  toFun x := E.V (E.scalar n x)
  map_zero' := by
    rw [FVProComplex.scalar_eq_smul_one, zero_smul,
      FVProComplex.V_zero]
  map_add' x y := by
    rw [FVProComplex.scalar_add, E.V_add]

/-- Binomial expansion transported through `V ∘ scalar`. -/
theorem FVProComplex.VScalarAddHom_add_pow
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) (k : ℕ) :
    E.V (E.scalar n ((x + y) ^ k)) =
      ∑ m ∈ Finset.range (k + 1),
        (Nat.choose k m) •
          E.V (E.scalar n (x ^ m * y ^ (k - m))) := by
  change (E.VScalarAddHom n) ((x + y) ^ k) = _
  rw [add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show x ^ m * y ^ (k - m) * (Nat.choose k m : TruncatedWittVector p n S) =
      (Nat.choose k m) • (x ^ m * y ^ (k - m)) by
        rw [mul_comm, ← nsmul_eq_mul]]
  rw [map_nsmul]
  rfl

/-- Multiplication distributes over a finite sum in the first homogeneous
factor. This keeps the binomial product expansion independent of the
dependent degree casts used by the target complex. -/
theorem FVProComplex.mul_sum_left
    (E : FVProComplex.{u, v, w} p R S) {n i j : ℕ}
    (s : Finset α) (f : α → E.P n i) (z : E.P n j) :
    E.mul (∑ a ∈ s, f a) z = ∑ a ∈ s, E.mul (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FVProComplex.mul_zero_left]
  | @insert a s ha ih => simp [ha, E.add_mul, ih]

/-- Multiplication distributes over a finite sum in the second homogeneous
factor. -/
theorem FVProComplex.mul_sum_right
    (E : FVProComplex.{u, v, w} p R S) {n i j : ℕ}
    (z : E.P n i) (s : Finset α) (f : α → E.P n j) :
    E.mul z (∑ a ∈ s, f a) = ∑ a ∈ s, E.mul z (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FVProComplex.mul_zero_right]
  | @insert a s ha ih => simp [ha, E.mul_add, ih]

/-- The natural-number action can be moved through multiplication in either
homogeneous factor. These are the coefficient steps used with the finite
binomial expansions. -/
theorem FVProComplex.mul_nsmul_left
    (E : FVProComplex.{u, v, w} p R S) {n i j : ℕ}
    (k : ℕ) (x : E.P n i) (y : E.P n j) :
    E.mul (k • x) y = k • E.mul x y := by
  induction k with
  | zero => simp [FVProComplex.mul_zero_left]
  | succ k ih => rw [succ_nsmul, E.add_mul, ih, succ_nsmul]

theorem FVProComplex.mul_nsmul_right
    (E : FVProComplex.{u, v, w} p R S) {n i j : ℕ}
    (x : E.P n i) (k : ℕ) (y : E.P n j) :
    E.mul x (k • y) = k • E.mul x y := by
  induction k with
  | zero => simp [FVProComplex.mul_zero_right]
  | succ k ih => rw [succ_nsmul, E.mul_add, ih, succ_nsmul]

/-- Split a finite range into its first term and the shifted remainder. -/
theorem sum_range_head_shift {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), f i) =
      f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_range_succ', add_comm]

/-- Split a finite range into its initial range and last term. -/
theorem sum_range_last_term {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), f i) =
      (∑ i ∈ Finset.range n, f i) + f n := by
  rw [Finset.sum_range_succ]

/-- Put the last term of one range and the first term of another range outside
the interior sums. This is the endpoint arrangement needed for the two pure
terms `hQx` and `hQy`. -/
theorem sum_range_two_endpoint_terms {M : Type*} [AddCommMonoid M]
    (f g : ℕ → M) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), f i) +
        ∑ i ∈ Finset.range (n + 1), g i =
      (f n + g 0) +
        ((∑ i ∈ Finset.range n, f i) +
          ∑ i ∈ Finset.range n, g (i + 1)) := by
  rw [sum_range_last_term, sum_range_head_shift]
  ac_rfl

/-- Split `range (p+1)` into its zero term, strict interior, and final term. -/
theorem sum_range_zero_interior_last {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (p : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range (p + 1), f i) =
      f 0 + (∑ i ∈ Finset.range (p - 1), f (i + 1)) + f p := by
  have hpeq : p = (p - 1) + 1 := by omega
  rw [sum_range_last_term, hpeq, sum_range_head_shift]
  simp [Nat.sub_add_cancel hp]

set_option maxHeartbeats 1000000 in
/-- Product-side binomial expansion in the proof of Lemma 5.4.  This expands
`V((x+y)^(p-1)) · d(V(x+y))` into the two finite families that the mixed-term
reindexing lemma matches. -/
theorem FVProComplex.binomialProduct_dV
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    E.mul (i := 0) (j := 1)
        (E.V (E.scalar n ((x + y) ^ (p - 1))))
        (E.d (E.V (E.scalar n (x + y)))) =
      (∑ r ∈ Finset.range ((p - 1) + 1), Nat.choose (p - 1) r •
        E.mul (i := 0) (j := 1)
          (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
          (E.d (E.V (E.scalar n x)))) +
      ∑ r ∈ Finset.range ((p - 1) + 1), Nat.choose (p - 1) r •
        E.mul (i := 0) (j := 1)
          (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
          (E.d (E.V (E.scalar n y))) := by
  have hV := E.VScalarAddHom_add_pow n x y (p - 1)
  have hd : E.d (E.V (E.scalar n (x + y))) =
      E.d (E.V (E.scalar n x)) + E.d (E.V (E.scalar n y)) := by
    rw [FVProComplex.scalar_add, E.V_add, E.d_add]
  rw [hV, hd, E.mul_add,
    FVProComplex.mul_sum_left, FVProComplex.mul_sum_left]
  simp_rw [FVProComplex.mul_nsmul_left]

set_option maxHeartbeats 1000000 in
/-- The product-side binomial expansion with its two pure endpoint terms
separated from the mixed interior terms. -/
theorem FVProComplex.binomialProduct_dV_endpoints
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    E.mul (i := 0) (j := 1)
        (E.V (E.scalar n ((x + y) ^ (p - 1))))
        (E.d (E.V (E.scalar n (x + y)))) =
      (E.mul (i := 0) (j := 1)
          (E.V (E.scalar n (x ^ (p - 1))))
          (E.d (E.V (E.scalar n x))) +
        E.mul (i := 0) (j := 1)
          (E.V (E.scalar n (y ^ (p - 1))))
          (E.d (E.V (E.scalar n y)))) +
      ((∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) r •
          E.mul (i := 0) (j := 1)
            (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
            (E.d (E.V (E.scalar n x)))) +
        ∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) (r + 1) •
          E.mul (i := 0) (j := 1)
            (E.V (E.scalar n (x ^ (r + 1) * y ^ (p - 1 - (r + 1)))))
            (E.d (E.V (E.scalar n y)))) := by
  let f : ℕ → E.P (n + 1) (0 + 1) := fun r =>
    Nat.choose (p - 1) r •
      E.mul (i := 0) (j := 1)
        (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
        (E.d (E.V (E.scalar n x)))
  let g : ℕ → E.P (n + 1) (0 + 1) := fun r =>
    Nat.choose (p - 1) r •
      E.mul (i := 0) (j := 1)
        (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
        (E.d (E.V (E.scalar n y)))
  have hends := sum_range_two_endpoint_terms f g (p - 1)
  have hfend : f (p - 1) = E.mul (i := 0) (j := 1)
      (E.V (E.scalar n (x ^ (p - 1))))
      (E.d (E.V (E.scalar n x))) := by
    simp [f, Nat.sub_self, pow_zero, mul_one]
  have hgzero : g 0 = E.mul (i := 0) (j := 1)
      (E.V (E.scalar n (y ^ (p - 1))))
      (E.d (E.V (E.scalar n y))) := by
    simp [g, pow_zero, one_mul]
  calc
    _ = (∑ r ∈ Finset.range ((p - 1) + 1), f r) +
          ∑ r ∈ Finset.range ((p - 1) + 1), g r := by
            simpa only [f, g] using E.binomialProduct_dV n x y
    _ = (f (p - 1) + g 0) +
          ((∑ r ∈ Finset.range (p - 1), f r) +
            ∑ r ∈ Finset.range (p - 1), g (r + 1)) := hends
    _ = _ := by
      rw [hfend, hgzero]

/-- The base case of Lemma 5.4's level-`p` identity, supplied by the
Teichmüller calculation in the core F--V lemmas. -/
theorem FVProComplex.pdOnVPower_teich
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ) (a : S) :
    E.PDOnVPower n (WittVector.truncate (p := p) n
      (WittVector.teichmuller p a)) := by
  simpa only [FVProComplex.PDOnVPower] using
    (FVProComplex.pd_condition_p_teich (p := p) E n a)

theorem FVProComplex.pdOnVPower_truncV
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x : TruncatedWittVector p n S)
    (hQ : E.PDOnVPower n x) :
    E.PDOnVPower (n + 1) (TruncatedWittVector.truncVerschiebung n x) := by
  unfold FVProComplex.PDOnVPower at hQ ⊢
  rw [E.V_scalar, E.V_scalar, E.V_scalar]
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : Nat.Prime p)
  have hpowP := TruncatedWittVector.truncVerschiebung_twice_pow
    (p := p) (R := S) n x p (by omega)
  have hpowPm1 := TruncatedWittVector.truncVerschiebung_twice_pow
    (p := p) (R := S) n x (p - 1) (by omega)
  rw [hpowP, E.d_scalar_nsmul]
  rw [hpowPm1, E.scalar_mul']
  have hQ' := hQ
  simp only [E.V_scalar] at hQ'
  have hVQ := congrArg E.V hQ'
  have hF : E.d (E.scalar (n + 1)
      (TruncatedWittVector.truncVerschiebung n x)) =
      E.F (E.d (E.V (E.scalar (n + 1)
        (TruncatedWittVector.truncVerschiebung n x)))) :=
    (E.FdV (E.scalar (n + 1)
      (TruncatedWittVector.truncVerschiebung n x))).symm
  rw [hF] at hVQ
  rw [E.proj] at hVQ
  simp only [E.V_scalar] at hVQ
  have hExp : p - 1 - 1 = p - 2 := by omega
  rw [hExp]
  have hVd := FVProComplex.Vd p E (n + 1) 0
    (E.scalar (n + 1) (TruncatedWittVector.truncVerschiebung n (x ^ p)))
  rw [FVProComplex.nsmul_eq_smul_cast p E p
    (E.d (E.V (E.scalar (n + 1)
      (TruncatedWittVector.truncVerschiebung n (x ^ p)))))] at hVd
  have hpSub : p - 1 = (p - 2) + 1 := by omega
  have hcoeff : p ^ (p - 1) = p ^ (p - 2) * p := by
    rw [hpSub, pow_succ]
  have hVd' := hVd
  simp only [E.V_scalar] at hVd'
  rw [hcoeff, mul_nsmul]
  rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]
  rw [← hVd', hVQ]
  let a : TruncatedWittVector p (n + 1 + 1) S :=
    TruncatedWittVector.truncVerschiebung (n + 1)
      (TruncatedWittVector.truncVerschiebung n (x ^ (p - 1)))
  let b : E.P (n + 1 + 1) 1 :=
    E.d (E.scalar (n + 1 + 1)
      (TruncatedWittVector.truncVerschiebung (n + 1)
        (TruncatedWittVector.truncVerschiebung n x)))
  have hmulNsmul (k : ℕ) :
      k • E.mul (E.scalar (n + 1 + 1) a) b =
        E.mul (E.scalar (n + 1 + 1) (k • a)) b := by
    induction k with
    | zero =>
        have hs0 : E.scalar (n + 1 + 1)
            (0 : TruncatedWittVector p (n + 1 + 1) S) = 0 := by
          rw [FVProComplex.scalar_eq_smul_one]
          exact zero_smul _ _
        have hm0 : E.mul (0 : E.P (n + 1 + 1) 0) b = 0 := by
          apply FVProComplex.eq_self_add_self
          simpa using E.add_mul (0 : E.P (n + 1 + 1) 0) 0 b
        simp [hs0, hm0]
    | succ k ih =>
        calc
          (k + 1) • E.mul (E.scalar (n + 1 + 1) a) b =
              k • E.mul (E.scalar (n + 1 + 1) a) b +
                E.mul (E.scalar (n + 1 + 1) a) b := by rw [succ_nsmul]
          _ = E.mul (E.scalar (n + 1 + 1) (k • a)) b +
                E.mul (E.scalar (n + 1 + 1) a) b := by rw [ih]
          _ = E.mul (E.scalar (n + 1 + 1) ((k + 1) • a)) b := by
                rw [show (k + 1 : ℕ) • a = k • a + a by rw [succ_nsmul],
                  FVProComplex.scalar_add, E.add_mul]
  change (p ^ (p - 2) : ℕ) • E.mul (E.scalar (n + 1 + 1) a) b =
    ((p ^ (p - 2) : ℕ) • a) • b
  calc
    _ = E.mul (E.scalar (n + 1 + 1) ((p ^ (p - 2) : ℕ) • a)) b :=
      hmulNsmul _
    _ = _ := E.scalar_mul' _ _

/-- Product rule after applying `V ∘ d` to degree-zero scalar elements.
This is the local differential identity used in the additivity step of
Lemma 5.4; centrality moves the first Leibniz term into the order required
by the projection formula. -/
theorem FVProComplex.V_d_scalar_mul
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x y : TruncatedWittVector p n S) :
    E.V (E.d (E.scalar n (x * y))) =
      E.mul (E.V (E.scalar n x)) (E.d (E.V (E.scalar n y))) +
        E.mul (E.V (E.scalar n y)) (E.d (E.V (E.scalar n x))) := by
  have hLeib := E.d_mul (n := n) (i := 0) (j := 0)
    (E.scalar n x) (E.scalar n y)
  have hLeib' :
      E.d (E.scalar n (x * y)) =
        E.mul (E.d (E.scalar n x)) (E.scalar n y) +
          E.mul (E.scalar n x) (E.d (E.scalar n y)) := by
    rw [← E.scalar_mul]
    simpa [FVProComplex.cast_succ_add_zero, pow_zero] using hLeib
  have hcentral :
      E.mul (E.d (E.scalar n x)) (E.scalar n y) =
        E.mul (E.scalar n y) (E.d (E.scalar n x)) := by
    have hc := hCent (i := 1) (E.d (E.scalar n x)) y
    simpa [E.scalar_mul'] using hc
  calc
    E.V (E.d (E.scalar n (x * y))) =
        E.V (E.mul (E.d (E.scalar n x)) (E.scalar n y) +
          E.mul (E.scalar n x) (E.d (E.scalar n y))) := by
      rw [hLeib']
    _ = E.V (E.mul (E.scalar n y) (E.d (E.scalar n x))) +
          E.V (E.mul (E.scalar n x) (E.d (E.scalar n y))) := by
      rw [E.V_add, hcentral]
    _ = E.mul (E.V (E.scalar n y)) (E.d (E.V (E.scalar n x))) +
          E.mul (E.V (E.scalar n x)) (E.d (E.V (E.scalar n y))) := by
      rw [FVProComplex.V_mul_d, FVProComplex.V_mul_d]
    _ = _ := add_comm _ _

/-- The ordinary power rule for the differential of scalar elements. This
is a small reusable ingredient in the additive case of Lemma 5.4. -/
theorem FVProComplex.d_scalar_pow (E : FVProComplex.{u, v, w} p R S)
    (n : ℕ) (hCent : E.HasCentralScalars n)
    (x : TruncatedWittVector p n S) (k : ℕ) :
    E.d (E.scalar n (x ^ k)) =
      (k : TruncatedWittVector p n S) •
        (x ^ (k - 1) • E.d (E.scalar n x)) := by
  induction k with
  | zero =>
      rw [pow_zero, E.scalar_one, FVProComplex.d_one]
      simp
  | succ k ih =>
      rw [pow_succ, ← E.scalar_mul]
      have hLeib := E.d_mul (n := n) (i := 0) (j := 0)
        (E.scalar n (x ^ k)) (E.scalar n x)
      have hLeib' :
          E.d (E.mul (E.scalar n (x ^ k)) (E.scalar n x)) =
            E.mul (E.d (E.scalar n (x ^ k))) (E.scalar n x) +
              E.mul (E.scalar n (x ^ k)) (E.d (E.scalar n x)) := by
        simpa [FVProComplex.cast_succ_add_zero, pow_zero] using hLeib
      have hcentral := hCent (i := 1) (E.d (E.scalar n (x ^ k))) x
      have hcentral' :
          E.mul (E.d (E.scalar n (x ^ k))) (E.scalar n x) =
            x • E.d (E.scalar n (x ^ k)) := by
        simpa using hcentral
      rw [hLeib', hcentral', E.scalar_mul']
      rw [ih]
      rw [smul_smul]
      have hcoeff :
          x * ((k : TruncatedWittVector p n S) * x ^ (k - 1)) + x ^ k =
            x ^ k * ((k : TruncatedWittVector p n S) + 1) := by
        by_cases hk : k = 0
        · subst k
          simp
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
          have hx : x * x ^ (k - 1) = x ^ k := by
            calc
              x * x ^ (k - 1) = x ^ (k - 1) * x := mul_comm _ _
              _ = x ^ ((k - 1) + 1) := (pow_succ x (k - 1)).symm
              _ = x ^ k := by rw [Nat.sub_add_cancel hk1]
          calc
            x * ((k : TruncatedWittVector p n S) * x ^ (k - 1)) + x ^ k =
                (k : TruncatedWittVector p n S) *
                  (x * x ^ (k - 1)) + x ^ k := by ring
            _ = (k : TruncatedWittVector p n S) * x ^ k + x ^ k := by rw [hx]
            _ = x ^ k * ((k : TruncatedWittVector p n S) + 1) := by ring
      have hcoeff' :
          x * (k : TruncatedWittVector p n S) * x ^ (k - 1) + x ^ k =
            ((k : TruncatedWittVector p n S) + 1) * x ^ k := by
        calc
          x * (k : TruncatedWittVector p n S) * x ^ (k - 1) + x ^ k =
              x * ((k : TruncatedWittVector p n S) * x ^ (k - 1)) + x ^ k := by ring
          _ = x ^ k * ((k : TruncatedWittVector p n S) + 1) := hcoeff
          _ = ((k : TruncatedWittVector p n S) + 1) * x ^ k := by ring
      calc
        _ = (x * (k : TruncatedWittVector p n S) * x ^ (k - 1) + x ^ k) •
            E.d (E.scalar n x) := by
          rw [smul_smul, ← add_smul]
        _ = (((k : TruncatedWittVector p n S) + 1) * x ^ k) •
            E.d (E.scalar n x) :=
          congrArg (fun z : TruncatedWittVector p n S =>
            z • E.d (E.scalar n x)) hcoeff'
        _ = _ := by rw [Nat.cast_succ, Nat.succ_sub_one, smul_smul]

/-- Applying `V` to the scalar power rule turns it into the corresponding
Leibniz coefficient times `d(V([x]))`. This is the one-variable summand
formula needed to expand the two-variable binomial identity in Lemma 5.4. -/
theorem FVProComplex.V_d_scalar_pow
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x : TruncatedWittVector p n S) (k : ℕ) :
    E.V (E.d (E.scalar n (x ^ k))) =
      k • E.mul (E.V (E.scalar n (x ^ (k - 1))))
        (E.d (E.V (E.scalar n x))) := by
  have hpow := E.d_scalar_pow n hCent x k
  rw [FVProComplex.nsmul_eq_smul_cast p E k] at hpow
  rw [← E.scalar_mul'] at hpow
  calc
    E.V (E.d (E.scalar n (x ^ k))) =
        E.V (k • E.mul (E.scalar n (x ^ (k - 1)))
          (E.d (E.scalar n x))) := congrArg E.V hpow
    _ = k • E.V (E.mul (E.scalar n (x ^ (k - 1)))
          (E.d (E.scalar n x))) := FVProComplex.V_nsmul p E k _
    _ = k • (E.mul (E.V (E.scalar n (x ^ (k - 1))))
          (E.d (E.V (E.scalar n x)))) := by
      rw [FVProComplex.V_mul_d]

/-- The two-variable monomial form of the additivity calculation in
Lemma 5.4. It is the termwise identity later summed with binomial
coefficients. -/
theorem FVProComplex.V_d_scalar_mul_pow
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x y : TruncatedWittVector p n S) (i j : ℕ) :
    E.V (E.d (E.scalar n (x ^ i * y ^ j))) =
      i • E.mul (E.V (E.scalar n (x ^ (i - 1) * y ^ j)))
        (E.d (E.V (E.scalar n x))) +
      j • E.mul (E.V (E.scalar n (x ^ i * y ^ (j - 1))))
        (E.d (E.V (E.scalar n y))) := by
  have hLeib := E.d_mul (n := n) (i := 0) (j := 0)
    (E.scalar n (x ^ i)) (E.scalar n (y ^ j))
  have hLeib' :
      E.d (E.scalar n (x ^ i * y ^ j)) =
        E.mul (E.d (E.scalar n (x ^ i))) (E.scalar n (y ^ j)) +
          E.mul (E.scalar n (x ^ i)) (E.d (E.scalar n (y ^ j))) := by
    rw [← E.scalar_mul]
    simpa [FVProComplex.cast_succ_add_zero, pow_zero] using hLeib
  have hc : E.mul (E.d (E.scalar n (x ^ i))) (E.scalar n (y ^ j)) =
      y ^ j • E.d (E.scalar n (x ^ i)) := by
    simpa using hCent (i := 1) (E.d (E.scalar n (x ^ i))) (y ^ j)
  have hderiv := hLeib'
  rw [hc, E.scalar_mul', E.d_scalar_pow n hCent x i,
    E.d_scalar_pow n hCent y j] at hderiv
  simp only [smul_smul] at hderiv
  have hcoeff₁ :
      y ^ j * ((i : TruncatedWittVector p n S) * x ^ (i - 1)) =
        (i : TruncatedWittVector p n S) * (x ^ (i - 1) * y ^ j) := by ring
  have hcoeff₂ :
      x ^ i * ((j : TruncatedWittVector p n S) * y ^ (j - 1)) =
        (j : TruncatedWittVector p n S) * (x ^ i * y ^ (j - 1)) := by ring
  rw [hcoeff₁, hcoeff₂] at hderiv
  have hterm (k : ℕ) (c : TruncatedWittVector p n S) (z : E.P n 1) :
      ((k : TruncatedWittVector p n S) * c) • z =
        k • E.mul (E.scalar n c) z := by
    rw [← smul_smul, FVProComplex.nsmul_eq_smul_cast p E k,
      ← E.scalar_mul']
  have hderivV := congrArg E.V hderiv
  rw [hterm, hterm, E.V_add, FVProComplex.V_nsmul, FVProComplex.V_nsmul,
    FVProComplex.V_mul_d, FVProComplex.V_mul_d] at hderivV
  exact hderivV

/-- The binomial coefficient in the mixed term of `(x+y)^p`, after
extracting its factor `p`, times the exponent is the adjacent coefficient
from `(x+y)^(p-1)`. This is the coefficient match used to reindex the
additivity identity. -/
theorem choose_p_div_p_mul (i : ℕ) (hi : 1 ≤ i) (hip : i < p) :
    (Nat.choose p i / p) * i = Nat.choose (p - 1) (i - 1) := by
  have hp := (Fact.out : Nat.Prime p)
  have hdvd : p ∣ Nat.choose p i :=
    Nat.Prime.dvd_choose_self hp (by omega) hip
  have hdiv : p * (Nat.choose p i / p) = Nat.choose p i :=
    Nat.mul_div_cancel' hdvd
  have hchoose := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
  have hmain : p * Nat.choose (p - 1) (i - 1) =
      Nat.choose p i * i := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.sub_add_cancel hi] using hchoose
  have hcancel : Nat.choose (p - 1) (i - 1) =
      (Nat.choose p i / p) * i := by
    apply Nat.mul_left_cancel hp.pos
    calc
      p * Nat.choose (p - 1) (i - 1) = Nat.choose p i * i := hmain
      _ = p * ((Nat.choose p i / p) * i) := by
        calc
          Nat.choose p i * i =
              (p * (Nat.choose p i / p)) * i :=
            congrArg (fun z : ℕ => z * i) hdiv.symm
          _ = p * ((Nat.choose p i / p) * i) := by ac_rfl
  exact hcancel.symm

/-- Extract the prime factor from an interior binomial coefficient at the
level of a natural-number action on any additive monoid. -/
theorem choose_p_nsmul_factor {M : Type*} [AddCommMonoid M]
    (i : ℕ) (hi : 1 ≤ i) (hip : i < p) (z : M) :
    Nat.choose p i • z = (Nat.choose p i / p) • (p • z) := by
  have hp := (Fact.out : Nat.Prime p)
  have hdvd : p ∣ Nat.choose p i :=
    Nat.Prime.dvd_choose_self hp (by omega) hip
  have hfactor : Nat.choose p i = (Nat.choose p i / p) * p := by
    calc
      Nat.choose p i = p * (Nat.choose p i / p) := (Nat.mul_div_cancel' hdvd).symm
      _ = (Nat.choose p i / p) * p := Nat.mul_comm _ _
  calc
    Nat.choose p i • z = ((Nat.choose p i / p) * p) • z :=
      congrArg (fun k : ℕ => k • z) hfactor
    _ = (Nat.choose p i / p) • (p • z) := by
      rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]

/-- Reindex the two families of differentiated interior terms in the
binomial additivity calculation of Lemma 5.4.  The hypothesis is precisely
the Leibniz expansion for the mixed monomial of total degree `p`; this lemma
performs only the finite coefficient arithmetic and does not assume the
desired `PDOnVPower` identity is additive. -/
theorem binomialCrossSum {M : Type*} [AddCommMonoid M]
    (A B D : ℕ → M) (hD : ∀ r ∈ Finset.range (p - 1),
      D (r + 1) = (r + 1) • A r + (p - (r + 1)) • B (r + 1)) :
    (∑ r ∈ Finset.range (p - 1),
        (Nat.choose p (r + 1) / p) • D (r + 1)) =
      (∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) r • A r) +
        ∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) (r + 1) • B (r + 1) := by
  have hiBounds (r : ℕ) (hr : r ∈ Finset.range (p - 1)) :
      1 ≤ r + 1 ∧ r + 1 < p := by
    simp only [Finset.mem_range] at hr
    omega
  have hcoeffA (r : ℕ) (hr : r ∈ Finset.range (p - 1)) :
      (Nat.choose p (r + 1) / p) * (r + 1) = Nat.choose (p - 1) r := by
    rcases hiBounds r hr with ⟨hi, hip⟩
    simpa using choose_p_div_p_mul (p := p) (r + 1) hi hip
  have hcoeffB (r : ℕ) (hr : r ∈ Finset.range (p - 1)) :
      (Nat.choose p (r + 1) / p) * (p - (r + 1)) =
        Nat.choose (p - 1) (r + 1) := by
    rcases hiBounds r hr with ⟨hi, hip⟩
    have hi' : r + 1 ≤ p - 1 := by omega
    have hsymm : Nat.choose p (p - (r + 1)) = Nat.choose p (r + 1) :=
      Nat.choose_symm (by omega)
    have hj : 1 ≤ p - (r + 1) := by omega
    have hjp : p - (r + 1) < p := by omega
    have h := choose_p_div_p_mul (p := p) (p - (r + 1)) hj hjp
    have hidx : p - (r + 1) - 1 = (p - 1) - (r + 1) := by omega
    have hsymm' :
        Nat.choose (p - 1) ((p - 1) - (r + 1)) = Nat.choose (p - 1) (r + 1) :=
      Nat.choose_symm (by omega : r + 1 ≤ p - 1)
    rw [hsymm, hidx, hsymm'] at h
    exact h
  have hcross :
      (∑ r ∈ Finset.range (p - 1),
          (Nat.choose p (r + 1) / p) • D (r + 1)) =
        (∑ r ∈ Finset.range (p - 1),
            ((Nat.choose p (r + 1) / p) * (r + 1)) • A r) +
          ∑ r ∈ Finset.range (p - 1),
            ((Nat.choose p (r + 1) / p) * (p - (r + 1))) • B (r + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hD r hr, smul_add, ← mul_nsmul, ← mul_nsmul]
    congr 1 <;> simp [Nat.mul_comm]
  calc
    _ = _ := hcross
    _ = _ := by
      congr 1
      · apply Finset.sum_congr rfl
        intro r hr
        exact congrArg (fun c : ℕ => c • A r) (hcoeffA r hr)
      · apply Finset.sum_congr rfl
        intro r hr
        exact congrArg (fun c : ℕ => c • B (r + 1)) (hcoeffB r hr)

set_option maxHeartbeats 2000000 in
/-- The typed mixed-term form of the additivity identity (5.1) for a
degree-zero F--V pro-complex.  `D` is `V(d(x^i y^(p-i)))`; the two-variable
Leibniz rule identifies it with the two derivative families, and
`binomialCrossSum` performs the finite coefficient reindexing.  This lemma
is only the interior sum: endpoint terms and the outer `p`-divisibility
rewrite are deliberately left to the full `PDOnVPower` addition theorem. -/
theorem FVProComplex.V_d_scalar_add_cross_sum
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x y : TruncatedWittVector p n S) :
    (∑ r ∈ Finset.range (p - 1),
      (Nat.choose p (r + 1) / p) •
        E.V (E.d (E.scalar n (x ^ (r + 1) * y ^ (p - (r + 1)))))) =
      (∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) r •
        E.mul (i := 0) (j := 1) (E.V (E.scalar n (x ^ r * y ^ (p - 1 - r))))
          (E.d (E.V (E.scalar n x)))) +
      ∑ r ∈ Finset.range (p - 1), Nat.choose (p - 1) (r + 1) •
        E.mul (i := 0) (j := 1)
          (E.V (E.scalar n (x ^ (r + 1) * y ^ (p - 1 - (r + 1)))))
          (E.d (E.V (E.scalar n y))) := by
  let A : ℕ → E.P (n + 1) (0 + 1) := fun r =>
    E.mul (i := 0) (j := 1)
      (E.V (i := 0) (E.scalar n (x ^ r * y ^ (p - 1 - r))))
      (E.d (E.V (E.scalar n x)))
  let B : ℕ → E.P (n + 1) (0 + 1) := fun r =>
    E.mul (i := 0) (j := 1)
      (E.V (i := 0) (E.scalar n (x ^ r * y ^ (p - 1 - r))))
      (E.d (E.V (E.scalar n y)))
  let D : ℕ → E.P (n + 1) (0 + 1) := fun r =>
    E.V (E.d (E.scalar n (x ^ r * y ^ (p - r))))
  have hD (r : ℕ) (hr : r ∈ Finset.range (p - 1)) :
      D (r + 1) = (r + 1) • A r + (p - (r + 1)) • B (r + 1) := by
    have hi : r + 1 - 1 = r := by omega
    have hj : p - (r + 1) = p - 1 - r := by omega
    have hjsimp : p - 1 - r - 1 = p - 1 - (r + 1) := by omega
    have hraw := E.V_d_scalar_mul_pow n hCent x y (r + 1) (p - (r + 1))
    rw [hi, hj, hjsimp] at hraw
    simpa only [A, B, D, hi, hj, hjsimp] using hraw
  simpa only [A, B, D] using
    (binomialCrossSum (p := p) (A := A) (B := B) (D := D) hD)

set_option maxHeartbeats 2000000 in
/-- Expand `d(V((x+y)^p))` into its two pure terms and the normalized
interior terms `choose(p,i)/p · V(d(x^i y^(p-i)))`. The only division occurs
in the natural-number binomial coefficient, never in the target complex. -/
theorem FVProComplex.dVScalarAddHom_add_pow_p
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    E.d (E.V (E.scalar n ((x + y) ^ p))) =
      (E.d (E.V (E.scalar n (y ^ p))) +
        ∑ r ∈ Finset.range (p - 1),
          (Nat.choose p (r + 1) / p) •
            E.V (E.d (E.scalar n
              (x ^ (r + 1) * y ^ (p - (r + 1)))))) +
        E.d (E.V (E.scalar n (x ^ p))) := by
  let F : ℕ → E.P (n + 1) (0 + 1) := fun i =>
    Nat.choose p i •
      E.d (E.V (E.scalar n (x ^ i * y ^ (p - i))))
  have hp : 1 ≤ p := (Fact.out : Nat.Prime p).pos
  have hbin := E.dVScalarAddHom_add_pow n x y p
  have hsplit := sum_range_zero_interior_last F p hp
  rw [hsplit] at hbin
  have hzero : F 0 = E.d (E.V (E.scalar n (y ^ p))) := by
    simp [F, pow_zero, one_mul]
  have hlast : F p = E.d (E.V (E.scalar n (x ^ p))) := by
    simp [F, Nat.sub_self, pow_zero, mul_one]
  have hinterior :
      (∑ r ∈ Finset.range (p - 1), F (r + 1)) =
        ∑ r ∈ Finset.range (p - 1),
          (Nat.choose p (r + 1) / p) •
            E.V (E.d (E.scalar n
              (x ^ (r + 1) * y ^ (p - (r + 1))))) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r < p - 1 := Finset.mem_range.mp hr
    have hi : 1 ≤ r + 1 := by omega
    have hip : r + 1 < p := by omega
    have hfactor := choose_p_nsmul_factor (p := p) (r + 1) hi hip
      (E.d (E.V (E.scalar n
        (x ^ (r + 1) * y ^ (p - (r + 1))))))
    have hvd := FVProComplex.Vd p E n 0
      (E.scalar n (x ^ (r + 1) * y ^ (p - (r + 1))))
    rw [FVProComplex.nsmul_eq_smul_cast p E p
      (E.d (E.V (E.scalar n
        (x ^ (r + 1) * y ^ (p - (r + 1))))))] at hvd
    change Nat.choose p (r + 1) •
        E.d (E.V (E.scalar n
          (x ^ (r + 1) * y ^ (p - (r + 1))))) =
      (Nat.choose p (r + 1) / p) •
        (p • E.d (E.V (E.scalar n
          (x ^ (r + 1) * y ^ (p - (r + 1)))))) at hfactor
    rw [← hvd] at hfactor
    simpa only [F] using hfactor
  rw [hzero, hinterior, hlast] at hbin
  exact hbin

set_option maxHeartbeats 2000000 in
/-- The level-`p` identity is closed under addition. The left side is
expanded by the differential of the binomial formula, the right side by the
product binomial formula, and `V_d_scalar_add_cross_sum` identifies their
interior terms. No additivity of the desired identity is assumed. -/
theorem FVProComplex.pdOnVPower_add
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x y : TruncatedWittVector p n S)
    (hx : E.PDOnVPower n x) (hy : E.PDOnVPower n y) :
    E.PDOnVPower n (x + y) := by
  unfold FVProComplex.PDOnVPower at hx hy ⊢
  rw [E.dVScalarAddHom_add_pow_p]
  rw [E.binomialProduct_dV_endpoints]
  rw [← hy, ← hx]
  rw [E.V_d_scalar_add_cross_sum n hCent x y]
  ac_rfl

set_option maxHeartbeats 2000000 in
/-- Under centrality at each level, the level-`p` identity holds for every
truncated Witt vector. Induct on the Witt length using the explicit
Teichmüller-plus-shift decomposition; the successor step uses only the
Teichmüller base case, Verschiebung closure, and the addition lemma above. -/
theorem FVProComplex.pdOnVPower_all
    (E : FVProComplex.{u, v, w} p R S)
    (hCent : ∀ n, E.HasCentralScalars n) :
    ∀ n (x : TruncatedWittVector p n S), E.PDOnVPower n x := by
  intro n
  induction n with
  | zero =>
      intro x
      have hx : x = 0 := Subsingleton.elim _ _
      subst x
      unfold FVProComplex.PDOnVPower
      have hp : p ≠ 0 := by have := (Fact.out : Nat.Prime p).pos; omega
      have hpm1 : p - 1 ≠ 0 := by
        have hp2 := Nat.Prime.two_le (Fact.out : Nat.Prime p)
        omega
      have hpow : (0 : TruncatedWittVector p 0 S) ^ p = 0 := zero_pow hp
      have hpowm1 : (0 : TruncatedWittVector p 0 S) ^ (p - 1) = 0 :=
        zero_pow hpm1
      rw [hpow, hpowm1]
      have hs : E.scalar 0 (0 : TruncatedWittVector p 0 S) = 0 := by
        rw [FVProComplex.scalar_eq_smul_one]
        exact zero_smul _ _
      simp only [hs, FVProComplex.V_zero, FVProComplex.d_zero,
        FVProComplex.mul_zero_left]
  | succ n ih =>
      intro x
      rw [DRWWittVector.truncated_teich_vers_decomp n x]
      apply E.pdOnVPower_add (n + 1) (hCent (n + 1))
      · exact E.pdOnVPower_teich (n + 1) (x.out.coeff 0)
      · exact E.pdOnVPower_truncV n
          (WittVector.truncate n (DRWWittVector.wittShift x.out))
          (ih (WittVector.truncate n (DRWWittVector.wittShift x.out)))

/-- PD-Leibniz on the truncated Verschiebung ideal: `d ∘ scalar` is a PD-derivation
candidate. Packaged as a hypothesis until proved from the Witt PD structure
and the DGA laws (or promoted to an `FVProComplex` field). -/
def FVProComplex.IsPDOnVerschiebung (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)] : Prop :=
  letI γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
  ∀ (b : truncVerschiebungIdeal (p := p) (S := S) n hZ) (k : ℕ),
    E.d (E.scalar n (γ.gamma (k + 1) b : TruncatedWittVector p n S)) =
        (γ.gamma k b : TruncatedWittVector p n S) •
        E.d (E.scalar n (b : TruncatedWittVector p n S))

/-- The differential of an element of the Verschiebung ideal has square zero
in every PD-differential target.  This is the characteristic-two-safe
consequence of the `k = 1` divided-power differential identity: apply `d`
to `d(γ₂(b)) = b · d(b)` and use `d² = 0` and Leibniz. -/
theorem FVProComplex.d_scalar_verschiebung_sq
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hPD : E.IsPDOnVerschiebung n hZ)
    (b : truncVerschiebungIdeal (p := p) (S := S) n hZ) :
    E.mul (E.d (E.scalar n (b : TruncatedWittVector p n S)))
      (E.d (E.scalar n (b : TruncatedWittVector p n S))) = 0 := by
  let γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
  let bv : TruncatedWittVector p n S := b
  let db := E.d (E.scalar n bv)
  have hPD2 : E.d (E.scalar n (γ.gamma 2 b : TruncatedWittVector p n S)) =
      bv • db := by
    have h := hPD b 1
    simpa [γ, bv, db, γ.gamma_one] using h
  have hleft : E.d (E.d (E.scalar n
      (γ.gamma 2 b : TruncatedWittVector p n S))) = 0 :=
    E.d_sq (E.scalar n (γ.gamma 2 b : TruncatedWittVector p n S))
  have hright : E.d (bv • db) = E.mul db db := by
    rw [← E.scalar_mul' bv db]
    have h := E.d_mul (n := n) (i := 0) (j := 1)
      (E.scalar n bv) db
    have hdb : E.d db = 0 := E.d_sq (E.scalar n bv)
    simpa [db, hdb, cast_succ_add_zero, pow_zero,
      FVProComplex.mul_zero_right] using h
  have hzero := congrArg E.d hPD2
  rw [hleft, hright] at hzero
  exact hzero.symm

/-- Every scalar differential is the Frobenius image of a differential of a
Verschiebung-ideal element one level higher.  The PD-square lemma above and
Frobenius multiplicativity therefore imply square-zero for `d(scalar x)` at
the original level, including at `p = 2`. -/
theorem FVProComplex.d_scalar_sq_of_PD
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)]
    (hPD : E.IsPDOnVerschiebung (n + 1) hZ)
    (x : TruncatedWittVector p n S) :
    E.mul (E.d (E.scalar n x)) (E.d (E.scalar n x)) = 0 := by
  let vx := DRWWittVector.truncVerschiebung n x
  have hvx_mem : vx ∈ truncVerschiebungIdeal (p := p) (S := S) (n + 1) hZ := by
    rw [truncVerschiebungIdeal_mem]
    refine ⟨WittVector.verschiebung x.out, ?_, rfl⟩
    exact ⟨x.out, rfl⟩
  let b : truncVerschiebungIdeal (p := p) (S := S) (n + 1) hZ := ⟨vx, hvx_mem⟩
  have hwsq : E.mul (E.d (E.scalar (n + 1) (b : TruncatedWittVector p (n + 1) S)))
      (E.d (E.scalar (n + 1) (b : TruncatedWittVector p (n + 1) S))) = 0 :=
    E.d_scalar_verschiebung_sq (n + 1) hZ hPD b
  have hV : E.V (E.scalar n x) = E.scalar (n + 1) vx := E.V_scalar x
  have hF : E.F (E.d (E.V (E.scalar n x))) = E.d (E.scalar n x) :=
    E.FdV (E.scalar n x)
  have hwsq' : E.mul (E.d (E.V (E.scalar n x)))
      (E.d (E.V (E.scalar n x))) = 0 := by
    simpa [b, vx, hV] using hwsq
  calc
    E.mul (E.d (E.scalar n x)) (E.d (E.scalar n x)) =
        E.mul (E.F (E.d (E.V (E.scalar n x))))
          (E.F (E.d (E.V (E.scalar n x)))) := by rw [hF]
    _ = E.F (E.mul (E.d (E.V (E.scalar n x)))
          (E.d (E.V (E.scalar n x)))) := (E.F_mul _ _).symm
    _ = 0 := by rw [hwsq']; exact FVProComplex.F_zero p E

/-! ## The admissible target interface for Theorem 5.6

The legacy `FVProComplex` record predates the relative/PD target laws used by
the universal property.  They cannot be silently inferred from its fields:
in particular, `d_scalar_p` is weaker than relative closedness and
`scalar_mul'` only gives scalar multiplication on the left.  The following
bundle records exactly the additional structure used by the quotient-based
factor construction.  Keeping it separate is intentional: it preserves the
old record and makes every later universal-arrow theorem state its actual
target category explicitly.
-/

structure FVProComplex.RelativeDRWTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Prop where
  relative : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsRelativeOverWitt n
  central : ∀ n, E.HasCentralScalars n
  pd : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsPDOnVerschiebung n hZ
  alternating : ∀ n, HasAlternatingMulDegreeOne (E.levelOf n)

/-- The quotient factorization's minimal object contract, using the canonical
functorial Witt algebra and the laws extracted from the DGA-over-`Wₙ(R)` part
of Definition 5.1. This is intentionally weaker than recording every
graded-commutativity law of a DGA. The precise implication from the paper's
DGA convention (especially its degree-one alternation convention) is part of
the category audit; do not use this name alone as evidence of equivalence.
The PD law is absent because it is Lemma 5.4 and is derived below. -/
structure FVProComplex.RelativeDRWPaperTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Prop where
  relative : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsRelativeOverWitt n
  central : ∀ n, E.HasCentralScalars n
  alternating : ∀ n, HasAlternatingMulDegreeOne (E.levelOf n)

/-- Exact paper-level object laws needed by the quotient construction. -/
structure FVProComplex.RelativeDRWPaperObject
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Prop where
  relative : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsRelativeOverWitt n
  graded_comm : ∀ n {i j : ℕ} (x : E.P n i) (y : E.P n j),
    E.mul x y =
      Eq.mp (congrArg (E.P n) (Nat.add_comm i j))
        (((-1 : ℤ) ^ (i * j)) • E.mul y x)
  /-- Strict graded commutativity: elements of odd degree square to zero.
  This is stronger than `graded_comm` only when `p = 2`. -/
  odd_sq : ∀ n {i : ℕ}, Odd i → ∀ x : E.P n i, E.mul x x = 0

/-- Degree zero is central by the signed interchange law. -/
theorem FVProComplex.RelativeDRWPaperObject.centralScalars
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWPaperObject E hZ) (n : ℕ) :
    E.HasCentralScalars n := by
  intro i ω a
  have h := T.graded_comm n ω (E.scalar n a)
  have h' := congrArg
    (Eq.mp (congrArg (E.P n) (by omega : 0 + i = i))) h
  simpa [pow_zero, E.scalar_mul'] using h'

/-- The `(1,1)` graded interchange case gives the skew law required by the
image-relative exterior lift. -/
theorem FVProComplex.RelativeDRWPaperObject.hasSkewMul1
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWPaperObject E hZ) (n : ℕ) :
    HasSkewMulDegreeOne (E.levelOf n) := by
  constructor
  intro x y
  change E.mul x y = -E.mul y x
  simpa using T.graded_comm n x y

/-- Canonical-instance version of the source-side admissibility laws.  This
keeps the functorial Witt algebra fixed, rather than quantifying over every
possible algebra structure on the same underlying truncated Witt rings. -/
structure FVProComplex.RelativeDRWCanonicalTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Prop where
  relative : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsRelativeOverWitt n
  central : ∀ n, E.HasCentralScalars n
  pd : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsPDOnVerschiebung n hZ
  alternating : ∀ n, HasAlternatingMulDegreeOne (E.levelOf n)

/-- PD-differentials with the fixed universe-polymorphic functorial Witt
algebra used by the intended target category. -/
abbrev canonicalTargetPDDifferential (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :=
  @PDDifferential (TruncatedWittVector p n S) _
    (TruncatedWittVector p n R) _
    (canonicalWittAlgebraUV (p := p) (R := R) (S := S) n)
    (truncVerschiebungIdeal (p := p) (S := S) n hZ)
    (truncVerschiebungIdealPD (p := p) (S := S) n hZ)

/-!
The explicit algebra-instance term above is deliberately not used as a
mathematical axiom: the project already has the canonical truncated Witt
algebra construction.  This convenience theorem exposes the derived ordered
alternation needed by the exterior lift at each level.
-/

theorem FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (n : ℕ) :
    HasAlternatingMulOrdered (E.levelOf n) := by
  letI : HasAlternatingMulDegreeOne (E.levelOf n) := T.alternating n
  exact LevelDGA.instHasAlternatingMulOrdered (E.levelOf n)

/-! ## The derivation `d ∘ scalar` -/

section rawFactorDerivationSection

variable {E : FVProComplex.{u, v, w} p R S} {n : ℕ}
variable [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]

/-- `W_n(R)`-module structure on `E.P n 1` via restriction of scalars along
`algebraMap W_n(R) W_n(S)`. -/
noncomputable instance rawFactorModuleA (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)] :
    Module (TruncatedWittVector p n R) (E.P n 1) :=
  RestrictScalars.module (TruncatedWittVector p n R) (TruncatedWittVector p n S) (E.P n 1)

noncomputable instance rawFactorIsScalarTower (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)] :
    IsScalarTower (TruncatedWittVector p n R) (TruncatedWittVector p n S) (E.P n 1) :=
  RestrictScalars.isScalarTower (TruncatedWittVector p n R) (TruncatedWittVector p n S) (E.P n 1)

/-- Underlying additive map `W_n(S) → E.P n 1`. -/
def rawFactorDerivToFun (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    TruncatedWittVector p n S → E.P n 1 :=
  fun x => E.d (E.scalar n x)

theorem rawFactorDerivToFun_add (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (x y : TruncatedWittVector p n S) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n (x + y) =
      rawFactorDerivToFun (p := p) (R := R) (S := S) E n x +
        rawFactorDerivToFun (p := p) (R := R) (S := S) E n y := by
  simp only [rawFactorDerivToFun, FVProComplex.scalar_add, E.d_add]

theorem rawFactorDerivToFun_one (E : FVProComplex.{u, v, w} p R S) (n : ℕ) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n 1 = 0 := by
  simp only [rawFactorDerivToFun, E.scalar_one, FVProComplex.d_one]

theorem rawFactorDerivToFun_leibniz (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hCent : E.HasCentralScalars n)
    (x y : TruncatedWittVector p n S) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n (x * y) =
      x • rawFactorDerivToFun (p := p) (R := R) (S := S) E n y +
        y • rawFactorDerivToFun (p := p) (R := R) (S := S) E n x := by
  simp only [rawFactorDerivToFun]
  have hmul := (E.scalar_mul n x y).symm
  have hLeib := E.d_mul (n := n) (i := 0) (j := 0) (E.scalar n x) (E.scalar n y)
  have hcast :
      Eq.mp (congrArg (E.P n) (by omega : (0 + 1) + 0 = (0 + 0) + 1))
        (E.mul (E.scalar n x) (E.d (E.scalar n y))) =
      E.mul (E.scalar n x) (E.d (E.scalar n y)) := by
    simp
  have hRight :
      Eq.mp (congrArg (E.P n) (by omega : 0 + 1 = 1))
        (E.mul (E.d (E.scalar n x)) (E.scalar n y)) =
      y • E.d (E.scalar n x) :=
    hCent (E.d (E.scalar n x)) y
  have hLeft :
      E.mul (E.scalar n x) (E.d (E.scalar n y)) =
        x • E.d (E.scalar n y) :=
    E.scalar_mul' (n := n) (i := 1) x (E.d (E.scalar n y))
  -- assemble
  calc
    E.d (E.scalar n (x * y))
        = E.d (E.mul (E.scalar n x) (E.scalar n y)) := by rw [hmul]
    _ = E.mul (E.d (E.scalar n x)) (E.scalar n y) +
          Eq.mp (congrArg (E.P n) (by omega : (0 + 1) + 0 = (0 + 0) + 1))
            (((-1 : ℤ) ^ (0 : ℕ) : ℤ) •
              E.mul (E.scalar n x) (E.d (E.scalar n y))) := hLeib
    _ = E.mul (E.d (E.scalar n x)) (E.scalar n y) +
          E.mul (E.scalar n x) (E.d (E.scalar n y)) := by
            simp only [pow_zero, one_zsmul, hcast]
    _ = y • E.d (E.scalar n x) + x • E.d (E.scalar n y) := by
            have hR' :
                E.mul (E.d (E.scalar n x)) (E.scalar n y) =
                  y • E.d (E.scalar n x) := by
              simpa using hRight
            rw [hR', hLeft]
    _ = x • E.d (E.scalar n y) + y • E.d (E.scalar n x) := add_comm _ _

theorem rawFactorDerivToFun_nsmul (E : FVProComplex.{u, v, w} p R S)
    (n k : ℕ) (x : TruncatedWittVector p n S) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n (k • x) =
      k • rawFactorDerivToFun (p := p) (R := R) (S := S) E n x := by
  exact E.d_scalar_nsmul n k x

theorem rawFactorDerivToFun_natCast (E : FVProComplex.{u, v, w} p R S)
    (n m : ℕ) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n
        (m : TruncatedWittVector p n S) = 0 := by
  have hm : (m : TruncatedWittVector p n S) = m • 1 := by simp
  rw [hm, rawFactorDerivToFun_nsmul]
  simp [rawFactorDerivToFun_one]

theorem rawFactorDerivToFun_unit_inv (E : FVProComplex.{u, v, w} p R S)
    (n : ℕ) (hCent : E.HasCentralScalars n)
    (u : (TruncatedWittVector p n S)ˣ)
    (hu : rawFactorDerivToFun (p := p) (R := R) (S := S) E n (u : _) = 0) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n (↑u⁻¹) = 0 := by
  have hmul : (u : TruncatedWittVector p n S) * ↑u⁻¹ = 1 := by
    exact Units.mul_inv u
  have hLeib := rawFactorDerivToFun_leibniz (p := p) (R := R) (S := S)
    E n hCent (u : TruncatedWittVector p n S) (↑u⁻¹)
  rw [hmul, rawFactorDerivToFun_one, hu] at hLeib
  have hzero : (u : TruncatedWittVector p n S) •
      rawFactorDerivToFun (p := p) (R := R) (S := S) E n (↑u⁻¹) = 0 := by
    simpa using hLeib.symm
  have hcancel := congrArg
    (fun z : E.P n 1 => (↑u⁻¹ : TruncatedWittVector p n S) • z) hzero
  have hinvmul : (↑u⁻¹ : TruncatedWittVector p n S) * (u : _) = 1 := by
    exact Units.inv_mul u
  simpa [smul_smul, hinvmul] using hcancel

theorem rawFactorDerivToFun_smul_algebraMap (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (r : TruncatedWittVector p n R) (x : TruncatedWittVector p n S) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n (algebraMap _ _ r * x) =
      algebraMap (TruncatedWittVector p n R) (TruncatedWittVector p n S) r •
        rawFactorDerivToFun (p := p) (R := R) (S := S) E n x := by
  have hL := rawFactorDerivToFun_leibniz (p := p) (R := R) (S := S) E n hCent
    (algebraMap _ _ r) x
  have h0 : rawFactorDerivToFun (p := p) (R := R) (S := S) E n (algebraMap _ _ r) = 0 :=
    hRel r
  rw [hL, h0, smul_zero, add_zero]

/-- The Mathlib `Derivation` `W_n(S)/W_n(R) → E.P n 1` given by `d ∘ scalar`. -/
noncomputable def rawFactorDerivation (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n) :
    Derivation (TruncatedWittVector p n R) (TruncatedWittVector p n S) (E.P n 1) where
  toFun := rawFactorDerivToFun (p := p) (R := R) (S := S) E n
  map_add' := rawFactorDerivToFun_add (p := p) (R := R) (S := S) E n
  map_smul' := fun r x => by
    -- Goal: D (r • x) = r • D x.
    rw [Algebra.smul_def]
    have h := rawFactorDerivToFun_smul_algebraMap
      (p := p) (R := R) (S := S) E n hRel hCent r x
    -- Bridge RestrictScalars: algebraMap r •_B m = r •_A m.
    rwa [IsScalarTower.algebraMap_smul] at h
  map_one_eq_zero' := rawFactorDerivToFun_one (p := p) (R := R) (S := S) E n
  leibniz' := fun x y =>
    rawFactorDerivToFun_leibniz (p := p) (R := R) (S := S) E n hCent x y

/-- The `PDDerivation` inducing the degree-1 component of `rawFactor`. -/
noncomputable def rawFactorPDDerivation (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ) :
    PDDerivation (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (E.P n 1) where
  toDerivation := rawFactorDerivation (p := p) (R := R) (S := S) E n hRel hCent
  pd := hPD

end rawFactorDerivationSection

/-- Lemma 4.5 reduces the all-divided-powers law to the single level-`p`
identity. This adapter applies that proved criterion to `d ∘ scalar`;
the remaining mathematical work is to establish `hLevel` from the
Frobenius/Verschiebung formulas. -/
theorem FVProComplex.isPDOnVerschiebung_of_level_p
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hA : ∀ m, Nat.Coprime p m →
      IsUnit (m : TruncatedWittVector p n R))
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hLevel :
      letI γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
      ∀ b : truncVerschiebungIdeal (p := p) (S := S) n hZ,
        rawFactorDerivToFun (p := p) (R := R) (S := S) E n
            (γ.gamma p b : TruncatedWittVector p n S) =
          (γ.gamma (p - 1) b : TruncatedWittVector p n S) •
            rawFactorDerivToFun (p := p) (R := R) (S := S) E n
              (b : TruncatedWittVector p n S)) :
    E.IsPDOnVerschiebung n hZ := by
  letI γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
  let D := rawFactorDerivation (p := p) (R := R) (S := S) E n hRel hCent
  have hAll : ∀ (b : truncVerschiebungIdeal (p := p) (S := S) n hZ)
      (k : ℕ),
        D (γ.gamma (k + 1) b : TruncatedWittVector p n S) =
          (γ.gamma k b : TruncatedWittVector p n S) • D (b : TruncatedWittVector p n S) :=
    (of_level_p (p := p)
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S) (γ := γ) (M := E.P n 1)
      hA D).mp hLevel
  intro b k
  change D.toFun (γ.gamma (k + 1) b : TruncatedWittVector p n S) =
    (γ.gamma k b : TruncatedWittVector p n S) •
      D.toFun (b : TruncatedWittVector p n S)
  exact hAll b k

/-- At the prime index, the two adjacent coefficients in the closed-form
Verschiebung divided powers agree: `cW(p-1) = cW(p-2)`. This is the scalar
coefficient match needed when translating the level-`p` identity to the
canonical PD relation. -/
theorem cW_prime_prev_eq {S : Type*} [CommRing S]
    (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S)) :
    cW p hZ (p - 1) = cW p hZ (p - 2) := by
  have hp := (Fact.out : Nat.Prime p)
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have i0 : p - 2 + 1 = p - 1 := by omega
  have i1 : p - 1 + 1 = p := by omega
  have hv0 : vFact p (p - 2) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    exact not_dvd_factorial_of_lt hp (by omega)
  have hp1v : padicValNat p 1 = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.Prime.not_dvd_one hp)
  have hv1 : vFact p (p - 1) = 1 := by
    unfold vFact
    rw [i1]
    have h := padicValNat_factorial_mul (p := p) 1
    simpa [hp1v] using h
  have hm0 : mfree p (p - 2) = Nat.factorial (p - 1) := by
    unfold mfree
    rw [hv0, i0]
    simp
  have hm1 : mfree p (p - 1) = Nat.factorial (p - 1) := by
    unfold mfree
    rw [hv1, i1]
    have hfact : Nat.factorial p = p * Nat.factorial (p - 1) := by
      calc
        Nat.factorial p = Nat.factorial ((p - 1) + 1) := by rw [i1]
        _ = ((p - 1) + 1) * Nat.factorial (p - 1) := Nat.factorial_succ _
        _ = p * Nat.factorial (p - 1) := by rw [Nat.sub_add_cancel hp1]
    rw [hfact]
    simp [hp.ne_zero]
  have hu : unitW p hZ (p - 1) = unitW p hZ (p - 2) := by
    apply Units.ext
    rw [unitW_val, unitW_val, hm1, hm0]
  unfold cW
  rw [hv1, hv0, hu]
  have hexp : p - 1 - 1 = p - 2 := by omega
  rw [hexp]
  simp

/-- Closed form for a truncated divided power on a canonical Verschiebung
element: `γ_r(Vx) = cW(r-1) · V(x^r)`. This is the form needed to apply
the arbitrary-Witt level-`p` identity to elements of the PD ideal. -/
theorem truncGammaVerschiebung_truncV
    {S : Type*} [CommRing S]
    (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S))
    (k : ℕ) (x : TruncatedWittVector p k S) (r : ℕ) (hr : 0 < r) :
    truncGammaVerschiebung (n := k + 1) (hZ := hZ) r
        ⟨TruncatedWittVector.truncVerschiebung k x, by
          rw [truncVerschiebungIdeal_mem]
          exact ⟨WittVector.verschiebung x.out, ⟨⟨x.out, rfl⟩, rfl⟩⟩⟩ =
      WittVector.truncate (k + 1) (cW p hZ (r - 1)) *
        TruncatedWittVector.truncVerschiebung k (x ^ r) := by
  let b : truncVerschiebungIdeal (p := p) (S := S) (k + 1) hZ :=
    ⟨TruncatedWittVector.truncVerschiebung k x, by
      rw [truncVerschiebungIdeal_mem]
      exact ⟨WittVector.verschiebung x.out, ⟨⟨x.out, rfl⟩, rfl⟩⟩⟩
  let b' : verschiebungIdeal p S :=
    ⟨WittVector.verschiebung x.out, ⟨x.out, rfl⟩⟩
  have hrep : WittVector.truncate (k + 1) (truncRep b).val =
      WittVector.truncate (k + 1) b'.val := by
    rw [truncRep_spec']
    rfl
  have hout : (x ^ r).out = WittVector.init k (x.out ^ r) := by
    change (WittVector.truncateFun k (x.out ^ r)).out = _
    exact WittVector.out_truncateFun _
  have hVpow : TruncatedWittVector.truncVerschiebung k (x ^ r) =
      WittVector.truncate (k + 1) (WittVector.verschiebung (x.out ^ r)) := by
    unfold TruncatedWittVector.truncVerschiebung
    rw [hout, DRWWittVector.truncV_init_arg]
  unfold truncGammaVerschiebung
  rw [gammaVerschiebung_truncate_eq hrep]
  rw [gammaVerschiebung]
  simp only [dite_eq_right (by omega : r ≠ 0)]
  rw [rep_verschiebung, map_mul, hVpow]

/-- The canonical coefficient `cW` is constant for `d ∘ scalar`.
Its numerator is a natural scalar, and its denominator is the truncation of
the Witt unit `mfree`; a derivation kills both natural scalars and inverses of
units it kills. -/
theorem rawFactorDerivToFun_trunc_cW (E : FVProComplex.{u, v, w} p R S)
    (n : ℕ) (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S))
    (hCent : E.HasCentralScalars n) (r : ℕ) :
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n
      (WittVector.truncate n (cW p hZ r)) = 0 := by
  let B := TruncatedWittVector p n S
  let f : WittVector p S →+* B := WittVector.truncate n
  let u : Bˣ := Units.map f (unitW p hZ r)
  have huval : (u : B) = WittVector.truncate n (mfree p r : WittVector p S) := by
    simp [u, f, unitW_val]
  have hu : rawFactorDerivToFun (p := p) (R := R) (S := S) E n (u : B) = 0 := by
    rw [huval]
    exact rawFactorDerivToFun_natCast (p := p) (R := R) (S := S) E n (mfree p r)
  have hinv := rawFactorDerivToFun_unit_inv (p := p) (R := R) (S := S)
    E n hCent u hu
  have hcoeff : WittVector.truncate n (cW p hZ r) =
      (p ^ (r - vFact p r) : ℕ) • (↑u⁻¹ : B) := by
    rw [cW, map_nsmul]
    congr 1
  rw [hcoeff, rawFactorDerivToFun_nsmul]
  simp [hinv]

/-- The level-`p` PD identity for a canonical truncated Verschiebung
generator, reducing it to the all-Witt power identity. -/
theorem rawFactorDerivToFun_level_p_truncV (E : FVProComplex.{u, v, w} p R S)
    (k : ℕ) (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S))
    (hCent : ∀ n, E.HasCentralScalars n)
    (x : TruncatedWittVector p k S) :
    let n := k + 1
    letI γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
    let b : truncVerschiebungIdeal (p := p) (S := S) n hZ :=
      ⟨TruncatedWittVector.truncVerschiebung k x, by
        rw [truncVerschiebungIdeal_mem]
        exact ⟨WittVector.verschiebung x.out, ⟨⟨x.out, rfl⟩, rfl⟩⟩⟩
    rawFactorDerivToFun (p := p) (R := R) (S := S) E n
        (γ.gamma p b : TruncatedWittVector p n S) =
      (γ.gamma (p - 1) b : TruncatedWittVector p n S) •
        rawFactorDerivToFun (p := p) (R := R) (S := S) E n
          (b : TruncatedWittVector p n S) := by
  dsimp only
  let n := k + 1
  letI γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ
  let b : truncVerschiebungIdeal (p := p) (S := S) n hZ :=
    ⟨TruncatedWittVector.truncVerschiebung k x, by
      rw [truncVerschiebungIdeal_mem]
      exact ⟨WittVector.verschiebung x.out, ⟨⟨x.out, rfl⟩, rfl⟩⟩⟩
  have hp1 : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp0 : 0 < p - 1 := by
    have hp2 := Nat.Prime.two_le (Fact.out : Nat.Prime p)
    omega
  have hγp : (γ.gamma p b : TruncatedWittVector p n S) =
      WittVector.truncate n (cW p hZ (p - 1)) *
        TruncatedWittVector.truncVerschiebung k (x ^ p) := by
    change truncGammaVerschiebung (n := n) (hZ := hZ) p b = _
    exact truncGammaVerschiebung_truncV hZ k x p hp1
  have hγprev : (γ.gamma (p - 1) b : TruncatedWittVector p n S) =
      WittVector.truncate n (cW p hZ (p - 2)) *
        TruncatedWittVector.truncVerschiebung k (x ^ (p - 1)) := by
    change truncGammaVerschiebung (n := n) (hZ := hZ) (p - 1) b = _
    exact truncGammaVerschiebung_truncV hZ k x (p - 1) hp0
  have hcoeff : WittVector.truncate n (cW p hZ (p - 1)) =
      WittVector.truncate n (cW p hZ (p - 2)) :=
    congrArg (WittVector.truncate n) (cW_prime_prev_eq hZ)
  have hDcoeff := rawFactorDerivToFun_trunc_cW E n hZ (hCent n) (p - 1)
  have hDprod := rawFactorDerivToFun_leibniz (p := p) (R := R) (S := S)
    E n (hCent n) (WittVector.truncate n (cW p hZ (p - 1)))
      (TruncatedWittVector.truncVerschiebung k (x ^ p))
  have hpow := E.pdOnVPower_all hCent k x
  rw [hγp, hγprev]
  rw [hDprod, hDcoeff, smul_zero, add_zero]
  simp only [rawFactorDerivToFun]
  rw [← E.V_scalar, ← E.V_scalar]
  have hpow' : E.d (E.V (E.scalar k (x ^ p))) =
      TruncatedWittVector.truncVerschiebung k (x ^ (p - 1)) •
        E.d (E.V (E.scalar k x)) := by
    calc
      E.d (E.V (E.scalar k (x ^ p))) =
          E.mul (E.V (E.scalar k (x ^ (p - 1))))
            (E.d (E.V (E.scalar k x))) := hpow
      _ = E.mul (E.scalar n (TruncatedWittVector.truncVerschiebung k
            (x ^ (p - 1)))) (E.d (E.V (E.scalar k x))) := by
          rw [E.V_scalar]
      _ = TruncatedWittVector.truncVerschiebung k (x ^ (p - 1)) •
            E.d (E.V (E.scalar k x)) := E.scalar_mul' _ _
  rw [hpow']
  rw [hcoeff]
  simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]

/-- Every element of the truncated Verschiebung ideal at a successor length
is a canonical truncated `V` of a shorter Witt vector. The subtype equality
transports the divided powers, so the generator calculation applies without
choosing or cancelling representatives in the target module. -/
theorem rawFactorDerivToFun_level_p (E : FVProComplex.{u, v, w} p R S)
    (k : ℕ) (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S))
    (hCent : ∀ n, E.HasCentralScalars n)
    (b : truncVerschiebungIdeal (p := p) (S := S) (k + 1) hZ) :
    letI γ := truncVerschiebungIdealPD (p := p) (S := S) (k + 1) hZ
    rawFactorDerivToFun (p := p) (R := R) (S := S) E (k + 1)
        (γ.gamma p b : TruncatedWittVector p (k + 1) S) =
      (γ.gamma (p - 1) b : TruncatedWittVector p (k + 1) S) •
        rawFactorDerivToFun (p := p) (R := R) (S := S) E (k + 1)
          (b : TruncatedWittVector p (k + 1) S) := by
  letI γ := truncVerschiebungIdealPD (p := p) (S := S) (k + 1) hZ
  let ξ := rep p (truncRep b)
  let x : TruncatedWittVector p k S := WittVector.truncate k ξ
  let bc : truncVerschiebungIdeal (p := p) (S := S) (k + 1) hZ :=
    ⟨TruncatedWittVector.truncVerschiebung k x, by
      rw [truncVerschiebungIdeal_mem]
      exact ⟨WittVector.verschiebung x.out, ⟨⟨x.out, rfl⟩, rfl⟩⟩⟩
  have hout : x.out = WittVector.init k ξ := by
    change (WittVector.truncateFun k ξ).out = _
    exact WittVector.out_truncateFun _
  have hval : (bc : TruncatedWittVector p (k + 1) S) =
      (b : TruncatedWittVector p (k + 1) S) := by
    change TruncatedWittVector.truncVerschiebung k x = b.val
    unfold TruncatedWittVector.truncVerschiebung
    rw [hout, DRWWittVector.truncV_init_arg, verschiebung_rep]
    exact truncRep_spec' b
  have hb : b = bc := Subtype.ext hval.symm
  rw [hb]
  exact rawFactorDerivToFun_level_p_truncV E k hZ hCent x

/-- Natural integers prime to `p` remain units after truncating the Witt ring. -/
theorem truncatedWitt_natCast_isUnit (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (n m : ℕ)
    (hm : Nat.Coprime p m) :
    IsUnit (m : TruncatedWittVector p n R) := by
  have hu : IsUnit (m : WittVector p R) :=
    natCast_isUnit (p := p) (A := R) m (hR m hm)
  simpa using IsUnit.map (WittVector.truncate n) hu

/-- The general PD compatibility law (Lemma 5.4) follows from relative
closedness and centrality of degree-zero Witt scalars. The power identity is
proved by the finite Witt-length induction above; Lemma 4.5 upgrades its
level-`p` instance to all divided powers. -/
theorem FVProComplex.isPDOnVerschiebung_of_relative_central
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m : ℕ, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n) (hCent : ∀ j, E.HasCentralScalars j) :
    E.IsPDOnVerschiebung n hZ := by
  apply E.isPDOnVerschiebung_of_level_p n hZ
    (fun m hm => truncatedWitt_natCast_isUnit (p := p) (R := R) hR n m hm)
    hRel (hCent n)
  intro b
  by_cases hn : n = 0
  · subst n
    letI γ := truncVerschiebungIdealPD (p := p) (S := S) 0 hZ
    have hb : b = 0 := Subsingleton.elim _ _
    subst b
    have hγp : γ.gamma p (0 : truncVerschiebungIdeal (p := p) (S := S) 0 hZ) = 0 :=
      Subsingleton.elim _ _
    have hγprev : γ.gamma (p - 1)
        (0 : truncVerschiebungIdeal (p := p) (S := S) 0 hZ) = 0 :=
      Subsingleton.elim _ _
    have hscalar : E.scalar 0 (0 : TruncatedWittVector p 0 S) = 0 := by
      have h : E.scalar 0 (0 : TruncatedWittVector p 0 S) =
          E.scalar 0 0 + E.scalar 0 0 := by
        simpa using (E.scalar_add 0 (0 : TruncatedWittVector p 0 S) 0).symm
      have hz := congrArg (fun z : E.P 0 0 => z + -E.scalar 0 0) h
      simpa using hz.symm
    rw [hγp, hγprev]
    unfold rawFactorDerivToFun
    change E.d (E.scalar 0 0) = 0 • E.d (E.scalar 0 0)
    rw [hscalar]
    simp [FVProComplex.d_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rawFactorDerivToFun_level_p E k hZ hCent b

/-- The faithful paper-object laws imply the PD hypothesis required by the
degree-one universal map; it is derived via Lemma 5.4, not assumed. -/
theorem FVProComplex.RelativeDRWPaperObject.pd
    (E : FVProComplex.{u, v, w} p R S)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWPaperObject E hZ) (n : ℕ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsPDOnVerschiebung n hZ := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  exact FVProComplex.isPDOnVerschiebung_of_relative_central
    E n hR hZ (T.relative n)
    (fun j => FVProComplex.RelativeDRWPaperObject.centralScalars E hZ T j)

structure FVProComplex.RelativeDRWImageTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Prop where
  relative : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsRelativeOverWitt n
  central : ∀ n, E.HasCentralScalars n
  pd : ∀ n,
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    E.IsPDOnVerschiebung n hZ
  skew : ∀ n, HasSkewMulDegreeOne (E.levelOf n)

/-- The legacy factor target supplies all fields of the image-relative target;
its explicit alternating one-form law in particular contains signed skew
interchange. -/
theorem FVProComplex.RelativeDRWTarget.toImageTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    FVProComplex.RelativeDRWImageTarget E hZ := by
  refine ⟨T.relative, T.central, T.pd, ?_⟩
  intro n
  exact ⟨(T.alternating n).mul_swap⟩

theorem FVProComplex.RelativeDRWPaperObject.toImageTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWPaperObject E hZ) :
    FVProComplex.RelativeDRWImageTarget E hZ := by
  refine ⟨T.relative, ?_, ?_, ?_⟩
  · intro n
    exact FVProComplex.RelativeDRWPaperObject.centralScalars E hZ T n
  · intro n
    exact FVProComplex.RelativeDRWPaperObject.pd E hR hZ T n
  · intro n
    exact FVProComplex.RelativeDRWPaperObject.hasSkewMul1 E hZ T n

/-- Convert paper-facing object data to the factorization interface by
deriving (rather than postulating) the general PD law of Lemma 5.4. -/
noncomputable def FVProComplex.RelativeDRWPaperTarget.toFactorTarget
    (E : FVProComplex.{u, v, w} p R S)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWPaperTarget E hZ) :
    FVProComplex.RelativeDRWTarget E hZ := by
  refine ⟨T.relative, T.central, ?_, T.alternating⟩
  intro n
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  exact FVProComplex.isPDOnVerschiebung_of_relative_central
    E n hR hZ (T.relative n) T.central

/-! ## Degree-1 component of `rawFactor` via the PD universal property -/

/-- `B`-linear map `Ω¹_{W_n(S)/W_n(R),γ} → E.P n 1` induced by `rawFactorPDDerivation`. -/
noncomputable def rawFactorDegreeOneLinear (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ) :
    PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P 1 :=
  PDDerivation.toLinearMap (TruncatedWittVector p n R)
    (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (E.P n 1)
    (rawFactorPDDerivation (p := p) (R := R) (S := S) E n hZ hRel hCent hPD)

/-- Evaluating the degree-1 linear map on the universal PD differential recovers `d ∘ scalar`. -/
theorem rawFactorDegreeOneLinear_apply (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD
        (universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x) =
      E.d (E.scalar n x) := by
  unfold rawFactorDegreeOneLinear
  erw [PDDerivation.toLinearMap_apply]
  simp [rawFactorPDDerivation, rawFactorDerivation, rawFactorDerivToFun]
  rfl

/-- Under signed degree-one interchange, the square-zero theorem for universal
scalar differentials extends by linearity to the entire PD-differential
domain of the raw degree-one map.  This is precisely the image condition
needed by `liftExteriorUnder`; it does not assert alternation of arbitrary
target one-forms. -/
theorem rawFactorDegreeOneLinear_sq
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)]
    (hPDNext : E.IsPDOnVerschiebung (n + 1) hZ)
    [HasSkewMulDegreeOne (E.levelOf n)]
    (z : PDDifferential (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) :
    (E.levelOf n).mul
      (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD z)
      (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD z) = 0 := by
  let C := E.levelOf n
  let f := rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD
  have hsq : ∀ y, C.mul (f y) (f y) = 0 := by
    intro y
    have htop : y ∈ (⊤ : Submodule (TruncatedWittVector p n S)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) := trivial
    rw [← span_universalPDDerivation] at htop
    refine Submodule.span_induction
      (p := fun y _ => C.mul (f y) (f y) = 0) ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨x, rfl⟩
      rw [rawFactorDegreeOneLinear_apply]
      exact E.d_scalar_sq_of_PD n hZ hPDNext x
    · simp [f, LevelDGA.zero_mul]
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_add, C.add_mul, C.mul_add, C.mul_add, hy₁, hy₂]
      rw [HasSkewMulDegreeOne.mul_swap (C := C) (f y₁) (f y₂)]
      simp
    · intro c y _ hy
      rw [map_smul, LevelDGA.mul_smul_left,
        LevelDGA.mul_smul_right C hCent]
      simp [hy]
  exact hsq z

/- 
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

/-! Frobenius compatibility on the exact positive-degree generators. -/

set_option maxHeartbeats 6000000 in
theorem rawFactorHom_frobenius_on_exact
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
          (rawExactWedge p (n + 1) (q + 1) hR hZ
            (fun i => g i))) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun (q + 1)
        (rawExactWedge p (n + 1) q hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  have hF : ∀ (k : ℕ) (v : Fin (k + 1) → TruncatedWittVector p (n + 1) S),
      E.F ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
          (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
            (v j))) =
      (E.levelOf n).mulOrdered (k + 1) (fun j =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n)
          (φ.map (frobUD p hR hZ (n + 1) (v j)))) := by
    intro k v
    induction k with
    | zero =>
        change E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (frobUD p hR hZ (n + 1) (v ⟨0, Nat.zero_lt_one⟩))) = _
        exact (rawFactorDegreeOneLinear_frobenius E n hR hZ T φ
          (v ⟨0, Nat.zero_lt_one⟩)).symm
    | succ k ih =>
        change E.F (E.mul
          (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
            hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
            (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
          (show E.P (n + 1) (k + 1) from
            (E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
              rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
                hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
                (frobUD p hR hZ (n + 1) (v j.succ))))) =
          E.mul
            (φ.map (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
            (show E.P n (k + 1) from
              (E.levelOf n).mulOrdered (k + 1) (fun j =>
                φ.map (frobUD p hR hZ (n + 1) (v j.succ))))
        rw [E.F_mul]
        rw [rawFactorDegreeOneLinear_frobenius E n hR hZ T φ]
        exact congrArg (fun z => E.mul
          (φ.map (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩))) z)
          (ih (fun j => v j.succ))
  rw [rawFactorHom_apply]
  change (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (q + 1))
      ((exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
        (fun i => φ.map (frobUD p hR hZ (n + 1) (g i))))) = _
  rw [rawFactorPositiveDegreeAny_comp_ιMulti]
  rw [rawFactorHom_apply]
  change E.F ((rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun i => frobUD p hR hZ (n + 1) (g i)))) = _
  rw [rawFactorPositiveDegreeAny_comp_ιMulti]
  exact hF q g

/-! The exact-generator identity extends to every positive-degree element. -/

set_option maxHeartbeats 8000000 in
theorem rawFactorHom_frobenius_positive
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P (q + 1)) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1) x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
        (q + 1) x) := by
  let B := TruncatedWittVector p (n + 1) S
  have htop : x ∈ (⊤ : Submodule B ((rawPDLevel p hR hZ (n + 1)).P (q + 1))) := trivial
  rw [← span_pdOmega_exact_eq_top] at htop
  refine Submodule.span_induction (p := fun y _ =>
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1) y) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
        (q + 1) y)) ?_ ?_ ?_ ?_ htop
  · rintro y ⟨g, rfl⟩
    exact rawFactorHom_frobenius_on_exact E n q hR hZ T φ g
  · rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_zero,
      E.F_zero]
  · intro y z _ _ hy hz
    rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_add,
      E.F_add, hy, hz]
  · intro c y _ hy
    rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_smul,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_smul,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_smul,
      E.F_smul, hy]

/-! The raw comparison map commutes with the canonical raw Frobenius. -/

set_option maxHeartbeats 10000000 in
theorem rawFactorHom_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x) := by
  cases i with
  | zero =>
      change E.scalar n (TruncatedWittVector.truncFrobenius n x) =
        E.F (E.scalar (n + 1) x)
      rw [E.F_scalar]
  | succ q =>
      exact rawFactorHom_frobenius_positive E n q hR hZ T φ x

/-! The Frobenius triangle for the stage representative map.  This is the
bridge from the raw canonical square to the first quotient's representative
Frobenius; it is deliberately stated before any second quotient factor. -/

theorem rawFactorHom_stageFraw_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ).map j x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun j x) := by
  change g.toFun j
      (D.factor.toFun j
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun j x)) = _
  rw [htriangle j]
  exact rawFactorHom_frobenius E n j hR hZ T φ x

/-! The representative Frobenius square descends through the first quotient.
The proof uses quotient-factor computation, followed by the quotient
induction theorem; no representative of the second quotient is chosen. -/

theorem rawFactorHom_overlineFactor_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ)
    (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            hR hZ D φ)).toFun j x) =
      E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun j x) := by
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI := stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData Fdata hI
  let Fraw := StageFrobeniusAlgebraData.rawCross p hR hZ Fdata
  have hFbar : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      Fbar.toFun k (I.quotientHom.toFun k y) = Fraw.toFun k y := by
    intro k y
    exact LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross_comp
      I Fraw (by
        unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
        intro i z hz
        exact hI z hz) y
  have hFraw : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      g.toFun k (Fraw.toFun k y) =
        E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun k y) := by
    intro k y
    exact rawFactorHom_stageFraw_frobenius E n hR hZ T D g htriangle φ k y
  have hHraw : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun k
          (I.quotientHom.toFun k y) =
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun k y := by
    intro k y
    exact rawFactorHom_overlineFactor_comp E n hR hZ T D g htriangle k y
  exact levelDGAHom_frobenius_triangle_of_firstQuotient E n
    (rawPDLevel p hR hZ (n + 1)) I D.level Fbar Fraw
    (rawFactorHom_overlineFactor E n hR hZ T D g htriangle) g
    (fun k y => (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
      hR hZ T).toFun k y)
    hHraw hFbar hFraw j x

/-! The actual second quotient factor for a target-side predecessor triangle. -/

noncomputable def rawFactorHom_finalFactor
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            hR hZ D φ)).toFun)
      (E.levelOf (n + 1)) := by
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI := stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData Fdata hI
  let f := rawFactorHom_overlineFactor E n hR hZ T D g htriangle
  exact levelDGAHom_projectionFormulaFactor E n
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fbar.toFun f g
    (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle)
    (rawFactorHom_overlineFactor_frobenius E n hR hZ T D g htriangle φ)

theorem rawFactorHom_finalFactor_comp
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i) :
    (rawFactorHom_finalFactor E n hR hZ T D g htriangle φ).toFun i
      ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ)
        (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun i x) =
      (rawFactorHom_overlineFactor E n hR hZ T D g htriangle).toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1)
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
    (projectionFormulaIdeal p
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
      (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ)
        (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun)
    (rawFactorHom_overlineFactor E n hR hZ T D g htriangle)
    (levelDGAHom_kills_projectionFormulaIdeal E n
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
      (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ)
        (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun
      (rawFactorHom_overlineFactor E n hR hZ T D g htriangle) g
      (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle)
      (rawFactorHom_overlineFactor_frobenius E n hR hZ T D g htriangle φ)
    i x

-/
/-- Degree-1 component of `rawFactor` on `⋀^1 Ω¹_PD` (definitionally `PDOmega 1`). -/
noncomputable def rawFactorDegreeOne (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ) :
    (⋀[TruncatedWittVector p n S]^1
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P 1 :=
  (E.levelOf n).liftExteriorOne
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD)

/-- On the `oneEquiv` generator, degree 1 agrees with `d ∘ scalar`. -/
theorem rawFactorDegreeOne_symm (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorDegreeOne (p := p) (R := R) (S := S) E n hZ hRel hCent hPD
        ((exteriorPower.oneEquiv (R := TruncatedWittVector p n S)
            (M := PDDifferential (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ))).symm
          (universalPDDerivation (TruncatedWittVector p n R)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) =
      E.d (E.scalar n x) := by
  simp [rawFactorDegreeOne, LevelDGA.liftExteriorOne_symm, rawFactorDegreeOneLinear_apply]
  rfl

/-! ## Positive-degree exterior lift

The next map is intentionally exposed before the bundled `LevelDGA.Hom`:
it is the actual all-degree linear map on the exterior-power pieces.  The
target law is an explicit argument, because the current legacy
`FVProComplex` record does not contain it.  This prevents a placeholder
positive-degree map from being mistaken for the universal factor.
-/

noncomputable def rawFactorPositiveDegree
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (hAlt : HasAlternatingMulOrdered (E.levelOf n)) (k : ℕ) :
    (⋀[TruncatedWittVector p n S]^(k + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAlt
  exact (E.levelOf n).liftExterior hCent
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD)
    (k + 1)

/-- Positive-degree raw factor using only signed interchange and the
square-zero theorem for the image of the PD degree-one map.  Unlike the
legacy lift above, it does not require every target one-form to be
alternating. -/
noncomputable def rawFactorPositiveDegreeUnder
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)]
    (hPDNext : E.IsPDOnVerschiebung (n + 1) hZ)
    [HasSkewMulDegreeOne (E.levelOf n)] (k : ℕ) :
    (⋀[TruncatedWittVector p n S]^(k + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  let C := E.levelOf n
  let f := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E n hZ hRel hCent hPD
  letI : HasAlternatingMulOrderedUnder C f :=
    C.hasAlternatingMulOrderedUnder_of_sq f
      (rawFactorDegreeOneLinear_sq E n hZ hRel hCent hPD hPDNext)
  exact C.liftExteriorUnder hCent f (k + 1)

/-- Canonical-instance wrapper of the image-relative factor, consuming only
the derived faithful-target package. -/
noncomputable def rawFactorPositiveDegree_imageTarget
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (k : ℕ) :
    (letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
     ⋀[TruncatedWittVector p n S]^(k + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[
              TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  letI : HasSkewMulDegreeOne (E.levelOf n) := T.skew n
  exact rawFactorPositiveDegreeUnder (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n) (T.pd (n + 1)) k

theorem rawFactorPositiveDegree_imageTarget_comp_ιMulti
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (k : ℕ)
    (v : Fin (k + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegree_imageTarget E n hZ T k
        (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1) v) =
      (E.levelOf n).mulOrdered (k + 1) (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n) (v i)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  let C := E.levelOf n
  let f := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n)
  letI : HasSkewMulDegreeOne C := T.skew n
  letI : HasAlternatingMulOrderedUnder C f :=
    C.hasAlternatingMulOrderedUnder_of_sq f
      (rawFactorDegreeOneLinear_sq E n hZ (T.relative n) (T.central n)
        (T.pd n) (T.pd (n + 1)))
  exact C.liftExteriorUnder_comp_ιMulti (T.central n) f (k + 1) v

noncomputable def rawFactorPositiveDegree_imageTargetAny
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (d : ℕ) :
    (letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
     ⋀[TruncatedWittVector p n S]^d
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[
              TruncatedWittVector p n S]
      (E.levelOf n).P d := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  let C := E.levelOf n
  let f := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n)
  letI : HasSkewMulDegreeOne C := T.skew n
  letI : HasAlternatingMulOrderedUnder C f :=
    C.hasAlternatingMulOrderedUnder_of_sq f
      (rawFactorDegreeOneLinear_sq E n hZ (T.relative n) (T.central n)
        (T.pd n) (T.pd (n + 1)))
  exact C.liftExteriorUnder (T.central n) f d

theorem rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (d : ℕ)
    (v : Fin d → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegree_imageTargetAny E n hZ T d
        (exteriorPower.ιMulti (TruncatedWittVector p n S) d v) =
      (E.levelOf n).mulOrdered d (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n) (v i)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  let C := E.levelOf n
  let f := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n)
  letI : HasSkewMulDegreeOne C := T.skew n
  letI : HasAlternatingMulOrderedUnder C f :=
    C.hasAlternatingMulOrderedUnder_of_sq f
      (rawFactorDegreeOneLinear_sq E n hZ (T.relative n) (T.central n)
        (T.pd n) (T.pd (n + 1)))
  exact C.liftExteriorUnder_comp_ιMulti (T.central n) f d v

theorem rawFactorPositiveDegree_imageTargetAny_cast
    {E : FVProComplex.{u, v, w} p R S} (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    {i j : ℕ} (h : i = j)
    (x : ⋀[TruncatedWittVector p n S]^i
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorPositiveDegree_imageTargetAny E n hZ T i x) =
      rawFactorPositiveDegree_imageTargetAny E n hZ T j
        (Eq.mp (congrArg (fun d =>
          (↑(⋀[TruncatedWittVector p n S]^d
            (canonicalTargetPDDifferential
              (p := p) (R := R) (S := S) n hZ) : Type _))) h) x) := by
  cases h
  rfl

theorem rawFactorPositiveDegree_imageTargetAny_mul_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (m q : ℕ)
    (v : Fin m → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ)
    (w : Fin q → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    Eq.mp (congrArg (E.levelOf n).P (by omega : m + q = q + m))
        (rawFactorPositiveDegree_imageTargetAny E n hZ T (m + q)
          (exteriorPower.ιMulti _ (m + q) (Fin.append v w))) =
      (E.levelOf n).mul
        (rawFactorPositiveDegree_imageTargetAny E n hZ T m
          (exteriorPower.ιMulti _ m v))
        (rawFactorPositiveDegree_imageTargetAny E n hZ T q
          (exteriorPower.ιMulti _ q w)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  let f : PDDifferential (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) →ₗ[
        TruncatedWittVector p n S] (E.levelOf n).P 1 :=
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)
  have hv := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti E n hZ T m v
  have hw := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti E n hZ T q w
  have hvw := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti E n hZ T
    (m + q) (Fin.append v w)
  have hmul := (E.levelOf n).mulOrdered_append m q
    (fun i => f (v i)) (fun i => f (w i))
  have happ :
      Fin.append (fun i => f (v i)) (fun i => f (w i)) =
        (fun i => f (Fin.append v w i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> clear i
    · intro i
      rw [Fin.append_left, Fin.append_left]
    · intro i
      rw [Fin.append_right, Fin.append_right]
  rw [hvw, ← happ, hmul, ← hv, ← hw]

theorem rawFactorPositiveDegree_imageTargetAny_pdOmegaMul_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (i j : ℕ)
    (v : Fin (i + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ)
    (w : Fin (j + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegree_imageTargetAny E n hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v)
          (exteriorPower.ιMulti _ (j + 1) w)) =
      (E.levelOf n).mul
        (rawFactorPositiveDegree_imageTargetAny E n hZ T
          (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
        (rawFactorPositiveDegree_imageTargetAny E n hZ T
          (j + 1) (exteriorPower.ιMulti _ (j + 1) w)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  let hsrc : (j + 1) + (i + 1) = (i + 1) + (j + 1) := by omega
  let hout : (i + 1) + (j + 1) = (j + 1) + (i + 1) := by omega
  have hs := pdOmegaMul_ιMulti
    (A := TruncatedWittVector p n R) (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) v w
  have hm := rawFactorPositiveDegree_imageTargetAny_cast (E := E) n hZ T hsrc
    (pdOmegaMul (i := i + 1) (j := j + 1)
      (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
      (exteriorPower.ιMulti _ (i + 1) v)
      (exteriorPower.ιMulti _ (j + 1) w))
  have hg := rawFactorPositiveDegree_imageTargetAny_mul_ιMulti
    E n hZ T (i + 1) (j + 1) v w
  have hm' := congrArg (fun z : (E.levelOf n).P ((i + 1) + (j + 1)) =>
      Eq.mp (congrArg (E.levelOf n).P hout) z) hm
  have hs' :
      Eq.mp (congrArg (fun d =>
        (↑(⋀[TruncatedWittVector p n S]^d
          (PDDifferential (TruncatedWittVector p n R)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) : Type _))) hsrc)
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v)
          (exteriorPower.ιMulti _ (j + 1) w)) =
      exteriorPower.ιMulti _ ((i + 1) + (j + 1)) (Fin.append v w) := by
    simpa [pdOmegaCast] using hs
  rw [hs'] at hm'
  simpa [LevelDGA.cast_cast] using hm'.trans hg

theorem rawFactorPositiveDegree_imageTargetAny_mul_left_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (i j : ℕ)
    (v : Fin (i + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ)
    (y : ⋀[TruncatedWittVector p n S]^(j + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegree_imageTargetAny E n hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v) y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegree_imageTargetAny E n hZ T
          (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
        (rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  have hy : y ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(j + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)))) := trivial
  refine Submodule.span_induction
    (p := fun z (_ : z ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := j + 1)))) =>
      rawFactorPositiveDegree_imageTargetAny E n hZ T
          ((j + 1) + (i + 1))
          (pdOmegaMul (i := i + 1) (j := j + 1)
            (TruncatedWittVector p n R) (TruncatedWittVector p n S)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
            (exteriorPower.ιMulti _ (i + 1) v) z) =
        (E.levelOf n).mul
          (rawFactorPositiveDegree_imageTargetAny E n hZ T
            (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
          (rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1) z))
    ?_ ?_ ?_ ?_ (show y ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := j + 1))) by
      rw [exteriorPower.ιMulti_span]
      exact hy)
  all_goals
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  · rintro z ⟨w, rfl⟩
    exact rawFactorPositiveDegree_imageTargetAny_pdOmegaMul_ιMulti
      E n hZ T i j v w
  · simp [pdOmegaMul_zero_right, LevelDGA.mul_zero,
      (rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1)).map_zero]
  · intro z₁ z₂ _ _ hz₁ hz₂
    rw [pdOmegaMul_add, map_add, hz₁, hz₂]
    rw [(rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1)).map_add]
    exact ((E.levelOf n).mul_add _ _ _).symm
  · intro c z _ hz
    rw [pdOmegaMul_smul_right, map_smul, hz]
    rw [(rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1)).map_smul]
    exact ((E.levelOf n).mul_smul_right (T.central n) _ _ _).symm

theorem rawFactorPositiveDegree_imageTargetAny_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (i j : ℕ)
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ))
    (y : ⋀[TruncatedWittVector p n S]^(j + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegree_imageTargetAny E n hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegree_imageTargetAny E n hZ T (i + 1) x)
        (rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  have hx : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(i + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)))) := trivial
  refine Submodule.span_induction
    (p := fun z (_ : z ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := i + 1)))) =>
      rawFactorPositiveDegree_imageTargetAny E n hZ T
          ((j + 1) + (i + 1))
          (pdOmegaMul (i := i + 1) (j := j + 1)
            (TruncatedWittVector p n R) (TruncatedWittVector p n S)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ) z y) =
        (E.levelOf n).mul
          (rawFactorPositiveDegree_imageTargetAny E n hZ T (i + 1) z)
          (rawFactorPositiveDegree_imageTargetAny E n hZ T (j + 1) y))
    ?_ ?_ ?_ ?_ (show x ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := i + 1))) by
      rw [exteriorPower.ιMulti_span]
      exact hx)
  all_goals
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  · rintro z ⟨v, rfl⟩
    exact rawFactorPositiveDegree_imageTargetAny_mul_left_ιMulti
      E n hZ T i j v y
  · simp [pdOmegaMul_zero_left, LevelDGA.zero_mul,
      (rawFactorPositiveDegree_imageTargetAny E n hZ T (i + 1)).map_zero]
  · intro z₁ z₂ _ _ hz₁ hz₂
    rw [pdOmegaMul_add_left, map_add, hz₁, hz₂]
    rw [(rawFactorPositiveDegree_imageTargetAny E n hZ T (i + 1)).map_add]
    exact ((E.levelOf n).add_mul _ _ _).symm
  · intro c z _ hz
    rw [pdOmegaMul_smul_left, map_smul, hz]
    rw [(rawFactorPositiveDegree_imageTargetAny E n hZ T (i + 1)).map_smul]
    exact ((E.levelOf n).mul_smul_left _ _ _).symm

/-! The same positive-degree map through the admissible target bundle. -/

noncomputable def rawFactorPositiveDegree_target
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (k : ℕ) :
    (letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
     ⋀[TruncatedWittVector p n S]^(k + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulDegreeOne (E.levelOf n) := T.alternating n
  let hAlt : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  exact rawFactorPositiveDegree (p := p) (R := R) (S := S) E n hZ
    (T.relative n) (T.central n) (T.pd n) hAlt k

/-- Positive-degree factor map for the canonical target category.  The
canonical algebra instance is fixed in the *type* of the PD-differential
carrier, so this map cannot silently depend on an unrelated local algebra
structure on the truncated Witt vectors. -/
noncomputable def rawFactorPositiveDegree_canonicalTarget
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWCanonicalTarget E hZ) (k : ℕ) :
    (letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
     ⋀[TruncatedWittVector p n S]^(k + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[
              TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulDegreeOne (E.levelOf n) := T.alternating n
  let hAlt : HasAlternatingMulOrdered (E.levelOf n) :=
    LevelDGA.instHasAlternatingMulOrdered (E.levelOf n)
  exact rawFactorPositiveDegree (p := p) (R := R) (S := S) E n hZ
    (T.relative n) (T.central n) (T.pd n) hAlt k

/-! Degree-uniform form of the exterior lift.  The earlier `k + 1` wrapper is
kept for the positive-degree API; this form is convenient when a product has
the source degree `m + q` without first normalizing it to a successor. -/
noncomputable def rawFactorPositiveDegreeAny
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (d : ℕ) :
    (letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
     ⋀[TruncatedWittVector p n S]^d
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ))) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P d := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulDegreeOne (E.levelOf n) := T.alternating n
  let hAlt : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  exact (E.levelOf n).liftExterior (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) d

theorem rawFactorPositiveDegreeAny_comp_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (d : ℕ) (v : Fin d → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T d
        (exteriorPower.ιMulti (TruncatedWittVector p n S) d v) =
      (E.levelOf n).mulOrdered d (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n) (v i)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  exact (E.levelOf n).liftExterior_comp_ιMulti (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) d v

theorem rawFactorPositiveDegreeAny_mul_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (m q : ℕ)
    (v : Fin m → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ)
    (w : Fin q → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    Eq.mp (congrArg (E.levelOf n).P (by omega : m + q = q + m))
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (m + q) (exteriorPower.ιMulti _ (m + q) (Fin.append v w))) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T m
          (exteriorPower.ιMulti _ m v))
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T q
          (exteriorPower.ιMulti _ q w)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  let f : PDDifferential (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) →ₗ[
        TruncatedWittVector p n S] (E.levelOf n).P 1 :=
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)
  have hv := rawFactorPositiveDegreeAny_comp_ιMulti E n hR hZ T m v
  have hw := rawFactorPositiveDegreeAny_comp_ιMulti E n hR hZ T q w
  have hvw := rawFactorPositiveDegreeAny_comp_ιMulti E n hR hZ T (m + q)
    (Fin.append v w)
  have hmul := (E.levelOf n).mulOrdered_append m q
    (fun i => f (v i)) (fun i => f (w i))
  have happ :
      Fin.append (fun i => f (v i)) (fun i => f (w i)) =
        (fun i => f (Fin.append v w i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> clear i
    · intro i
      rw [Fin.append_left, Fin.append_left]
    · intro i
      rw [Fin.append_right, Fin.append_right]
  rw [hvw, ← happ, hmul, ← hv, ← hw]

theorem rawFactorPositiveDegreeAny_cast
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ} (h : i = j)
    (x : (⋀[TruncatedWittVector p n S]^i
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ))) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T i x) =
      rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T j
        (Eq.mp (congrArg (fun d =>
          (↑(⋀[TruncatedWittVector p n S]^d
            (canonicalTargetPDDifferential
              (p := p) (R := R) (S := S) n hZ) : Type _))) h) x) := by
  cases h
  rfl

theorem rawFactorPositiveDegreeAny_pdOmegaMul_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i j : ℕ)
    (v : Fin (i + 1) →
      canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)
    (w : Fin (j + 1) →
      canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1) (TruncatedWittVector p n R)
          (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v)
          (exteriorPower.ιMulti _ (j + 1) w)) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) (exteriorPower.ιMulti _ (j + 1) w)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  let hsrc : (j + 1) + (i + 1) = (i + 1) + (j + 1) := by omega
  let hout : (i + 1) + (j + 1) = (j + 1) + (i + 1) := by omega
  have hs := pdOmegaMul_ιMulti
    (A := TruncatedWittVector p n R) (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) v w
  have hm := rawFactorPositiveDegreeAny_cast E n hR hZ T hsrc
    (pdOmegaMul (i := i + 1) (j := j + 1) (TruncatedWittVector p n R)
      (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
      (exteriorPower.ιMulti _ (i + 1) v)
      (exteriorPower.ιMulti _ (j + 1) w))
  have hg := rawFactorPositiveDegreeAny_mul_ιMulti E n hR hZ T
    (i + 1) (j + 1) v w
  have hm' := congrArg (fun z : (E.levelOf n).P ((i + 1) + (j + 1)) =>
      Eq.mp (congrArg (E.levelOf n).P hout) z) hm
  have hs' :
      Eq.mp (congrArg (fun d =>
        (↑(⋀[TruncatedWittVector p n S]^d
          (PDDifferential (TruncatedWittVector p n R)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) : Type _))) hsrc)
        (pdOmegaMul (i := i + 1) (j := j + 1) (TruncatedWittVector p n R)
          (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v)
          (exteriorPower.ιMulti _ (j + 1) w)) =
      exteriorPower.ιMulti _ ((i + 1) + (j + 1)) (Fin.append v w) := by
    simpa [pdOmegaCast] using hs
  rw [hs'] at hm'
  simpa [LevelDGA.cast_cast] using hm'.trans hg

theorem rawFactorPositiveDegreeAny_mul_left_ιMulti
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i j : ℕ)
    (v : Fin (i + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ)
    (y : ⋀[TruncatedWittVector p n S]^(j + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (exteriorPower.ιMulti _ (i + 1) v) y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  have hy : y ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(j + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)))) := trivial
  refine Submodule.span_induction
    (p := fun z (_ : z ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := j + 1)))) =>
      rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          ((j + 1) + (i + 1))
          (pdOmegaMul (i := i + 1) (j := j + 1)
            (TruncatedWittVector p n R) (TruncatedWittVector p n S)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
            (exteriorPower.ιMulti _ (i + 1) v) z) =
        (E.levelOf n).mul
          (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
            (i + 1) (exteriorPower.ιMulti _ (i + 1) v))
      (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) z))
    ?_ ?_ ?_ ?_ (show y ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := j + 1))) by
      rw [exteriorPower.ιMulti_span]
      exact hy)
  all_goals
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  · rintro z ⟨w, rfl⟩
    exact rawFactorPositiveDegreeAny_pdOmegaMul_ιMulti E n hR hZ T i j v w
  · simp [pdOmegaMul_zero_right, LevelDGA.mul_zero,
      (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        (j + 1)).map_zero]
  · intro z₁ z₂ _ _ hz₁ hz₂
    rw [pdOmegaMul_add, map_add]
    rw [hz₁, hz₂]
    rw [(rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (j + 1)).map_add]
    exact ((E.levelOf n).mul_add _ _ _).symm
  · intro c z _ hz
    rw [pdOmegaMul_smul_right, map_smul, hz]
    rw [(rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (j + 1)).map_smul]
    exact ((E.levelOf n).mul_smul_right (T.central n) _ _ _).symm

theorem rawFactorPositiveDegreeAny_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i j : ℕ)
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ))
    (y : ⋀[TruncatedWittVector p n S]^(j + 1)
      (canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ)) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  have hx : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(i + 1)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)))) := trivial
  refine Submodule.span_induction
    (p := fun z (_ : z ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := i + 1)))) =>
      rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          ((j + 1) + (i + 1))
          (pdOmegaMul (i := i + 1) (j := j + 1)
            (TruncatedWittVector p n R) (TruncatedWittVector p n S)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ) z y) =
        (E.levelOf n).mul
          (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
            (i + 1) z)
      (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y))
    ?_ ?_ ?_ ?_ (show x ∈ Submodule.span (TruncatedWittVector p n S)
      (Set.range (exteriorPower.ιMulti
        (R := TruncatedWittVector p n S) (n := i + 1))) by
      rw [exteriorPower.ιMulti_span]
      exact hx)
  all_goals
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
          canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  · rintro z ⟨v, rfl⟩
    exact rawFactorPositiveDegreeAny_mul_left_ιMulti E n hR hZ T i j v y
  · simp [pdOmegaMul_zero_left, LevelDGA.zero_mul,
      (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        (i + 1)).map_zero]
  · intro z₁ z₂ _ _ hz₁ hz₂
    rw [pdOmegaMul_add_left, map_add, hz₁, hz₂]
    rw [(rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (i + 1)).map_add]
    exact ((E.levelOf n).add_mul _ _ _).symm
  · intro c z _ hz
    rw [pdOmegaMul_smul_left, map_smul, hz]
    rw [(rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (i + 1)).map_smul]
    exact ((E.levelOf n).mul_smul_left _ _ _).symm

/-! ## The degree-indexed raw map

This is only the underlying map of the eventual `LevelDGA.Hom`; the
structure is intentionally assembled below one field at a time. -/

noncomputable def rawFactorToFun
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i : ℕ) : (rawPDLevel p hR hZ n).P i → (E.levelOf n).P i :=
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  match i with
  | 0 => rawFactorDegreeZero (p := p) (R := R) (S := S) E n
  | k + 1 =>
      (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T k).toFun

/-! A canonical-carrier view of the factor map.

`rawPDLevel` fixes the truncated Witt algebra instance in its dependent
`PDDifferential` carrier.  The legacy public map above predates that choice
and leaves the instance implicit in its type.  This wrapper makes the
canonical choice explicit at the boundary, so quotient elements can be used
without an unsafe or non-definitional cast.
-/
noncomputable def rawFactorPositiveDegreeCanonical
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (k : ℕ) :
    (rawPDLevel p hR hZ n).P (k + 1) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  exact rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
    E n hZ T k

noncomputable def rawFactorToFunCanonical
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ) :
    (rawPDLevel p hR hZ n).P i → (E.levelOf n).P i := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  match i with
  | 0 => exact rawFactorDegreeZero (p := p) (R := R) (S := S) E n
  | k + 1 =>
      exact (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
        E n hR hZ T k).toFun

/-- Degree-uniform raw factor map for a canonical admissible target.  Its
positive-degree branch uses the fixed-algebra PD map above; degree zero is
the canonical scalar map. -/
noncomputable def rawFactorToFun_canonicalTarget
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWCanonicalTarget E hZ) (i : ℕ) :
    (rawPDLevel p hR hZ n).P i → (E.levelOf n).P i := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  match i with
  | 0 => exact rawFactorDegreeZero (p := p) (R := R) (S := S) E n
  | k + 1 =>
      exact (rawFactorPositiveDegree_canonicalTarget
        (p := p) (R := R) (S := S) E n hZ T k).toFun

noncomputable def rawFactorPositiveDegree_imageTargetCanonical
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (k : ℕ) :
    (rawPDLevel p hR hZ n).P (k + 1) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  exact rawFactorPositiveDegree_imageTarget E n hZ T k

noncomputable def rawFactorToFun_imageTarget
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (i : ℕ) :
    (rawPDLevel p hR hZ n).P i → (E.levelOf n).P i := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  match i with
  | 0 => exact rawFactorDegreeZero (p := p) (R := R) (S := S) E n
  | k + 1 =>
      exact (rawFactorPositiveDegree_imageTargetCanonical
        (p := p) (R := R) (S := S) E n hR hZ T k).toFun

theorem rawFactorToFun_imageTarget_cast
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    {i j : ℕ} (h : i = j) (x : (rawPDLevel p hR hZ n).P i) :
    Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorToFun_imageTarget E n hR hZ T i x) =
      rawFactorToFun_imageTarget E n hR hZ T j
        (Eq.mp (congrArg (rawPDLevel p hR hZ n).P h) x) := by
  cases h
  rfl

theorem rawFactorToFun_imageTarget_map_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFun_imageTarget E n hR hZ T ((j + 1) + (i + 1))
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) x)
        (rawFactorToFun_imageTarget E n hR hZ T (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegree_imageTargetAny E n hZ T
        ((j + 1) + (i + 1)) ((rawPDLevel p hR hZ n).mul x y) = _
  exact rawFactorPositiveDegree_imageTargetAny_mul_pos
    E n hZ T i j x y

theorem rawFactorToFun_imageTarget_map_mul_zero_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x y : (rawPDLevel p hR hZ n).P 0) :
    rawFactorToFun_imageTarget E n hR hZ T 0
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T 0 x)
        (rawFactorToFun_imageTarget E n hR hZ T 0 y) := by
  change TruncatedWittVector p n S at x y
  change rawFactorDegreeZero E n (x * y) = _
  exact rawFactorDegreeZero_mul E n x y

theorem rawFactorToFun_imageTarget_map_mul_zero_left
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n j : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (b : (rawPDLevel p hR hZ n).P 0)
    (u : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFun_imageTarget E n hR hZ T (j + 1)
        ((rawPDLevel p hR hZ n).mul (i := 0) (j := j + 1) b u) =
      (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T 0 b)
        (rawFactorToFun_imageTarget E n hR hZ T (j + 1) u) := by
  change TruncatedWittVector p n S at b
  change rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T j (b • u) = _
  rw [LinearMap.map_smul]
  exact ((E.levelOf n).scalar_mul' b _).symm

theorem rawFactorToFun_imageTarget_map_mul_zero_right
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : (rawPDLevel p hR hZ n).P 0) :
    rawFactorToFun_imageTarget E n hR hZ T (0 + (i + 1))
        ((rawPDLevel p hR hZ n).mul (i := i + 1) (j := 0) x y) =
      (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) x)
        (rawFactorToFun_imageTarget E n hR hZ T 0 y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let x' : ⋀[TruncatedWittVector p n S]^(i + 1)
      (PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) := x
  change TruncatedWittVector p n S at y
  let h : i + 1 = 0 + (i + 1) := by omega
  change rawFactorToFun_imageTarget E n hR hZ T (0 + (i + 1))
      (pdOmegaCast (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) h (y • x)) = _
  have hc := rawFactorToFun_imageTarget_cast E n hR hZ T h (y • x)
  calc
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) (y • x)) := hc.symm
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (y • rawFactorToFun_imageTarget E n hR hZ T (i + 1) x) := by
      change Eq.mp (congrArg (E.levelOf n).P h)
          (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i (y • x')) =
        Eq.mp (congrArg (E.levelOf n).P h)
          (y • rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x')
      have hm := (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i).map_smul y x'
      exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z) hm
    _ = (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) x)
        (E.scalar n y) := by
      have hcent := T.central n
        (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x') y
      let h0 : 0 + (i + 1) = i + 1 := by omega
      change Eq.mp (congrArg (E.levelOf n).P h)
            (y • rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x') =
        (E.levelOf n).mul
          (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x')
          (E.scalar n y)
      calc
        _ = Eq.mp (congrArg (E.levelOf n).P h)
          (Eq.mp (congrArg (E.levelOf n).P h0)
              ((E.levelOf n).mul
                (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x')
                (E.scalar n y))) := by
          exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z)
            hcent.symm
        _ = Eq.mp (congrArg (E.levelOf n).P (h0.trans h))
            ((E.levelOf n).mul
              (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i x')
              (E.scalar n y)) := by
          exact LevelDGA.eqmp_comp h0 h _
        _ = _ := LevelDGA.eqmp_proof_irrel (C := E.levelOf n)
          (h0.trans h) (by omega) _

theorem rawFactorToFun_imageTarget_map_mul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P i)
    (y : (rawPDLevel p hR hZ n).P j) :
    rawFactorToFun_imageTarget E n hR hZ T (j + i)
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFun_imageTarget E n hR hZ T i x)
        (rawFactorToFun_imageTarget E n hR hZ T j y) := by
  cases i with
  | zero =>
      cases j with
      | zero => exact rawFactorToFun_imageTarget_map_mul_zero_zero E n hR hZ T x y
      | succ j => exact rawFactorToFun_imageTarget_map_mul_zero_left E n j hR hZ T x y
  | succ i =>
      cases j with
      | zero => exact rawFactorToFun_imageTarget_map_mul_zero_right E n i hR hZ T x y
      | succ j => exact rawFactorToFun_imageTarget_map_mul_pos E n hR hZ T x y

theorem rawFactorToFun_imageTarget_add
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) {i : ℕ}
    (x y : (rawPDLevel p hR hZ n).P i) :
    rawFactorToFun_imageTarget E n hR hZ T i (x + y) =
      rawFactorToFun_imageTarget E n hR hZ T i x +
        rawFactorToFun_imageTarget E n hR hZ T i y := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  cases i with
  | zero => exact E.scalar_add n _ _
  | succ k =>
      change (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T k)
          (x + y) = _
      exact (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T k).map_add x y

theorem rawFactorToFun_imageTarget_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (i : ℕ) :
    rawFactorToFun_imageTarget E n hR hZ T i
        (0 : (rawPDLevel p hR hZ n).P i) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  cases i with
  | zero =>
      change E.scalar n 0 = 0
      apply FVProComplex.eq_self_add_self
      simpa using (E.scalar_add n 0 0)
  | succ k =>
      exact (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T k).map_zero

theorem rawFactorToFun_imageTarget_map_smul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFun_imageTarget E n hR hZ T (i + 1) (b • u) =
      b • rawFactorToFun_imageTarget E n hR hZ T (i + 1) u := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i) (b • u) = _
  exact (rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T i).map_smul b u

/-! The exterior carrier is exposed only in positive degrees.  Degree zero is
the scalar Witt-vector carrier and is handled separately by
`rawFactorToFunCanonical`; in particular, this definition deliberately has no
zero-degree branch. -/
noncomputable def rawFactorPositiveExteriorCanonical
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ) :
    (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P (i + 1) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  exact rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
    E n hR hZ T i

noncomputable def rawCanonicalDifferential
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (p n : ℕ) [Fact p.Prime]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) (i : ℕ) :
    (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) →
    (⋀[TruncatedWittVector p n S]^(i + 2)
      (rawPDDifferential p hR hZ n)) :=
  @pdDeRhamDifferential (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
    (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (i + 1)

noncomputable def rawCanonicalDifferentialZero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (p n : ℕ) [Fact p.Prime]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    TruncatedWittVector p n S →
      (⋀[TruncatedWittVector p n S]^1
        (rawPDDifferential p hR hZ n)) :=
  @pdDeRhamDifferential (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
    (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) 0

noncomputable def rawExactWedgeCanonical
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (p n : ℕ) [Fact p.Prime]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (i : ℕ) (g : Fin (i + 1) → TruncatedWittVector p n S) :
    (⋀[TruncatedWittVector p n S]^(i + 1)
    (rawPDDifferential p hR hZ n)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  exact exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
    (fun k => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k))

noncomputable def rawCanonicalMul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (p n i j : ℕ) [Fact p.Prime]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n))
    (y : ⋀[TruncatedWittVector p n S]^(j + 1)
      (rawPDDifferential p hR hZ n)) :
    (⋀[TruncatedWittVector p n S]^((j + 1) + (i + 1))
      (rawPDDifferential p hR hZ n)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  exact pdOmegaMul (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
    (i := i + 1) (j := j + 1) x y

/-! The scalar Leibniz rule expressed entirely through the fixed
`rawPDLevel` carrier.  This is the carrier-stable form needed by the
positive-degree span induction. -/
theorem rawPDLevel_d_smul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1)) :
    (rawPDLevel p hR hZ n).d (b • u) =
      (rawPDLevel p hR hZ n).mul
        ((rawPDLevel p hR hZ n).d
          ((rawPDLevel p hR hZ n).scalar b)) u +
        b • (rawPDLevel p hR hZ n).d u := by
  let b0 : (rawPDLevel p hR hZ n).P 0 := (rawPDLevel p hR hZ n).scalar b
  change (rawPDLevel p hR hZ n).d ((rawPDLevel p hR hZ n).mul b0 u) = _
  rw [(rawPDLevel p hR hZ n).d_mul]
  simp only [pow_zero, one_zsmul]
  change (rawPDLevel p hR hZ n).mul ((rawPDLevel p hR hZ n).d b0) u +
      (rawPDLevel p hR hZ n).mul ((rawPDLevel p hR hZ n).scalar b)
        ((rawPDLevel p hR hZ n).d u) = _
  rw [(rawPDLevel p hR hZ n).scalar_mul']

theorem rawFactorToFunCanonical_map_mul_scalar_left
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1)
        ((rawPDLevel p hR hZ n).mul (i := 0) (j := i + 1)
          ((rawPDLevel p hR hZ n).scalar b) u) =
      (E.levelOf n).mul (E.scalar n b)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T i) (b • u) = _
  rw [LinearMap.map_smul]
  exact ((E.levelOf n).scalar_mul' b _).symm

theorem rawFactorToFunCanonical_map_smul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1)
        (b • u) =
      b • rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        (i + 1) u := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T i) (b • u) = _
  exact (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
    E n hR hZ T i).map_smul b u

theorem rawFactorToFun_add
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i : ℕ} (x y : (rawPDLevel p hR hZ n).P i) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i (x + y) =
      rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i x +
      rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i y := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  cases i with
  | zero =>
      exact (E.scalar_add n _ _)
  | succ k =>
      convert (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T k).map_add x y using 1 <;>
        simp [rawFactorToFun, rawPDLevel, PDOmega] <;> rfl

theorem rawFactorToFun_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i : ℕ) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i (0 :
      (rawPDLevel p hR hZ n).P i) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  cases i with
  | zero =>
      have hscalar : E.scalar n 0 = 0 := by
        apply FVProComplex.eq_self_add_self
        simpa using (E.scalar_add n 0 0)
      exact hscalar
  | succ k =>
      change (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T k) 0 = 0
      exact (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T k).map_zero

theorem rawFactorToFun_map_one
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T 0
        (rawPDLevel p hR hZ n).one = (E.levelOf n).one := by
  simpa [rawFactorToFun, rawPDLevel, PDOmega, pdOmegaOne] using
    (rawFactorDegreeZero_one (p := p) (R := R) (S := S) E n)

theorem rawFactorToFun_map_scalar
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T 0
        ((rawPDLevel p hR hZ n).scalar x) = (E.levelOf n).scalar x := by
  rfl

/-! The degree-indexed raw map is coherent under transports of the grading
index.  This is what lets the source product's conventional `j + i` degree
interoperate with the exterior-power generator calculation in degree `i + j`. -/
theorem rawFactorToFun_cast
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ} (h : i = j) (x : (rawPDLevel p hR hZ n).P i) :
    Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i x) =
      rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T j
        (Eq.mp (congrArg (rawPDLevel p hR hZ n).P h) x) := by
  cases h
  rfl

theorem rawFactorToFun_map_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x)
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1)) ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y)
  exact rawFactorPositiveDegreeAny_mul_pos (p := p) (R := R) (S := S)
    E n hR hZ T i j x y

theorem rawFactorToFun_map_mul_zero_left
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (j : ℕ)
    (x : TruncatedWittVector p n S)
    (y : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (j + 1)
        ((rawPDLevel p hR hZ n).mul (i := 0) (j := j + 1) x y) =
      (E.levelOf n).mul (E.scalar n x)
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
      E n hZ T j ((rawPDLevel p hR hZ n).mul (i := 0) (j := j + 1) x y) = _
  change rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
      E n hZ T j (x • y) = _
  calc
    _ = x • rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
          E n hZ T j y :=
      (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T j).map_smul x y
    _ = (E.levelOf n).mul (E.scalar n x)
          (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
            E n hZ T j y) :=
      ((E.levelOf n).scalar_mul' x _).symm

theorem rawFactorToFun_map_mul_zero_right
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ)
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : TruncatedWittVector p n S) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (0 + (i + 1))
        ((rawPDLevel p hR hZ n).mul (i := i + 1) (j := 0) x y) =
      (E.levelOf n).mul
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x)
        (E.scalar n y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let x' : ⋀[TruncatedWittVector p n S]^(i + 1)
      (PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) := x
  let h : i + 1 = 0 + (i + 1) := by omega
  change rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (0 + (i + 1))
      (pdOmegaCast (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) h (y • x)) = _
  have hc := rawFactorToFun_cast (p := p) (R := R) (S := S)
    E n hR hZ T h (y • x)
  calc
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (i + 1)
          (y • x)) := hc.symm
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (y • rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x) := by
      change Eq.mp (congrArg (E.levelOf n).P h)
          (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
            E n hZ T i (y • x')) =
        Eq.mp (congrArg (E.levelOf n).P h)
            (y • rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
            E n hZ T i x')
      have hm := (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
        E n hZ T i).map_smul y x'
      exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z) hm
    _ = (E.levelOf n).mul
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x)
        (E.scalar n y) := by
      have hcent := T.central n
        (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
          E n hZ T i x') y
      let h0 : 0 + (i + 1) = i + 1 := by omega
      change Eq.mp (congrArg (E.levelOf n).P h)
            (y • rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
            E n hZ T i x') =
        (E.levelOf n).mul
          (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
            E n hZ T i x) (E.scalar n y)
      calc
        _ = Eq.mp (congrArg (E.levelOf n).P h)
          (Eq.mp (congrArg (E.levelOf n).P h0)
              ((E.levelOf n).mul
                (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
                  E n hZ T i x') (E.scalar n y))) := by
          exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z)
            hcent.symm
        _ = Eq.mp (congrArg (E.levelOf n).P (h0.trans h))
            ((E.levelOf n).mul
              (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
                E n hZ T i x') (E.scalar n y)) := by
          exact LevelDGA.eqmp_comp h0 h _
        _ = _ := LevelDGA.eqmp_proof_irrel (C := E.levelOf n)
          (h0.trans h) (by omega) _

theorem rawFactorToFun_map_mul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ} (x : (rawPDLevel p hR hZ n).P i)
    (y : (rawPDLevel p hR hZ n).P j) :
    rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T (j + i)
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T i x)
        (rawFactorToFun (p := p) (R := R) (S := S) E n hR hZ T j y) := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          change TruncatedWittVector p n S at x y
          change rawFactorDegreeZero (p := p) (R := R) (S := S) E n (x * y) = _
          exact rawFactorDegreeZero_mul (p := p) (R := R) (S := S) E n x y
      | succ j =>
          change TruncatedWittVector p n S at x
          exact rawFactorToFun_map_mul_zero_left E n hR hZ T j x y
  | succ i =>
      cases j with
      | zero =>
          change TruncatedWittVector p n S at y
          exact rawFactorToFun_map_mul_zero_right E n hR hZ T i x y
      | succ j =>
          exact rawFactorToFun_map_mul_pos E n hR hZ T x y

noncomputable def rawExactWedge
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (g : Fin (k + 1) → TruncatedWittVector p n S) :
    (rawPDLevel p hR hZ n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  exact exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
    (fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))

theorem rawFactorToFun_imageTarget_map_d_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorToFun_imageTarget E n hR hZ T 1
        ((rawPDLevel p hR hZ n).d x) =
      (E.levelOf n).d (E.scalar n x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  change rawFactorPositiveDegree_imageTargetCanonical E n hR hZ T 0
      ((rawPDLevel p hR hZ n).d x) = _
  change rawFactorPositiveDegree_imageTarget E n hZ T 0
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ : Fin 1 => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) = _
  have hcomp := rawFactorPositiveDegree_imageTarget_comp_ιMulti
    E n hZ T 0 (fun _ : Fin 1 => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)
  rw [hcomp]
  simp only [LevelDGA.mulOrdered]
  rw [rawFactorDegreeOneLinear_apply]
  rfl

theorem rawFactorToFun_imageTarget_map_d_exact
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (g : Fin (k + 1) → TruncatedWittVector p n S) :
    rawFactorToFun_imageTarget E n hR hZ T (k + 2)
        ((rawPDLevel p hR hZ n).d (rawExactWedge p n k hR hZ g)) =
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (k + 1)
          (rawExactWedge p n k hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  have hsrc : (rawPDLevel p hR hZ n).d
      (rawExactWedge p n k hR hZ g) = 0 := by
    change pdDeRhamDifferential
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
      (k + 1) (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
        (fun i => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))) = 0
    exact pdDeRhamDifferential_exact_iMulti
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) k g
  rw [hsrc]
  have hz : rawFactorToFun_imageTarget E n hR hZ T (k + 2)
      (0 : (rawPDLevel p hR hZ n).P (k + 2)) = 0 := by
    exact (rawFactorPositiveDegree_imageTarget E n hZ T (k + 1)).map_zero
  rw [hz]
  symm
  change (E.levelOf n).d
    ((rawFactorPositiveDegree_imageTarget E n hZ T k)
      (rawExactWedge p n k hR hZ g)) = 0
  unfold rawExactWedge
  have hcomp := rawFactorPositiveDegree_imageTarget_comp_ιMulti
    E n hZ T k (fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))
  have hzero : (E.levelOf n).d
      ((E.levelOf n).mulOrdered (k + 1)
        (fun i => rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E n hZ (T.relative n) (T.central n) (T.pd n)
          (universalPDDerivation (TruncatedWittVector p n R)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)))) = 0 := by
    apply LevelDGA.d_mulOrdered_eq_zero
    intro i
    rw [rawFactorDegreeOneLinear_apply]
    exact (E.levelOf n).d_sq _
  exact (congrArg (E.levelOf n).d hcomp).trans hzero

theorem rawFactorToFun_imageTarget_map_d_pos_smul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1))
    (hu : rawFactorToFun_imageTarget E n hR hZ T (i + 2)
        ((rawPDLevel p hR hZ n).d u) =
      (E.levelOf n).d (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u)) :
    rawFactorToFun_imageTarget E n hR hZ T (i + 2)
        ((rawPDLevel p hR hZ n).d (b • u)) =
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) (b • u)) := by
  rw [rawPDLevel_d_smul hR hZ n i b u]
  rw [rawFactorToFun_imageTarget_add E n hR hZ T]
  rw [rawFactorToFun_imageTarget_map_mul_pos E n hR hZ T
    (i := 0) (j := i)
    ((rawPDLevel p hR hZ n).d ((rawPDLevel p hR hZ n).scalar b)) u]
  rw [rawFactorToFun_imageTarget_map_smul_pos E n (i + 1) hR hZ T b
    ((rawPDLevel p hR hZ n).d u)]
  have hscalar : (rawPDLevel p hR hZ n).scalar b = b := rfl
  rw [hscalar]
  rw [rawFactorToFun_imageTarget_map_d_zero E n hR hZ T b, hu]
  rw [rawFactorToFun_imageTarget_map_smul_pos E n i hR hZ T b u]
  have hs : b • rawFactorToFun_imageTarget E n hR hZ T (i + 1) u =
      (E.levelOf n).mul ((E.levelOf n).scalar b)
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u) :=
    ((E.levelOf n).scalar_mul' b
      (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u)).symm
  rw [hs]
  have hd := (E.levelOf n).d_mul ((E.levelOf n).scalar b)
    (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u)
  rw [hd]
  simp only [pow_zero, one_zsmul]
  change (E.levelOf n).mul ((E.levelOf n).d ((E.levelOf n).scalar b))
      (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u) +
      b • (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u) = _
  rw [← (E.levelOf n).scalar_mul' b]
  congr 1

theorem rawFactorToFun_imageTarget_map_d_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFun_imageTarget E n hR hZ T (i + 2)
        ((rawPDLevel p hR hZ n).d x) =
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let P : (rawPDLevel p hR hZ n).P (i + 1) → Prop := fun u =>
    rawFactorToFun_imageTarget E n hR hZ T (i + 2)
        ((rawPDLevel p hR hZ n).d u) =
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (rawExactWedge p n i hR hZ g) := by
    intro g
    exact rawFactorToFun_imageTarget_map_d_exact E n i hR hZ T g
  have hzero : P 0 := by
    unfold P
    have hd : (rawPDLevel p hR hZ n).d
        (0 : (rawPDLevel p hR hZ n).P (i + 1)) = 0 :=
      (rawPDLevel p hR hZ n).d_zero
    rw [hd, rawFactorToFun_imageTarget_zero E n hR hZ T (i + 2),
      rawFactorToFun_imageTarget_zero E n hR hZ T (i + 1)]
    exact (E.levelOf n).d_zero.symm
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [(rawPDLevel p hR hZ n).d_add]
    rw [rawFactorToFun_imageTarget_add E n hR hZ T]
    rw [hu, hv]
    rw [rawFactorToFun_imageTarget_add E n hR hZ T (x := u) (y := v)]
    change (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u) +
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) v) =
      (E.levelOf n).d
        (rawFactorToFun_imageTarget E n hR hZ T (i + 1) u +
          rawFactorToFun_imageTarget E n hR hZ T (i + 1) v)
    exact ((E.levelOf n).d_add _ _).symm
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    exact rawFactorToFun_imageTarget_map_d_pos_smul E n i hR hZ T b u hu
  let G : Set ((rawPDLevel p hR hZ n).P (i + 1)) :=
    Set.range (rawExactWedge p n i hR hZ)
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    change Submodule.span (TruncatedWittVector p n S)
        (Set.range (fun g : Fin (i + 1) → TruncatedWittVector p n S =>
          exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
            (fun k => universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k)))) = ⊤
    exact @span_pdOmega_exact_eq_top
      (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      ((rawPDLevel p hR hZ n).P (i + 1))) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y _ => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    hzero
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'

noncomputable def rawFactorHom_imageTarget
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ) :
    LevelDGA.Hom (rawPDLevel p hR hZ n) (E.levelOf n) where
  toFun := rawFactorToFun_imageTarget (p := p) (R := R) (S := S) E n hR hZ T
  map_add := by
    intro i x y
    exact rawFactorToFun_imageTarget_add E n hR hZ T x y
  map_mul := by
    intro i j x y
    exact rawFactorToFun_imageTarget_map_mul E n hR hZ T x y
  map_one := by
    simpa [rawFactorToFun_imageTarget, rawPDLevel, PDOmega, pdOmegaOne] using
      (rawFactorDegreeZero_one (p := p) (R := R) (S := S) E n)
  map_d := by
    intro i x
    cases i with
    | zero => exact rawFactorToFun_imageTarget_map_d_zero E n hR hZ T x
    | succ i => exact rawFactorToFun_imageTarget_map_d_pos E n i hR hZ T x
  map_scalar := by
    intro x
    rfl

theorem rawFactorPositiveDegree_comp_ιMulti
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n)
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (hAlt : HasAlternatingMulOrdered (E.levelOf n)) (k : ℕ)
    (v : Fin (k + 1) →
      PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) :
    rawFactorPositiveDegree (p := p) (R := R) (S := S) E n hZ hRel hCent hPD hAlt k
        (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1) v) =
    (E.levelOf n).mulOrdered (k + 1)
        (fun i => rawFactorDegreeOneLinear
          (p := p) (R := R) (S := S) E n hZ hRel hCent hPD (v i)) := by
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAlt
  exact (E.levelOf n).liftExterior_comp_ιMulti hCent
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ hRel hCent hPD)
    (k + 1) v

theorem rawFactorToFunCanonical_map_d_exact
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : @FVProComplex.IsRelativeOverWitt p (inferInstance : Fact p.Prime)
      R S inferInstance inferInstance inferInstance E n
      (truncatedWittAlg p hR hZ n))
    (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (hAlt : HasAlternatingMulOrdered (E.levelOf n)) (k : ℕ)
    (g : Fin (k + 1) → TruncatedWittVector p n S) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (k + 2)
        ((rawPDLevel p hR hZ n).d (rawExactWedge p n k hR hZ g)) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (k + 1) (rawExactWedge p n k hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  have hsrc : (rawPDLevel p hR hZ n).d
      (rawExactWedge p n k hR hZ g) = 0 := by
    change pdDeRhamDifferential
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
      (k + 1) (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
        (fun i => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))) = 0
    exact pdDeRhamDifferential_exact_iMulti
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) k g
  rw [hsrc]
  have hz : rawFactorToFunCanonical (p := p) (R := R) (S := S)
      E n hR hZ T (k + 2) (0 : (rawPDLevel p hR hZ n).P (k + 2)) = 0 := by
    exact (rawFactorPositiveDegree_target (p := p) (R := R) (S := S)
      E n hZ T (k + 1)).map_zero
  rw [hz]
  symm
  change (E.levelOf n).d
    ((rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T k) (rawExactWedge p n k hR hZ g)) = 0
  unfold rawExactWedge
  unfold rawFactorPositiveDegreeCanonical
  unfold rawFactorPositiveDegree_target
  simp only [rawFactorPositiveDegree]
  have hcomp := (E.levelOf n).liftExterior_comp_ιMulti (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) (k + 1)
    (fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))
  have hzero : (E.levelOf n).d
      ((E.levelOf n).mulOrdered (k + 1)
        (fun i => rawFactorDegreeOneLinear
          (p := p) (R := R) (S := S) E n hZ
            (T.relative n) (T.central n) (T.pd n)
            (universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)))) = 0 := by
    apply LevelDGA.d_mulOrdered_eq_zero
    intro i
    rw [rawFactorDegreeOneLinear_apply]
    exact (E.levelOf n).d_sq _
  convert (congrArg (E.levelOf n).d hcomp).trans hzero using 1
  rfl

/-
theorem rawFactorPositiveExteriorCanonical_map_d_legacy
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ)
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :
    rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1)
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) x) =
      (E.levelOf n).d
        (rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  let P : (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) → Prop := fun u =>
    rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1)
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u) =
      (E.levelOf n).d
        (rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
        (fun k => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k))) := by
    intro g
    simpa [P, rawFactorPositiveExteriorCanonical, rawExactWedge] using
      (rawFactorToFunCanonical_map_d_exact E n hR hZ T
        (hRel := T.relative n) (hCent := T.central n) (hPD := T.pd n)
        (hAlt := hAltT) i g)
  have hzero : P 0 := by
    unfold P
    rw [pdDeRhamDifferential_zero_of_zero]
    rw [LinearMap.map_zero, LinearMap.map_zero, (E.levelOf n).d_zero]
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [pdDeRhamDifferential_add
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u v]
    rw [LinearMap.map_add, (E.levelOf n).d_add, hu, hv]
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P at hu ⊢
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) b u]
    rw [LinearMap.map_add, LinearMap.map_smul]
    have hm := rawFactorToFunCanonical_map_mul_pos E n hR hZ T
      (i := 0) (j := i)
      (x := pdDeRhamDifferential
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u
    change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1)
        (pdOmegaMul (i := 1) (j := i + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u) +
          b • pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u) =
      (E.levelOf n).d
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T i
          (b • u))
    rw [LinearMap.map_add, LinearMap.map_smul]
    rw [hm]
    have hd0 := rawFactorToFunCanonical_map_d_zero E n hR hZ T b
    rw [hd0, hu]
    rw [← (E.levelOf n).scalar_mul' b]
    rw [(E.levelOf n).d_mul]
    simp only [pow_zero, one_zsmul]
  let G : Set (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :=
    Set.range (fun g : Fin (i + 1) → TruncatedWittVector p n S =>
      exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
        (fun k => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k)))
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    simpa [G] using
      (@span_pdOmega_exact_eq_top
        (TruncatedWittVector p n R) (TruncatedWittVector p n S)
        _ _ (truncatedWittAlg p hR hZ n) _
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i)
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(i + 1)
        (rawPDDifferential p hR hZ n)) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ Submodule.span
      (TruncatedWittVector p n S) G) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'
-/

/-
theorem rawFactorExteriorCanonical_map_d_exact
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : @FVProComplex.IsRelativeOverWitt p (inferInstance : Fact p.Prime)
      R S inferInstance inferInstance inferInstance E n
      (truncatedWittAlg p hR hZ n))
    (hCent : E.HasCentralScalars n)
    (hPD : @FVProComplex.IsPDOnVerschiebung p (inferInstance : Fact p.Prime)
      R S inferInstance inferInstance inferInstance E n hZ
      (truncatedWittAlg p hR hZ n))
    (hAlt : HasAlternatingMulOrdered (E.levelOf n)) (k : ℕ)
    (g : Fin (k + 1) → TruncatedWittVector p n S) :
    rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T (k + 2)
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (k + 1)
          (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
            (fun i => universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)))) =
      (E.levelOf n).d
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (k + 1)
          (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
            (fun i => universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)))) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  rw [pdDeRhamDifferential_exact_iMulti
    (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) k g]
  simp only [rawFactorExteriorCanonical, rawFactorPositiveDegree_target,
    rawFactorPositiveDegree]
  have hcomp := (E.levelOf n).liftExterior_comp_ιMulti (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) (k + 1)
    (fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))
  have hzero := LevelDGA.d_mulOrdered_eq_zero (E.levelOf n) (k + 1)
    (fun i => rawFactorDegreeOneLinear
      (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)))
  exact (congrArg (E.levelOf n).d hcomp).trans hzero

theorem rawFactorExteriorCanonical_map_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ}
    (x : ⋀[TruncatedWittVector p n S]^(i + 1) (rawPDDifferential p hR hZ n))
    (y : ⋀[TruncatedWittVector p n S]^(j + 1) (rawPDDifferential p hR hZ n)) :
    rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x y) =
      (E.levelOf n).mul
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        (pdOmegaMul (i := i + 1) (j := j + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y)
  exact rawFactorPositiveDegreeAny_mul_pos (p := p) (R := R) (S := S)
    E n hR hZ T i j x y

theorem rawFactorExteriorCanonical_map_d_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T 1
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 x) =
      (E.levelOf n).d
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  rw [pdDeRhamDifferential_zero]
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T 0)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ : Fin 1 => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) =
    (E.levelOf n).d (E.scalar n x)
  unfold rawFactorPositiveDegreeCanonical rawFactorPositiveDegree_target
  simp only [rawFactorPositiveDegree]
  have hcomp := (E.levelOf n).liftExterior_comp_ιMulti (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) 1
    (fun _ : Fin 1 => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)
  have hvalue :
      (E.levelOf n).mulOrdered 1
        (fun _ : Fin 1 => rawFactorDegreeOneLinear
          (p := p) (R := R) (S := S) E n hZ
            (T.relative n) (T.central n) (T.pd n)
            (universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) =
        (E.levelOf n).d (E.scalar n x) := by
    simp only [LevelDGA.mulOrdered]
    rw [rawFactorDegreeOneLinear_apply]
    rfl
  exact hcomp.trans hvalue

theorem rawFactorExteriorCanonical_map_d_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ)
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :
    rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
        ((i + 1) + 1)
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) x) =
      (E.levelOf n).d
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  let P : (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) → Prop := fun u =>
    rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
        ((i + 1) + 1)
        (pdDeRhamDifferential
          (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u) =
      (E.levelOf n).d
        (rawFactorExteriorCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
        (fun k => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k))) := by
    intro g
    exact rawFactorExteriorCanonical_map_d_exact E n hR hZ T
      (T.relative n) (T.central n) (T.pd n) hAltT i g
  have hzero : P 0 := by
    unfold P
    rw [pdDeRhamDifferential_zero_of_zero]
    change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T (i + 1)) 0 =
      (E.levelOf n).d
        ((rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i) 0)
    rw [LinearMap.map_zero, LinearMap.map_zero, (E.levelOf n).d_zero]
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [pdDeRhamDifferential_add
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u v]
    change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T (i + 1))
        (pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u +
          pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) v) =
      (E.levelOf n).d
        ((rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i) (u + v))
    rw [LinearMap.map_add, (E.levelOf n).d_add, hu, hv]
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P at hu ⊢
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) b u]
    change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T (i + 1))
        (pdOmegaMul (i := 0) (j := i + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u +
          b • pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u) =
      (E.levelOf n).d
        ((rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i) (b • u))
    rw [LinearMap.map_add, LinearMap.map_smul]
    have hm := rawFactorExteriorCanonical_map_mul_pos E n hR hZ T
      (i := 0) (j := i)
      (pdDeRhamDifferential
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u
    rw [hm]
    have hd0 := rawFactorExteriorCanonical_map_d_zero E n hR hZ T b
    rw [hd0, hu]
    rw [← (E.levelOf n).scalar_mul' b]
    rw [(E.levelOf n).d_mul]
    simp only [pow_zero, one_zsmul]
  let G : Set (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :=
    Set.range (fun g : Fin (i + 1) → TruncatedWittVector p n S =>
      exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
        (fun k => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k)))
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    simpa [G] using
      (@span_pdOmega_exact_eq_top
        (TruncatedWittVector p n R) (TruncatedWittVector p n S)
        _ _ (truncatedWittAlg p hR hZ n) _
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i)
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      (⋀[TruncatedWittVector p n S]^(i + 1)
        (rawPDDifferential p hR hZ n)) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ Submodule.span
      (TruncatedWittVector p n S) G) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'

 -/
theorem rawFactorToFunCanonical_map_d_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : TruncatedWittVector p n S) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 1
        ((rawPDLevel p hR hZ n).d x) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T 0) ((rawPDLevel p hR hZ n).d x) =
    (E.levelOf n).d (E.scalar n x)
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T 0)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ : Fin 1 => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) =
    (E.levelOf n).d (E.scalar n x)
  unfold rawFactorPositiveDegreeCanonical rawFactorPositiveDegree_target
  simp only [rawFactorPositiveDegree]
  have hcomp := (E.levelOf n).liftExterior_comp_ιMulti (T.central n)
    (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)) 1
    (fun _ : Fin 1 => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)
  have hvalue :
      (E.levelOf n).mulOrdered 1
        (fun _ : Fin 1 => rawFactorDegreeOneLinear
          (p := p) (R := R) (S := S) E n hZ
            (T.relative n) (T.central n) (T.pd n)
            (universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x)) =
        (E.levelOf n).d (E.scalar n x) := by
    simp only [LevelDGA.mulOrdered]
    rw [rawFactorDegreeOneLinear_apply]
    rfl
  convert hcomp.trans hvalue using 1
  rfl

theorem rawFactorToFunCanonical_map_d_scalar_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (b : TruncatedWittVector p n S) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 1
        ((rawPDLevel p hR hZ n).d ((rawPDLevel p hR hZ n).scalar b)) =
      (E.levelOf n).d (E.scalar n b) := by
  simpa [rawPDLevel, rawFactorToFunCanonical, rawFactorDegreeZero] using
    (rawFactorToFunCanonical_map_d_zero E n hR hZ T b)

theorem rawFactorToFunCanonical_add
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) {i : ℕ}
    (x y : (rawPDLevel p hR hZ n).P i) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i (x + y) =
      rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i x +
        rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i y := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  cases i with
  | zero => exact E.scalar_add n _ _
  | succ k =>
      exact (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
        E n hR hZ T k).map_add x y

theorem rawFactorToFunCanonical_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i
        (0 : (rawPDLevel p hR hZ n).P i) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  cases i with
  | zero =>
      change E.scalar n 0 = 0
      apply FVProComplex.eq_self_add_self
      simpa using (E.scalar_add n 0 0)
  | succ k =>
      exact (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
        E n hR hZ T k).map_zero

theorem rawFactorToFunCanonical_map_mul_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1))
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
        ((j + 1) + (i + 1)) ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x)
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
          (j + 1) y)
  exact rawFactorPositiveDegreeAny_mul_pos (p := p) (R := R) (S := S)
    E n hR hZ T i j x y

theorem rawFactorToFunCanonical_map_mul_zero_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x y : (rawPDLevel p hR hZ n).P 0) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 x)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 y) := by
  change TruncatedWittVector p n S at x y
  change rawFactorDegreeZero E n (x * y) = _
  exact rawFactorDegreeZero_mul E n x y

theorem rawFactorToFunCanonical_map_mul_zero_left
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n j : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (b : (rawPDLevel p hR hZ n).P 0)
    (u : (rawPDLevel p hR hZ n).P (j + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (j + 1)
        ((rawPDLevel p hR hZ n).mul (i := 0) (j := j + 1) b u) =
      (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 b)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (j + 1) u) := by
  change TruncatedWittVector p n S at b
  change (rawFactorPositiveDegreeCanonical E n hR hZ T j) (b • u) = _
  rw [LinearMap.map_smul]
  exact ((E.levelOf n).scalar_mul' b _).symm

theorem rawFactorToFunCanonical_map_mul_zero_right
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P (i + 1))
    (y : (rawPDLevel p hR hZ n).P 0) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (0 + (i + 1))
        ((rawPDLevel p hR hZ n).mul (i := i + 1) (j := 0) x y) =
      (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T 0 y) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let x' : ⋀[TruncatedWittVector p n S]^(i + 1)
      (PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) := x
  change TruncatedWittVector p n S at y
  let h : i + 1 = 0 + (i + 1) := by omega
  change rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (0 + (i + 1))
      (pdOmegaCast (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) h (y • x)) = _
  have hc := rawFactorToFun_cast (p := p) (R := R) (S := S)
    E n hR hZ T h (y • x)
  calc
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1)
          (y • x)) := hc.symm
    _ = Eq.mp (congrArg (E.levelOf n).P h)
        (y • rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x) := by
      change Eq.mp (congrArg (E.levelOf n).P h)
          (rawFactorPositiveDegreeCanonical E n hR hZ T i (y • x')) =
        Eq.mp (congrArg (E.levelOf n).P h)
            (y • rawFactorPositiveDegreeCanonical E n hR hZ T i x')
      have hm := (rawFactorPositiveDegreeCanonical E n hR hZ T i).map_smul y x'
      exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z) hm
    _ = (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (i + 1) x)
        (E.scalar n y) := by
      have hcent := T.central n
        (rawFactorPositiveDegreeCanonical E n hR hZ T i x') y
      let h0 : 0 + (i + 1) = i + 1 := by omega
      change Eq.mp (congrArg (E.levelOf n).P h)
            (y • rawFactorPositiveDegreeCanonical E n hR hZ T i x') =
        (E.levelOf n).mul
          (rawFactorPositiveDegreeCanonical E n hR hZ T i x) (E.scalar n y)
      calc
        _ = Eq.mp (congrArg (E.levelOf n).P h)
          (Eq.mp (congrArg (E.levelOf n).P h0)
              ((E.levelOf n).mul
                (rawFactorPositiveDegreeCanonical E n hR hZ T i x') (E.scalar n y))) := by
          exact congrArg (fun z => Eq.mp (congrArg (E.levelOf n).P h) z)
            hcent.symm
        _ = Eq.mp (congrArg (E.levelOf n).P (h0.trans h))
            ((E.levelOf n).mul
              (rawFactorPositiveDegreeCanonical E n hR hZ T i x') (E.scalar n y)) := by
          exact LevelDGA.eqmp_comp h0 h _
        _ = _ := LevelDGA.eqmp_proof_irrel (C := E.levelOf n)
          (h0.trans h) (by omega) _

theorem rawFactorToFunCanonical_map_mul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P i)
    (y : (rawPDLevel p hR hZ n).P j) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T (j + i)
        ((rawPDLevel p hR hZ n).mul x y) =
      (E.levelOf n).mul
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i x)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T j y) := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          exact rawFactorToFunCanonical_map_mul_zero_zero E n hR hZ T x y
      | succ j =>
          exact rawFactorToFunCanonical_map_mul_zero_left E n j hR hZ T x y
  | succ i =>
      cases j with
      | zero =>
          exact rawFactorToFunCanonical_map_mul_zero_right E n i hR hZ T x y
      | succ j =>
          exact rawFactorToFunCanonical_map_mul_pos E n hR hZ T x y

/-
theorem rawFactorPositiveExteriorCanonical_map_d
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ)
    (x : ⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :
    rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1) (rawCanonicalDifferential p n hR hZ i x) =
      (E.levelOf n).d
        (rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  let P : (⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) → Prop := fun u =>
    rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1) (rawCanonicalDifferential p n hR hZ i u) =
      (E.levelOf n).d
        (rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
          E n hR hZ T i u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (rawExactWedgeCanonical p n hR hZ i g) := by
    intro g
    unfold P rawFactorPositiveExteriorCanonical
    simpa [rawExactWedgeCanonical, rawExactWedge] using
      (rawFactorToFunCanonical_map_d_exact E n hR hZ T
        (hRel := T.relative n) (hCent := T.central n) (hPD := T.pd n)
        (hAlt := hAltT) i g)
  have hzeroSrc : rawCanonicalDifferential p n hR hZ i
      (0 : ⋀[TruncatedWittVector p n S]^(i + 1)
        (rawPDDifferential p hR hZ n)) = 0 := by
    unfold rawCanonicalDifferential
    exact pdDeRhamDifferential_zero_of_zero
  have hzero : P 0 := by
    unfold P
    rw [hzeroSrc]
    rw [LinearMap.map_zero, LinearMap.map_zero, (E.levelOf n).d_zero]
  have haddSrc (u v : ⋀[TruncatedWittVector p n S]^(i + 1)
      (rawPDDifferential p hR hZ n)) :
      rawCanonicalDifferential p n hR hZ i (u + v) =
        rawCanonicalDifferential p n hR hZ i u +
          rawCanonicalDifferential p n hR hZ i v := by
    unfold rawCanonicalDifferential
    simpa [rawCanonicalDifferential] using
      (pdDeRhamDifferential_add
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
        (i + 1) u v)
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [haddSrc]
    rw [LinearMap.map_add]
    rw [(rawFactorPositiveExteriorCanonical (p := p) (R := R) (S := S)
      E n hR hZ T i).map_add]
    rw [(E.levelOf n).d_add, hu, hv]
  have hsmulSrc (b : TruncatedWittVector p n S)
      (u : ⋀[TruncatedWittVector p n S]^(i + 1)
        (rawPDDifferential p hR hZ n)) :
      rawCanonicalDifferential p n hR hZ i (b • u) =
        rawCanonicalMul p n 0 i hR hZ
          (rawCanonicalDifferentialZero p n hR hZ b) u +
            b • rawCanonicalDifferential p n hR hZ i u := by
    unfold rawCanonicalDifferential
    simpa [rawCanonicalDifferential, rawCanonicalDifferentialZero,
      rawCanonicalMul] using
      (pdDeRhamDifferential_smul_leibniz
        (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
        (i + 1) b u)
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P at hu ⊢
    rw [hsmulSrc]
    change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
        E n hR hZ T (i + 1)
        (rawCanonicalMul p n 0 i hR hZ
          (rawCanonicalDifferentialZero p n hR hZ b) u +
          b • rawCanonicalDifferential p n hR hZ i u) =
      (E.levelOf n).d
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
          E n hR hZ T i (b • u))
    rw [LinearMap.map_add, LinearMap.map_smul]
    have hm := rawFactorPositiveDegreeAny_mul_pos E n hR hZ T 0 i
      (rawCanonicalDifferentialZero p n hR hZ b) u
    simp only [rawCanonicalMul] at hm
    rw [hm]
    rw [rawFactorToFunCanonical_map_d_zero E n hR hZ T b, hu]
    rw [← (E.levelOf n).scalar_mul' b]
    rw [(E.levelOf n).d_mul]
    simp only [pow_zero, one_zsmul]
  let G := Set.range (rawExactWedgeCanonical p n hR hZ i)
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    simpa [G, rawExactWedgeCanonical] using
      (@span_pdOmega_exact_eq_top
        (TruncatedWittVector p n R) (TruncatedWittVector p n S)
        _ _ (truncatedWittAlg p hR hZ n) _
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i)
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S) _) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ Submodule.span
      (TruncatedWittVector p n S) G) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'
 -/

/-
theorem rawFactorToFunCanonical_map_d_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) (i : ℕ)
    (x : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        (i + 2) ((rawPDLevel p hR hZ n).d x) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  let P : (rawPDLevel p hR hZ n).P (i + 1) → Prop := fun u =>
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        (i + 2) ((rawPDLevel p hR hZ n).d u) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (rawExactWedge p n i hR hZ g) := by
    intro g
    exact rawFactorToFunCanonical_map_d_exact E n hR hZ T
      (hRel := T.relative n) (hCent := T.central n) (hPD := T.pd n)
      (hAlt := hAltT) i g
  have hzero : P 0 := by
    unfold P
    have hd : (rawPDLevel p hR hZ n).d
        (0 : (rawPDLevel p hR hZ n).P (i + 1)) = 0 :=
      (rawPDLevel p hR hZ n).d_zero
    rw [hd]
    rw [rawFactorToFunCanonical_zero E n hR hZ T (i + 2)]
    rw [rawFactorToFunCanonical_zero E n hR hZ T (i + 1)]
    rw [(E.levelOf n).d_zero]
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [(rawPDLevel p hR hZ n).d_add]
    rw [rawFactorToFunCanonical_add E n hR hZ T (x := u) (y := v)]
    rw [rawFactorToFunCanonical_add E n hR hZ T
      (x := (rawPDLevel p hR hZ n).d u)
      (y := (rawPDLevel p hR hZ n).d v)]
    rw [hu, hv]
    exact (E.levelOf n).d_add _ _ |>.symm
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P at hu ⊢
    have hsmulSrc : (rawPDLevel p hR hZ n).d (b • u) =
        pdOmegaMul (A := TruncatedWittVector p n R)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (i := 1) (j := i + 1)
          (pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u +
          b • pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u := by
      simpa [rawPDLevel] using
        (pdDeRhamDifferential_smul_leibniz
          (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (i + 1) b u)
    change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
        E n hR hZ T (i + 2) ((rawPDLevel p hR hZ n).d (b • u)) = _
    rw [hsmulSrc]
    change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
        E n hR hZ T (i + 2)
        (pdOmegaMul (i := 1) (j := i + 1)
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u +
          b • pdDeRhamDifferential
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) (i + 1) u) =
      (E.levelOf n).d
        (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
          E n hR hZ T (i + 1) (b • u))
    rw [LinearMap.map_add, LinearMap.map_smul]
    have hm := rawFactorToFunCanonical_map_mul_pos E n hR hZ T
      (i := 0) (j := i)
      (x := pdDeRhamDifferential
        (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S)
        (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 b) u
    rw [hm]
    rw [rawFactorToFunCanonical_map_d_zero E n hR hZ T b, hu]
    rw [← (E.levelOf n).scalar_mul' b]
    rw [(E.levelOf n).d_mul]
    simp only [pow_zero, one_zsmul]
  let G : Set ((rawPDLevel p hR hZ n).P (i + 1)) :=
    Set.range (rawExactWedge p n i hR hZ)
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    change Submodule.span (TruncatedWittVector p n S)
        (Set.range (fun g : Fin (i + 1) → TruncatedWittVector p n S =>
          exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
            (fun k => universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k)))) = ⊤
    exact @span_pdOmega_exact_eq_top
      (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      ((rawPDLevel p hR hZ n).P (i + 1))) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ Submodule.span
      (TruncatedWittVector p n S) G) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'
-/

/-! The scalar-multiple closure case for the positive-degree differential
induction.  Keeping it separate makes every source operation live on
`rawPDLevel`'s fixed dependent carrier. -/
theorem rawFactorToFunCanonical_map_d_pos_smul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (b : TruncatedWittVector p n S)
    (u : (rawPDLevel p hR hZ n).P (i + 1))
    (hu : rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 2) ((rawPDLevel p hR hZ n).d u) =
        (E.levelOf n).d
          (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
            (i + 1) u)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 2) ((rawPDLevel p hR hZ n).d (b • u)) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) (b • u)) := by
  rw [rawPDLevel_d_smul hR hZ n i b u]
  rw [rawFactorToFunCanonical_add E n hR hZ T]
  rw [rawFactorToFunCanonical_map_mul_pos E n hR hZ T
    (i := 0) (j := i)
    (x := (rawPDLevel p hR hZ n).d ((rawPDLevel p hR hZ n).scalar b)) u]
  rw [rawFactorToFunCanonical_map_smul_pos E n (i + 1) hR hZ T b
    ((rawPDLevel p hR hZ n).d u)]
  rw [rawFactorToFunCanonical_map_d_scalar_zero E n hR hZ T b, hu]
  rw [rawFactorToFunCanonical_map_smul_pos E n i hR hZ T b u]
  have hs : b • rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 1) u =
      (E.levelOf n).mul ((E.levelOf n).scalar b)
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u) :=
    ((E.levelOf n).scalar_mul' b
      (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        (i + 1) u)).symm
  rw [hs]
  have hd := (E.levelOf n).d_mul ((E.levelOf n).scalar b)
    (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 1) u)
  rw [hd]
  simp only [pow_zero, one_zsmul]
  change (E.levelOf n).mul ((E.levelOf n).d ((E.levelOf n).scalar b))
      (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
        (i + 1) u) +
      b • (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u) = _
  rw [← (E.levelOf n).scalar_mul' b]
  congr 1

theorem rawFactorToFunCanonical_map_d_pos
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P (i + 1)) :
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 2) ((rawPDLevel p hR hZ n).d x) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let hAltT : HasAlternatingMulOrdered (E.levelOf n) :=
    FVProComplex.RelativeDRWTarget.hasAlternatingMulOrdered E hZ T n
  letI : HasAlternatingMulOrdered (E.levelOf n) := hAltT
  let P : (rawPDLevel p hR hZ n).P (i + 1) → Prop := fun u =>
    rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
      (i + 2) ((rawPDLevel p hR hZ n).d u) =
      (E.levelOf n).d
        (rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
          (i + 1) u)
  have hgen : ∀ g : Fin (i + 1) → TruncatedWittVector p n S,
      P (rawExactWedge p n i hR hZ g) := by
    intro g
    exact rawFactorToFunCanonical_map_d_exact E n hR hZ T
      (hRel := T.relative n) (hCent := T.central n) (hPD := T.pd n)
      (hAlt := hAltT) i g
  have hzero : P 0 := by
    unfold P
    have hd : (rawPDLevel p hR hZ n).d
        (0 : (rawPDLevel p hR hZ n).P (i + 1)) = 0 :=
      (rawPDLevel p hR hZ n).d_zero
    rw [hd]
    rw [rawFactorToFunCanonical_zero E n hR hZ T (i + 2)]
    rw [rawFactorToFunCanonical_zero E n hR hZ T (i + 1)]
    exact (E.levelOf n).d_zero.symm
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [(rawPDLevel p hR hZ n).d_add]
    rw [rawFactorToFunCanonical_add E n hR hZ T (x := u) (y := v)]
    rw [rawFactorToFunCanonical_add E n hR hZ T
      (x := (rawPDLevel p hR hZ n).d u)
      (y := (rawPDLevel p hR hZ n).d v)]
    rw [hu, hv]
    exact (E.levelOf n).d_add _ _ |>.symm
  have hsmul : ∀ b : TruncatedWittVector p n S, ∀ u, P u → P (b • u) := by
    intro b u hu
    exact rawFactorToFunCanonical_map_d_pos_smul E n i hR hZ T b u hu
  let G : Set ((rawPDLevel p hR hZ n).P (i + 1)) :=
    Set.range (rawExactWedge p n i hR hZ)
  have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
    change Submodule.span (TruncatedWittVector p n S)
        (Set.range (fun g : Fin (i + 1) → TruncatedWittVector p n S =>
          exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
            (fun k => universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g k)))) = ⊤
    exact @span_pdOmega_exact_eq_top
      (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) i
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
      ((rawPDLevel p hR hZ n).P (i + 1))) := trivial
  have htop' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
    rw [hspan]
    exact htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ Submodule.span
      (TruncatedWittVector p n S) G) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro b u _ hu; exact hsmul b u hu)
    htop'

/-- The genuine raw-level comparison map used before the two quotient descents. -/
noncomputable def rawFactorHom
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    LevelDGA.Hom (rawPDLevel p hR hZ n) (E.levelOf n) where
  toFun := rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T
  map_add := by
    intro i x y
    exact rawFactorToFunCanonical_add E n hR hZ T x y
  map_mul := by
    intro i j x y
    exact rawFactorToFunCanonical_map_mul E n hR hZ T x y
  map_one := by
    simpa [rawFactorToFun, rawFactorToFunCanonical] using
      (rawFactorToFun_map_one E n hR hZ T)
  map_d := by
    intro i x
    cases i with
    | zero =>
        simpa [rawFactorToFunCanonical] using
          (rawFactorToFunCanonical_map_d_zero E n hR hZ T x)
    | succ i =>
        simpa [rawFactorToFunCanonical] using
          (rawFactorToFunCanonical_map_d_pos E n i hR hZ T x)
  map_scalar := by
    intro x
    rfl

@[simp] theorem rawFactorHom_apply
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i x =
      rawFactorToFunCanonical (p := p) (R := R) (S := S) E n hR hZ T i x := rfl

@[simp] theorem rawFactorHom_degree_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : TruncatedWittVector p n S) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun 0 x =
      E.scalar n x := rfl

/-- The coefficient case of the recursive Verschiebung-expression comparison. -/
theorem rawFactorHom_VexprAcc_coeff
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c b : TruncatedWittVector p n S) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun 0
        (evalRawLevel p hR hZ (n + 1) 0
          (VexprAcc p 0 c (.coeff b))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun 0
        (evalRawLevel p hR hZ n 0 (.coeff b))) := by
  change E.scalar (n + 1) (TruncatedWittVector.truncVerschiebung n (c * b)) =
    E.V (c • E.scalar n b)
  rw [← E.scalar_mul' c (E.scalar n b), E.scalar_mul, E.V_scalar]

theorem rawFactorHom_VexprAcc_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c : TruncatedWittVector p n S) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.zero))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i (.zero))) := by
  change rawFactorToFunCanonical E (n + 1) hR hZ T i 0 =
    E.V (c • rawFactorToFunCanonical E n hR hZ T i 0)
  rw [rawFactorToFunCanonical_zero E (n + 1) hR hZ T i,
    rawFactorToFunCanonical_zero E n hR hZ T i, smul_zero]
  exact E.V_zero.symm

theorem rawFactorHom_VexprAcc_neg
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a)) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i a))) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.neg a))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i (.neg a))) := by
  change (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
      (-(evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a))) = _
  rw [(rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_neg, ha]
  rw [evalRawLevel_neg, (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_neg,
    smul_neg]
  exact Eq.symm (FVProComplex.V_neg p E (n := n) (i := i) (c •
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
      (evalRawLevel p hR hZ n i a)))

theorem rawFactorHom_VexprAcc_smul
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c d : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a)) =
      E.V ((c * d) • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i a))) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.smul d a))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i (.smul d a))) := by
  change (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
      (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a)) = _
  rw [ha, evalRawLevel_smul,
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_smul]
  rw [smul_smul]

theorem rawFactorHom_VexprAcc_gen
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c : TruncatedWittVector p n S)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun (q + 1)
        (evalRawLevel p hR hZ (n + 1) (q + 1)
          (VexprAcc p (q + 1) c (.gen g))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        (evalRawLevel p hR hZ n (q + 1) (.gen g))) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  let u : (rawPDLevel p hR hZ (n + 1)).P (q + 1) := by
    simpa only [rawPDLevel] using
      (rawGen (p := p) (R := R) (S := S) hR hZ (n + 1) q
        (fun j => TruncatedWittVector.truncVerschiebung n (g j)))
  change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T q)
      ((TruncatedWittVector.truncVerschiebung n c) •
        u) = _
  rw [LinearMap.map_smul]
  have hleft := rawFactorPositiveDegreeAny_comp_ιMulti
    (p := p) (R := R) (S := S) E (n + 1) hR hZ T (q + 1)
    (fun j => universalPDDerivation
      (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
      (TruncatedWittVector.truncVerschiebung n (g j)))
  have hleft' :
      (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T q) u =
        (E.levelOf (n + 1)).mulOrdered (q + 1) (fun j =>
          rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
            E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
            (T.pd (n + 1))
            (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
              (TruncatedWittVector.truncVerschiebung n (g j)))) := by
    change (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T (q + 1)) u = _
    exact hleft
  rw [hleft']
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let u₀ : (rawPDLevel p hR hZ n).P (q + 1) := by
    simpa only [rawPDLevel] using
      (rawGen (p := p) (R := R) (S := S) hR hZ n q g)
  have hright :
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
          (evalRawLevel p hR hZ n (q + 1) (.gen g)) =
        (E.levelOf n).mulOrdered (q + 1) (fun j =>
          rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
            E n hZ (T.relative n) (T.central n) (T.pd n)
            (universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j))) := by
    rw [rawFactorHom_apply]
    change (rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T q) u₀ = _
    have hr := rawFactorPositiveDegreeAny_comp_ιMulti
      (p := p) (R := R) (S := S) E n hR hZ T (q + 1)
      (fun j => universalPDDerivation
        (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j))
    change (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
      E n hR hZ T (q + 1)) u₀ = _
    exact hr
  rw [hright]
  let hRelN : E.IsRelativeOverWitt n := T.relative n
  let hCentN : E.HasCentralScalars n := T.central n
  let hPDN : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRelS : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCentS : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPDS : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  let fS : TruncatedWittVector p (n + 1) S → E.P (n + 1) 1 := fun x =>
    E.d (E.scalar (n + 1) x)
  let fN : TruncatedWittVector p n S → E.P n 1 := fun x =>
    E.d (E.scalar n x)
  have hf : ∀ (x : TruncatedWittVector p n S),
      E.F (fS (TruncatedWittVector.truncVerschiebung n x)) = fN x := by
    intro x
    dsimp [fS, fN]
    rw [← E.V_scalar]
    exact E.FdV (E.scalar n x)
  have hF : ∀ (k : ℕ) (v : Fin (k + 1) → TruncatedWittVector p n S),
      E.F ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
        fS (TruncatedWittVector.truncVerschiebung n (v j)))) =
      (E.levelOf n).mulOrdered (k + 1) (fun j => fN (v j)) := by
    intro k v
    dsimp [FVProComplex.levelOf]
    induction k with
    | zero =>
        change E.F (fS (TruncatedWittVector.truncVerschiebung n
          (v ⟨0, Nat.zero_lt_one⟩))) = fN (v ⟨0, Nat.zero_lt_one⟩)
        exact hf (v ⟨0, Nat.zero_lt_one⟩)
    | succ k ih =>
        change E.F (E.mul (fS (TruncatedWittVector.truncVerschiebung n
          (v ⟨0, by omega⟩)))
          (show E.P (n + 1) (k + 1) from
            (E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
              fS (TruncatedWittVector.truncVerschiebung n (v j.succ))))) =
          E.mul (fN (v ⟨0, by omega⟩))
            (show E.P n (k + 1) from
              (E.levelOf n).mulOrdered (k + 1) (fun j => fN (v j.succ)))
        rw [E.F_mul, hf]
        exact congrArg (fun z => E.mul (fN (v ⟨0, by omega⟩)) z)
          (ih (fun j => v j.succ))
  have hFq := hF q g
  let η : E.P (n + 1) (q + 1) :=
    (E.levelOf (n + 1)).mulOrdered (q + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
        E (n + 1) hZ hRelS hCentS hPDS
        (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
          (TruncatedWittVector.truncVerschiebung n (g j))))
  let ξ : E.P n (q + 1) :=
    (E.levelOf n).mulOrdered (q + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
        E n hZ hRelN hCentN hPDN
        (universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j)))
  change (TruncatedWittVector.truncVerschiebung n c) • η = E.V (c • ξ)
  have hFq' : E.F η = ξ := by
    simpa only [η, ξ, fS, fN, rawFactorDegreeOneLinear_apply] using hFq
  calc
    (TruncatedWittVector.truncVerschiebung n c) • η =
        E.mul (E.scalar (n + 1) (TruncatedWittVector.truncVerschiebung n c)) η := by
      exact Eq.symm (E.scalar_mul' (n := n + 1) (i := q + 1)
        (TruncatedWittVector.truncVerschiebung n c) η)
    _ = E.mul (E.V (E.scalar n c)) η := by
      rw [E.V_scalar]
    _ = E.V (E.mul (E.scalar n c) (E.F η)) := by
      exact Eq.symm (E.proj (n := n) (i := 0) (j := q + 1)
        (E.scalar n c) η)
    _ = E.V (E.mul (E.scalar n c) ξ) := by rw [hFq']
    _ = E.V (c • ξ) := by
      rw [E.scalar_mul']

theorem rawFactorHom_VexprAcc_add
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (c : TruncatedWittVector p n S)
    (a b : RawFormExpr p R S n i)
    (ha : (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a)) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i a)))
    (hb : (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b)) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i b))) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.add a b))) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i (.add a b))) := by
  change (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
      ((evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a)) +
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b))) = _
  rw [(rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_add, ha, hb]
  rw [evalRawLevel_add, (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_add,
    smul_add]
  exact (E.V_add _ _).symm

/-- The raw comparison map respects the recursive Verschiebung expression. -/
theorem rawFactorHom_VexprAcc_factor
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (e : RawFormExpr p R S n i) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c e)) =
      E.V (c • (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i e)) := by
  induction e generalizing c with
  | zero =>
      exact rawFactorHom_VexprAcc_zero (p := p) E n _ hR hZ T c
  | add a b iha ihb =>
      exact rawFactorHom_VexprAcc_add (p := p) E n _ hR hZ T c a b (iha c) (ihb c)
  | neg a iha =>
      exact rawFactorHom_VexprAcc_neg (p := p) E n _ hR hZ T c a (iha c)
  | smul d a iha =>
      exact rawFactorHom_VexprAcc_smul (p := p) E n _ hR hZ T c d a (iha (c * d))
  | coeff b =>
      exact rawFactorHom_VexprAcc_coeff (p := p) E n hR hZ T c b
  | @gen q g =>
      exact rawFactorHom_VexprAcc_gen (p := p) E n q hR hZ T c g

/-- In particular, the raw factor respects the unweighted expression `Vexpr`. -/
theorem rawFactorHom_Vexpr
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (e : RawFormExpr p R S n i) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) =
      E.V ((rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i e)) := by
  simpa only [Vexpr, one_smul] using
    rawFactorHom_VexprAcc_factor (p := p) E n hR hZ T i 1 e

/-- A commuting triangle at level `n` sends each genuine first-ideal seed to zero. -/
theorem rawFactorHom_stageVerschiebungSeed
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (e : RawFormExpr p R S n i)
    (he : (D.toPreviousLevelData).eval i e = 0) :
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
      (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) = 0 := by
  have hprev : D.factor.toFun i (evalRawLevel p hR hZ n i e) = 0 := by
    exact he
  have hraw :
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        (evalRawLevel p hR hZ n i e) = 0 := by
    rw [← htriangle i (evalRawLevel p hR hZ n i e), hprev, g.map_zero]
  rw [rawFactorHom_Vexpr (p := p) E n i hR hZ T e, hraw]
  change E.V (0 : E.P n i) = 0
  exact E.V_zero

/-- The raw comparison map kills the whole span of the genuine first-level
Verschiebung seeds. -/
theorem rawFactorHom_stageVerschiebungSeeds
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x) :
    ∀ i x,
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x = 0 := by
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      exact rawFactorHom_stageVerschiebungSeed
        (p := p) E n i hR hZ T D g htriangle e e.property
  | zero =>
      exact (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_zero
  | add x y _ _ hx hy =>
      rw [(rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_add,
        hx, hy, add_zero]
  | smul c x _ hx =>
      rw [(rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_smul,
        hx, smul_zero]

/-- The raw comparison map kills the full DGA ideal generated by the first
Verschiebung seeds.  This is the quotient-kernel statement needed before
calling `HomogeneousDGAIdeal.quotientFactor`. -/
theorem rawFactorHom_kills_stageVerschiebungIdeal
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x) :
    LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n + 1)
      (rawPDLevel p hR hZ (n + 1))
      (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T) := by
  let C := rawPDLevel p hR hZ (n + 1)
  let seeds := stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T
  unfold LevelDGA.HomogeneousDGAIdeal.KillsIdeal
  intro i x hx
  change x ∈ I.carrier i at hx
  change LevelDGA.DGAIdealMember C seeds i x at hx
  have hdescent :
      f.toFun i x ∈ (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) (E.levelOf (n + 1))).carrier i := by
    apply LevelDGA.DGAIdealMember_descent seeds
      (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) (E.levelOf (n + 1)))
      (fun j y => f.toFun j y)
    · intro j a b
      exact f.map_add a b
    · intro _ c a
      exact f.map_smul c a
    · intro i j x y
      exact f.map_mul y x
    · intro j a
      exact f.map_d a
    · intro k y hy
      have hy' := rawFactorHom_stageVerschiebungSeeds
        (p := p) E n hR hZ T D g htriangle k y hy
      exact hy'
    · exact hx
  simpa [f, rawFactorHom, LevelDGA.HomogeneousDGAIdeal.zeroIdeal] using hdescent

/-- The first quotient factor obtained from the genuine ideal-killing proof. -/
noncomputable def rawFactorHom_overlineFactor
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x) :
    LevelDGA.Hom (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
      (E.levelOf (n + 1)) := by
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1)) I f
    (rawFactorHom_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle)

theorem rawFactorHom_overlineFactor_comp
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i
      ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x) =
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T)
    (rawFactorHom_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle) (i := i) x

/-- Base case for the commuting triangle: at level zero the recursive
previous factor is the identity on the raw level. -/
theorem rawFactorHom_base_triangle
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    ∀ j x,
      (rawFactorHom (p := p) (R := R) (S := S) E 0 hR hZ T).toFun j
          ((basePreviousLevelFactorData hR hZ).factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E 0 hR hZ T).toFun j x := by
  intro j x
  rfl

/-- The first quotient factor transports the recursively defined
Verschiebung to the target Verschiebung, provided the previous triangle is
known. -/
theorem rawFactorHom_overlineFactor_stageV
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (i : ℕ) (x : D.level.P i) :
    (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x) =
      E.V (g.toFun i x) := by
  let e := stageChooseExpr p hR hZ n i D.toPreviousLevelData x
  have he : D.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ n i D.toPreviousLevelData x
  rw [stageVerschiebungMap_eq p hR hZ n i D.toPreviousLevelData e x he]
  unfold stageVgenClass
  have hfactor := rawFactorHom_overlineFactor_comp
    (p := p) E n hR hZ T D g htriangle i
    (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))
  have hfactor' :
      (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i
            (evalRaw p hR hZ (n + 1) i (Vexpr p i e))) =
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
          (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) := by
    convert hfactor using 1 <;> rfl
  rw [hfactor']
  have hv := rawFactorHom_Vexpr (p := p) E n i hR hZ T e
  have hv' :
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i
          (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) =
        E.V ((rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          (evalRawLevel p hR hZ n i e)) := by
    convert hv using 1 <;> rfl
  rw [hv']
  have hcomp :
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          (evalRawLevel p hR hZ n i e) = g.toFun i x := by
    rw [← htriangle i (evalRawLevel p hR hZ n i e)]
    rw [← D.eval_eq, he]
  rw [hcomp]

/-- Generic same-level closure lemma for the second quotient.  Once the
projection-formula seed computation is supplied, this performs the complete
`DGAIdealMember` induction needed to descend a `LevelDGA.Hom` through J. -/
theorem levelDGAHom_kills_projectionFormulaIdeal_of_seeds
    {S : Type v} [CommRing S]
    {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    {D : LevelDGA p S (n + 1)}
    (f : LevelDGA.Hom overline D)
    (hseeds : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap k → f.toFun k x = 0) :
    LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n + 1)
      overline (projectionFormulaIdeal p overline raw Vmap Fmap) f := by
  unfold LevelDGA.HomogeneousDGAIdeal.KillsIdeal
  intro i x hx
  change LevelDGA.DGAIdealMember overline
    (projRelSeeds p overline raw Vmap Fmap) i x at hx
  have hdescent :
      f.toFun i x ∈ (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) D).carrier i := by
    apply LevelDGA.DGAIdealMember_descent
      (projRelSeeds p overline raw Vmap Fmap)
      (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) D)
      (fun j y => f.toFun j y)
    · intro j a b
      exact f.map_add a b
    · intro _ c a
      exact f.map_smul c a
    · intro i j x y
      exact f.map_mul y x
    · intro j a
      exact f.map_d a
    · intro k y hy
      simpa [LevelDGA.HomogeneousDGAIdeal.zeroIdeal] using hseeds k y hy
    · exact hx
  simpa [LevelDGA.HomogeneousDGAIdeal.zeroIdeal] using hdescent

/-- The projection-formula calculation for one J seed.  The two triangle
equations are stated explicitly so this lemma can be instantiated by the
recursive successor construction without hiding any compatibility claim. -/
theorem levelDGAHom_projectionFormula_seeds_zero
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (f : LevelDGA.Hom overline (E.levelOf (n + 1)))
    (g : LevelDGA.Hom raw (E.levelOf n))
    (hV : ∀ k x, f.toFun k (Vmap k x) = E.V (g.toFun k x))
    (hF : ∀ j x, g.toFun j (Fmap j x) = E.F (f.toFun j x)) :
    ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap k → f.toFun k x = 0 := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, ω, η, rfl⟩
      let hjk : j + (k - j) = k := by omega
      have hcast {a b : ℕ} (h : a = b) (z : overline.P a) :
          f.toFun b (cast (congrArg overline.P h) z) =
            cast (congrArg (E.P (n + 1)) h) (f.toFun a z) := by
        cases h
        rfl
      have hfirst :
          f.toFun k
              (cast (congrArg overline.P hjk)
                (Vmap (j + (k - j)) (raw.mul ω (Fmap j η)))) =
            cast (congrArg (E.P (n + 1)) hjk)
              (E.V (E.mul (g.toFun (k - j) ω) (E.F (f.toFun j η)))) := by
        have hgm :
            E.V (g.toFun (j + (k - j)) (raw.mul ω (Fmap j η))) =
              E.V (E.mul (g.toFun (k - j) ω)
                (g.toFun j (Fmap j η))) := by
          simpa only [FVProComplex.levelOf] using congrArg
            (fun z : E.P n (j + (k - j)) =>
              E.V (n := n) (i := j + (k - j)) z)
            (g.map_mul ω (Fmap j η))
        rw [hcast hjk]
        rw [hV]
        rw [hgm]
        rw [hF]
      have hsecond :
          f.toFun k
              (cast (congrArg overline.P hjk)
                (overline.mul (Vmap (k - j) ω) η)) =
            cast (congrArg (E.P (n + 1)) hjk)
              (E.mul (E.V (g.toFun (k - j) ω)) (f.toFun j η)) := by
        have hfm :
            f.toFun (j + (k - j)) (overline.mul (Vmap (k - j) ω) η) =
              E.mul (f.toFun (k - j) (Vmap (k - j) ω)) (f.toFun j η) := by
          simpa only [FVProComplex.levelOf] using
            f.map_mul (Vmap (k - j) ω) η
        rw [hcast hjk]
        rw [hfm]
        rw [hV]
      rw [f.map_sub, hfirst, hsecond]
      exact sub_eq_zero.mpr <| congrArg
        (fun z => cast (congrArg (E.P (n + 1)) hjk) z)
        (E.proj (g.toFun (k - j) ω) (f.toFun j η))
  | zero =>
      exact f.map_zero
  | add x y _ _ hx hy =>
      rw [f.map_add, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [f.map_smul, hx, smul_zero]

/-- Full second-ideal descent from the two target compatibility triangles. -/
theorem levelDGAHom_kills_projectionFormulaIdeal
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (f : LevelDGA.Hom overline (E.levelOf (n + 1)))
    (g : LevelDGA.Hom raw (E.levelOf n))
    (hV : ∀ k x, f.toFun k (Vmap k x) = E.V (g.toFun k x))
    (hF : ∀ j x, g.toFun j (Fmap j x) = E.F (f.toFun j x)) :
    LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n + 1)
      overline (projectionFormulaIdeal p overline raw Vmap Fmap) f := by
  exact levelDGAHom_kills_projectionFormulaIdeal_of_seeds
    overline raw Vmap Fmap f
    (levelDGAHom_projectionFormula_seeds_zero
      (p := p) E n overline raw Vmap Fmap f g hV hF)

/-- The genuine second quotient factor, parameterized only by the two
compatibility triangles that make its defining ideal vanish. -/
noncomputable def levelDGAHom_projectionFormulaFactor
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (f : LevelDGA.Hom overline (E.levelOf (n + 1)))
    (g : LevelDGA.Hom raw (E.levelOf n))
    (hV : ∀ k x, f.toFun k (Vmap k x) = E.V (g.toFun k x))
    (hF : ∀ j x, g.toFun j (Fmap j x) = E.F (f.toFun j x)) :
    LevelDGA.Hom (finalLevel p overline raw Vmap Fmap)
      (E.levelOf (n + 1)) := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline raw Vmap Fmap) f
    (levelDGAHom_kills_projectionFormulaIdeal
      (p := p) E n overline raw Vmap Fmap f g hV hF)

/-- Quotient-induction transport for the missing Frobenius triangle.  It
isolates the only raw-level compatibility still needed by the successor
construction from the routine passage through the first quotient. -/
theorem levelDGAHom_frobenius_triangle_of_firstQuotient
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (C : LevelDGA p S (n + 1))
    (I : LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    (raw : LevelDGA p S n)
    (Fbar : LevelDGA.FrobeniusCrossAlgebraMap I.quotientLevel raw)
    (Fraw : LevelDGA.FrobeniusCrossAlgebraMap C raw)
    (f : LevelDGA.Hom I.quotientLevel (E.levelOf (n + 1)))
    (g : LevelDGA.Hom raw (E.levelOf n))
    (rawMap : ∀ j, C.P j → E.P (n + 1) j)
    (Hraw : ∀ j (x : C.P j),
      f.toFun j (I.quotientHom.toFun j x) = rawMap j x)
    (hFbar : ∀ j (x : C.P j),
      Fbar.toFun j (I.quotientHom.toFun j x) = Fraw.toFun j x)
    (hFraw : ∀ j (x : C.P j),
      g.toFun j (Fraw.toFun j x) = E.F (rawMap j x)) :
    ∀ j (x : I.quotientLevel.P j),
      g.toFun j (Fbar.toFun j x) = E.F (f.toFun j x) := by
  intro j x
  induction x using Quotient.inductionOn with
  | h a =>
      change g.toFun j (Fbar.toFun j (I.quotientHom.toFun j a)) =
        E.F (f.toFun j (I.quotientHom.toFun j a))
      rw [hFbar j a, hFraw j a, Hraw j a]

/-! ## Parameterized second quotient factor and uniqueness (R7)

These avoid waiting on a concrete frobeniusDegreeOneData'.  The second
quotient factor is obtained from the already-proved generic
levelDGAHom_projectionFormulaFactor once a Frobenius triangle hF on the
overline factor is supplied.  Uniqueness uses the two
quotientFactor_unique APIs, not Subsingleton.elim on Hom. -/

/-- First-quotient uniqueness: any Hom out of the overline level whose
composite with the Verschiebung quotient recovers 
rawFactorHom equals

rawFactorHom_overlineFactor. -/
theorem rawFactorHom_overlineFactor_unique
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (h : LevelDGA.Hom (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
      (E.levelOf (n + 1)))
    (hh : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      h.toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x) =
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x) :
    ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      h.toFun i x =
        (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_unique
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
    (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T)
    (rawFactorHom_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle) h hh

/-- The second quotient factor through J, parameterized by an arbitrary
overline Frobenius Fmap and the matching target triangle hF.  This is
the honest R7 finalFactor that does not require constructing
frobeniusDegreeOneData'. -/
noncomputable def rawFactorHom_finalFactor
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x)) :
    LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        Fmap)
      (E.levelOf (n + 1)) :=
  levelDGAHom_projectionFormulaFactor E n
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap
    (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle) g
    (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle) hF

/-- finalFactor composed with the J-quotient recovers the overline factor. -/
theorem rawFactorHom_finalFactor_comp
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (i : Nat) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i) :
    (rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
      ((finalQuotHom p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i x) =
      (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i x := by
  let overline := stageOverlineLevel p hR hZ n D.toPreviousLevelData
  let Vmap := stageVerschiebungMap p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle
  let hkill : LevelDGA.HomogeneousDGAIdeal.KillsIdeal
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fmap) f :=
    levelDGAHom_kills_projectionFormulaIdeal E n
      overline D.level Vmap Fmap f g
      (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle) hF
  change
    (LevelDGA.HomogeneousDGAIdeal.quotientFactor
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fmap) f hkill).toFun i
      ((LevelDGA.HomogeneousDGAIdeal.quotientHom
        (p := p) (S := S) (n := n + 1) overline
        (projectionFormulaIdeal p overline D.level Vmap Fmap)).toFun i x) =
      f.toFun i x
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline D.level Vmap Fmap) f hkill x

/-- finalFactor_V: Verschiebung triangle after the second quotient. -/
theorem rawFactorHom_finalFactor_V
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (i : Nat) (x : D.level.P i) :
    (rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
      ((finalQuotHom p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)) =
      E.V (g.toFun i x) := by
  rw [rawFactorHom_finalFactor_comp E n hR hZ T D g htriangle Fmap hF i
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)]
  exact rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle i x

/-- finalFactor_F: Frobenius triangle after the second quotient. -/
theorem rawFactorHom_finalFactor_F
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (j : Nat) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j) :
    g.toFun j (Fmap j x) =
      E.F ((rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun j
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun j
          x)) := by
  rw [rawFactorHom_finalFactor_comp E n hR hZ T D g htriangle Fmap hF j x]
  exact hF j x

/-- Second-quotient uniqueness: any Hom out of the final level whose
composite with the J-quotient recovers the overline factor equals

rawFactorHom_finalFactor. -/
theorem rawFactorHom_finalFactor_unique
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (h : LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        Fmap)
      (E.levelOf (n + 1)))
    (hh : ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      h.toFun i
          ((finalQuotHom p
            (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
            (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun
            i x) =
        (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          i x) :
    ∀ i (x : (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        Fmap).P i),
      h.toFun i x =
        (rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i x := by
  let overline := stageOverlineLevel p hR hZ n D.toPreviousLevelData
  let Vmap := stageVerschiebungMap p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle
  let hkill : LevelDGA.HomogeneousDGAIdeal.KillsIdeal
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fmap) f :=
    levelDGAHom_kills_projectionFormulaIdeal E n
      overline D.level Vmap Fmap f g
      (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle) hF
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_unique
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline D.level Vmap Fmap) f hkill h hh

/-- Bundled R7 uniqueness name: agreement on both quotient projections forces
equality with 
rawFactorHom_finalFactor. -/
theorem finalFactor_unique
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (h : LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        Fmap)
      (E.levelOf (n + 1)))
    (hh : ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      h.toFun i
          ((finalQuotHom p
            (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
            (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun
            i x) =
        (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          i x) :
    ∀ i (x : (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        Fmap).P i),
      h.toFun i x =
        (rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i x :=
  rawFactorHom_finalFactor_unique E n hR hZ T D g htriangle Fmap hF h hh

/-- finalFactor composed through both quotients recovers 
rawFactorHom. -/
theorem rawFactorHom_finalFactor_raw_comp
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (i : Nat) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
      ((finalQuotHom p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
        ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)) =
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x := by
  rw [rawFactorHom_finalFactor_comp E n hR hZ T D g htriangle Fmap hF i
    ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)]
  exact rawFactorHom_overlineFactor_comp E n hR hZ T D g htriangle i x

/-- overlineFactor_R: restriction triangle after the first quotient.
Parameterized by the raw restriction law `hRraw` (for
`RelativeDRWTargetWithRestriction` targets this is `rawFactorHom_restriction`). -/
theorem rawFactorHom_overlineFactor_R
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (hRraw : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
          i x))
    (i : Nat) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun i
        ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)) := by
  rw [rawFactorHom_overlineFactor_comp E n hR hZ T D g htriangle i x]
  exact hRraw i x

/-- finalFactor_R: restriction triangle after both quotients.
Parameterized like F/V by `Fmap`/`hF`, plus the raw restriction law `hRraw`. -/
theorem rawFactorHom_finalFactor_R
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (hRraw : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
          i x))
    (i : Nat) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) := by
  rw [rawFactorHom_finalFactor_raw_comp E n hR hZ T D g htriangle Fmap hF i x]
  exact hRraw i x

/-- Bundled R7 restriction name: agreement after both quotients. -/
theorem finalFactor_R
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (hRraw : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
          i x))
    (i : Nat) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) :=
  rawFactorHom_finalFactor_R E n hR hZ T D g htriangle Fmap hF hRraw i x

/-- Same restriction triangle, expressed through the previous-level factor `g`
via `htriangle`. -/
theorem rawFactorHom_finalFactor_R_via_g
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun
          j x))
    (hRraw : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
          i x))
    (i : Nat) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    g.toFun i (D.factor.toFun i ((rawRestrictionCross p hR hZ n).toFun i x)) =
      E.R ((rawFactorHom_finalFactor E n hR hZ T D g htriangle Fmap hF).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) := by
  rw [htriangle i ((rawRestrictionCross p hR hZ n).toFun i x)]
  exact rawFactorHom_finalFactor_R E n hR hZ T D g htriangle Fmap hF hRraw i x

end

end DRW
