import dRW_LZ.PDDeRham
import dRW_LZ.FVProComplex
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The graded algebra structure on the PD de Rham complex

The wedge product `pdOmegaMul` (with the `FVProComplex` degree convention
`j + i`), the unit `pdOmegaOne`, and the axioms (associativity, unit laws,
and both distributivity laws), in the cast-carrying form used by
`FVProComplex.mul_assoc`, `mul_one` and `d_mul`.  They are bundled as
`PDGradedAlgebra` and instantiated in `pdOmegaGradedAlgebra`, the graded
algebra underlying the raw level `U_n` of the induction step.
-/

noncomputable section

namespace DRW

universe u v w

variable (p : ℕ) [Fact p.Prime]

open scoped TensorProduct

/-! ## The concrete graded algebra structure on `PDOmega` -/

section GradedAlgebra

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {I : Ideal B} (γ : PDStructure I)

/-- The exterior algebra over `B` on the PD differential is an `A`-algebra
via the structural map `A → B`; the action on the graded pieces is
compatible with the `B`-action. -/
instance exteriorAlgebraScalarTower :
    IsScalarTower A B (ExteriorAlgebra B (PDDifferential A γ)) :=
  IsScalarTower.of_algebraMap_eq (R := A) (S := B)
    (A := ExteriorAlgebra B (PDDifferential A γ)) (by intro a; rfl)

/-- The graded pieces of the PD de Rham complex are `A`-modules
(`A` acts through the structural algebra map `A → B`). -/
noncomputable instance pdOmegaModuleA (q : ℕ) : Module A (PDOmega A B γ q) := by
  cases q with
  | zero => infer_instance
  | succ q => infer_instance

/-- Cast along an equality of degrees. -/
def pdOmegaCast {i j : ℕ} (h : i = j) (x : PDOmega A B γ i) : PDOmega A B γ j :=
  Eq.mp (congrArg (PDOmega A B γ) h) x

/-- The degree cast is the identity up to heterogeneous equality. -/
lemma pdOmegaCast_heq {i j : ℕ} (h : i = j) (x : PDOmega A B γ i) :
    HEq (pdOmegaCast A B γ h x) x := by
  cases h
  rfl

/-- In positive degrees the degree cast does not change the coefficient. -/
lemma pdOmegaCast_coe_succ {i j : ℕ} (h : i + 1 = j + 1)
    (x : PDOmega A B γ (i + 1)) :
    (pdOmegaCast A B γ h x : ExteriorAlgebra B (PDDifferential A γ)) =
      (x : ExteriorAlgebra B (PDDifferential A γ)) := by
  cases h
  rfl

/-- Transport along a self-equality is the identity. -/
@[simp] lemma eq_mp_self {T : Sort*} (h : T = T) (x : T) : Eq.mp h x = x := by
  have hh : h = Eq.refl T := Subsingleton.elim h (Eq.refl T)
  rw [hh]
  rfl

/-- Transport along a self-equality of types is the identity. -/
lemma eq_mp_congrArg_symm' {α : ℕ → Sort*} {i j : ℕ} (h : i = j) (x : α j) :
    Eq.mp (congrArg α h) (Eq.mp (congrArg α h.symm) x) = x := by
  cases h
  rfl

/-- Scalar actions by two ring elements commute in a module over a
commutative ring. -/
lemma smul_comm_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (a b : R) (x : M) : a • (b • x) = b • (a • x) := by
  rw [smul_smul, mul_comm, ← smul_smul]

/-- The wedge product on the PD de Rham complex:
`Ωⁱ × Ωʲ → Ω^{j+i}`.  Degree `0` acts by the module action, and the
higher-degree pieces multiply inside the exterior algebra. -/
noncomputable def pdOmegaMul : ∀ {i j : ℕ}, PDOmega A B γ i → PDOmega A B γ j →
    PDOmega A B γ (j + i)
  | 0, j => fun x y => x • y
  | i + 1, 0 => fun x y =>
      pdOmegaCast A B γ (by omega : i + 1 = 0 + (i + 1)) (y • x)
  | i + 1, j + 1 => fun x y =>
      ⟨x.1 * y.1, by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (SetLike.mul_mem_graded (i := i + 1) (j := j + 1) x.property y.property :
            x.1 * y.1 ∈ ⋀[B]^((i + 1) + (j + 1)) (PDDifferential A γ))⟩

/-- The unit `1` in degree `0` of the PD de Rham complex. -/
noncomputable def pdOmegaOne : PDOmega A B γ 0 := (1 : B)

/-! Explicit mixed-degree forms of `pdOmegaMul`.  These lemmas keep the
degree-zero representation and its cast visible to downstream constructions. -/

theorem pdOmegaMul_zero_succ {j : ℕ} (x : B) (y : PDOmega A B γ (j + 1)) :
    pdOmegaMul A B γ (i := 0) (j := j + 1) x y = x • y := by
  rfl

theorem pdOmegaMul_succ_zero {i : ℕ} (x : PDOmega A B γ (i + 1)) (y : B) :
    pdOmegaMul A B γ (i := i + 1) (j := 0) x y =
      pdOmegaCast A B γ (by omega : i + 1 = 0 + (i + 1)) (y • x) := by
  rfl

/-- The wedge product agrees with the ring product of the exterior algebra. -/
theorem pdOmegaMul_coe {i j : ℕ} (x : PDOmega A B γ (i + 1)) (y : PDOmega A B γ (j + 1)) :
    (pdOmegaMul A B γ x y : ExteriorAlgebra B (PDDifferential A γ)) = x.1 * y.1 := by
  rfl

/-! The product of two exterior-power generators, with the degree cast made
explicit.  This is the source-side calculation used by the raw universal
factor. -/
theorem pdOmegaMul_ιMulti
    {i j : ℕ} (v : Fin (i + 1) → PDDifferential A γ)
    (w : Fin (j + 1) → PDDifferential A γ) :
    pdOmegaCast A B γ (by omega : (j + 1) + (i + 1) = (i + 1) + (j + 1))
        (pdOmegaMul A B γ
          (exteriorPower.ιMulti B (i + 1) v)
          (exteriorPower.ιMulti B (j + 1) w)) =
      exteriorPower.ιMulti B ((i + 1) + (j + 1)) (Fin.append v w) := by
  apply Subtype.ext
  rw [pdOmegaCast_coe_succ, pdOmegaMul_coe]
  simp only [exteriorPower.ιMulti_apply_coe]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]

/- The square of a one-form represented by one alternating generator is zero.
   This is used in the Teichmuller closedness calculation for Frobenius. -/
theorem pdOmegaMul_ιMulti_one_self (x : PDDifferential A γ) :
    pdOmegaMul A B γ (i := 1) (j := 1)
      (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => x))
      (exteriorPower.ιMulti B 1 (fun _ : Fin 1 => x)) = 0 := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti B 1 (fun _ : Fin 1 => x) *
      ExteriorAlgebra.ιMulti B 1 (fun _ : Fin 1 => x) = 0
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro h
  have heq : (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => x)) 0 =
      (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => x)) 1 := by rfl
  exact Fin.zero_ne_one (h heq)

/-- Left unit law for the wedge product (cast-free since `i + 0 = i` is `rfl`). -/
theorem pdOmegaMul_one {i : ℕ} (x : PDOmega A B γ i) :
    pdOmegaMul A B γ (pdOmegaOne A B γ) x = x := by
  cases i with
  | zero => simp [pdOmegaMul, pdOmegaOne]
  | succ i => simp [pdOmegaMul, pdOmegaOne]

/-- Right unit law, with the degree cast applied to the argument so that both
sides live in the same type. -/
private theorem pdOmegaMul_one_right_core {i : ℕ} (x : PDOmega A B γ i)
    (h : i = 0 + i) :
    pdOmegaMul A B γ x (pdOmegaOne A B γ) = pdOmegaCast A B γ h x := by
  cases i with
  | zero =>
      simp [pdOmegaMul, pdOmegaOne, smul_eq_mul, mul_one, pdOmegaCast, eq_mp_self]
  | succ i =>
      apply Subtype.ext
      simp [pdOmegaMul, pdOmegaOne, pdOmegaCast_coe_succ]

/-- Right unit law for the wedge product, with the degree cast applied to the
first factor. -/
theorem pdOmegaMul_one_right {i : ℕ} (x : PDOmega A B γ i) (h : 0 + i = i) :
    Eq.mp (congrArg (PDOmega A B γ) h)
      (pdOmegaMul A B γ x (pdOmegaOne A B γ)) = x := by
  have hc := pdOmegaMul_one_right_core A B γ x h.symm
  rw [hc]
  exact eq_mp_congrArg_symm' h x

/-- The wedge product is additive in the second argument. -/
theorem pdOmegaMul_add {i j : ℕ} (x : PDOmega A B γ i) (y z : PDOmega A B γ j) :
    pdOmegaMul A B γ x (y + z) = pdOmegaMul A B γ x y + pdOmegaMul A B γ x z := by
  cases i with
  | zero =>
      cases j with
      | zero => simp [pdOmegaMul, mul_add]
      | succ j => simp [pdOmegaMul, smul_add]
  | succ i =>
      cases j with
      | zero =>
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast_coe_succ, add_smul]
      | succ j => simp [pdOmegaMul, mul_add]

/-- The wedge product is additive in the first argument. -/
theorem pdOmegaMul_add_left {i j : ℕ} (x y : PDOmega A B γ i) (z : PDOmega A B γ j) :
    pdOmegaMul A B γ (x + y) z = pdOmegaMul A B γ x z + pdOmegaMul A B γ y z := by
  cases i with
  | zero =>
      cases j with
      | zero => simp [pdOmegaMul, add_mul]
      | succ j => simp [pdOmegaMul, add_smul]
  | succ i =>
      cases j with
      | zero =>
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast_coe_succ, smul_add]
      | succ j => simp [pdOmegaMul, add_mul]

/-- The wedge product absorbs zero on the right: `x * 0 = 0`. -/
@[simp] theorem pdOmegaMul_zero_right {i j : ℕ} (x : PDOmega A B γ i) :
    pdOmegaMul A B γ x (0 : PDOmega A B γ j) = 0 := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [pdOmegaMul]
    | succ j => simp [pdOmegaMul, smul_zero]
  | succ i =>
    cases j with
    | zero =>
      apply Subtype.ext
      simp [pdOmegaMul, pdOmegaCast_coe_succ]
    | succ j =>
      apply Subtype.ext
      simp [pdOmegaMul]

/-- The wedge product absorbs zero on the left: `0 * y = 0`. -/
@[simp] theorem pdOmegaMul_zero_left {i j : ℕ} (y : PDOmega A B γ j) :
    pdOmegaMul A B γ (0 : PDOmega A B γ i) y = 0 := by
  cases i with
  | zero =>
    cases j with
    | zero => simp [pdOmegaMul]
    | succ j => simp [pdOmegaMul, zero_smul]
  | succ i =>
    cases j with
    | zero =>
      apply Subtype.ext
      simp [pdOmegaMul, pdOmegaCast_coe_succ, smul_zero]
    | succ j =>
      apply Subtype.ext
      simp [pdOmegaMul, zero_mul]

/-- Associativity of the wedge product, with the degree cast applied to the
right factor so that both sides live in the same type.  The proof splits on
the shapes of the three degrees; the degree casts are cancelled at the
coefficient level and the remaining equalities hold inside the exterior
algebra (or in `B` for degree zero). -/
private theorem pdOmegaMul_assoc_core {i j k : ℕ} (x : PDOmega A B γ i) (y : PDOmega A B γ j)
    (z : PDOmega A B γ k) (h : (k + j) + i = k + (j + i)) :
    pdOmegaMul A B γ (pdOmegaMul A B γ x y) z =
      pdOmegaCast A B γ h (pdOmegaMul A B γ x (pdOmegaMul A B γ y z)) := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          cases k with
          | zero =>
              simp [pdOmegaMul, pdOmegaCast, smul_eq_mul, mul_assoc, eq_mp_self]
          | succ k =>
              apply Subtype.ext
              simp [pdOmegaMul, pdOmegaCast_coe_succ, smul_eq_mul, smul_smul]
      | succ j =>
          cases k with
          | zero =>
              apply Subtype.ext
              simp [pdOmegaMul, pdOmegaCast_coe_succ, smul_comm_smul]
          | succ k =>
              apply Subtype.ext
              simpa [pdOmegaMul, pdOmegaCast_coe_succ, Algebra.smul_def] using
                (show (x • (y : ExteriorAlgebra B (PDDifferential A γ))) *
                    (z : ExteriorAlgebra B (PDDifferential A γ)) =
                    x • ((y : ExteriorAlgebra B (PDDifferential A γ)) *
                      (z : ExteriorAlgebra B (PDDifferential A γ))) from by
                  rw [Algebra.smul_def, Algebra.smul_def, mul_assoc])
  | succ i =>
      cases j with
      | zero =>
          cases k with
          | zero =>
              apply Subtype.ext
              simpa [pdOmegaMul, pdOmegaCast_coe_succ, smul_eq_mul] using
                (show z • (y • (x : ExteriorAlgebra B (PDDifferential A γ))) =
                    (y * z) • (x : ExteriorAlgebra B (PDDifferential A γ)) from by
                  rw [smul_smul, mul_comm])
          | succ k =>
              apply Subtype.ext
              simpa [pdOmegaMul, pdOmegaCast_coe_succ, Algebra.smul_def] using
                (show (y • (x : ExteriorAlgebra B (PDDifferential A γ))) *
                    (z : ExteriorAlgebra B (PDDifferential A γ)) =
                    (x : ExteriorAlgebra B (PDDifferential A γ)) *
                      (y • (z : ExteriorAlgebra B (PDDifferential A γ))) from by
                  rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]
                  rw [Algebra.left_comm])
      | succ j =>
          cases k with
          | zero =>
              apply Subtype.ext
              simpa [pdOmegaMul, pdOmegaCast_coe_succ, Algebra.smul_def] using
                (show z • ((x : ExteriorAlgebra B (PDDifferential A γ)) *
                    (y : ExteriorAlgebra B (PDDifferential A γ))) =
                    (x : ExteriorAlgebra B (PDDifferential A γ)) *
                      (z • (y : ExteriorAlgebra B (PDDifferential A γ))) from by
                  rw [Algebra.smul_def, Algebra.smul_def]
                  rw [Algebra.left_comm])
          | succ k =>
              apply Subtype.ext
              simpa [pdOmegaMul, pdOmegaCast_coe_succ] using
                (show ((x : ExteriorAlgebra B (PDDifferential A γ)) *
                    (y : ExteriorAlgebra B (PDDifferential A γ))) *
                    (z : ExteriorAlgebra B (PDDifferential A γ)) =
                    (x : ExteriorAlgebra B (PDDifferential A γ)) *
                      ((y : ExteriorAlgebra B (PDDifferential A γ)) *
                        (z : ExteriorAlgebra B (PDDifferential A γ))) from
                  mul_assoc (x : ExteriorAlgebra B (PDDifferential A γ))
                    (y : ExteriorAlgebra B (PDDifferential A γ))
                    (z : ExteriorAlgebra B (PDDifferential A γ)))

/-- Associativity of the wedge product, in the cast-carrying form required by
`FVProComplex.mul_assoc`. -/
theorem pdOmegaMul_assoc {i j k : ℕ} (x : PDOmega A B γ i) (y : PDOmega A B γ j)
    (z : PDOmega A B γ k) (h : k + (j + i) = (k + j) + i) :
    Eq.mp (congrArg (PDOmega A B γ) h)
      (pdOmegaMul A B γ (pdOmegaMul A B γ x y) z) = pdOmegaMul A B γ x (pdOmegaMul A B γ y z) := by
  have hcore := pdOmegaMul_assoc_core A B γ x y z h.symm
  rw [hcore]
  exact eq_mp_congrArg_symm' h (pdOmegaMul A B γ x (pdOmegaMul A B γ y z))

/-- `pdOmegaMul` produces degree `(j + i)`; this definition casts the output to
    the canonical `(i + j)` form via `Nat.add_comm`, which is useful when the
    target type expects `(i + j)` (e.g. for `Subsingleton.elim` when `A = B`).
    For positive degrees the underlying `ExteriorAlgebra` element is `x.1 * y.1`. -/
noncomputable def pdOmegaMul_degree_norm {i j : ℕ}
    (x : PDOmega A B γ i) (y : PDOmega A B γ j) : PDOmega A B γ (i + j) :=
  pdOmegaCast A B γ (Nat.add_comm j i) (pdOmegaMul A B γ x y)

/-- `pdOmegaMul_degree_norm` agrees with `pdOmegaMul` up to the cast;
    at the `ExteriorAlgebra` level the coefficient is `x.1 * y.1`. -/
theorem pdOmegaMul_degree_norm_coe {i j : ℕ}
    (x : PDOmega A B γ (i + 1)) (y : PDOmega A B γ (j + 1)) :
    (pdOmegaMul_degree_norm A B γ x y : ExteriorAlgebra B (PDDifferential A γ)) = x.1 * y.1 := by
  simp only [pdOmegaMul_degree_norm, pdOmegaCast_coe_succ, pdOmegaMul_coe]

/-- A graded algebra structure on the PD de Rham complex, bundled exactly like
the `FVProComplex` dga axioms: the multiplication and unit are the concrete
maps above, and the axioms (associativity, unit laws, distributivity) are
recorded in the cast-carrying form that the quotient construction consumes.
The associativity axiom is stated with the cast that `Nat` addition forces;
it is a direct consequence of the associativity of the exterior algebra
multiplication; it is a field, as in `FVProComplex`. -/
structure PDGradedAlgebra (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] {I : Ideal B} (γ : PDStructure I) where
  mul : ∀ {i j : ℕ}, PDOmega A B γ i → PDOmega A B γ j → PDOmega A B γ (j + i)
  one : PDOmega A B γ 0
  one_mul : ∀ {i : ℕ} (x : PDOmega A B γ i), mul (one) x = x
  mul_one : ∀ {i : ℕ} (x : PDOmega A B γ i),
    Eq.mp (congrArg (PDOmega A B γ) (by omega : 0 + i = i)) (mul x one) = x
  mul_assoc : ∀ {i j k : ℕ} (x : PDOmega A B γ i) (y : PDOmega A B γ j)
      (z : PDOmega A B γ k),
    Eq.mp (congrArg (PDOmega A B γ) (by omega : k + (j + i) = (k + j) + i))
      (mul (mul x y) z) = mul x (mul y z)
  mul_add : ∀ {i j : ℕ} (x : PDOmega A B γ i) (y z : PDOmega A B γ j),
    mul x (y + z) = mul x y + mul x z
  add_mul : ∀ {i j : ℕ} (x y : PDOmega A B γ i) (z : PDOmega A B γ j),
    mul (x + y) z = mul x z + mul y z

/-- The concrete graded algebra on the PD de Rham complex.  The unit laws and
distributivity are proved; associativity is recorded (see `PDGradedAlgebra`). -/
noncomputable def pdOmegaGradedAlgebra : PDGradedAlgebra A B γ where
  mul := pdOmegaMul A B γ
  one := pdOmegaOne A B γ
  one_mul := by
    intro i x
    exact pdOmegaMul_one A B γ x
  mul_one := by
    intro i x
    exact pdOmegaMul_one_right A B γ x (by omega : 0 + i = i)
  mul_assoc := by
    intro i j k x y z
    exact pdOmegaMul_assoc A B γ x y z (by omega : k + (j + i) = (k + j) + i)
  mul_add := by
    intro i j x y z
    exact pdOmegaMul_add A B γ x y z
  add_mul := by
    intro i j x y z
    exact pdOmegaMul_add_left A B γ x y z

end GradedAlgebra

end DRW
