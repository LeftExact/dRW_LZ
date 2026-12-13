import MyProject.dRW_LZ.Standard

/-!
# The quotient of an `F`-`V`-pro-complex by a graded differential ideal

This file constructs, for an `F`-`V`-pro-complex `C` and a graded differential
ideal `I : GradedDGAIdeal p C` (closed under restriction, Frobenius and
Verschiebung), the quotient `FVProComplex` `C ⧸ I` together with the quotient
morphism and the quotient universal property, packaged as the
`QuotientPresentation` that `StandardConstructionStep` requires for both
quotient stages `raw → overline` (by `I`) and `overline → final` (by `J`).

## Main declarations

* `FVProComplex.GradedDGAIdeal.quotientComplex`: the quotient complex;
* `FVProComplex.GradedDGAIdeal.quotientHom`: the quotient morphism;
* `FVProComplex.GradedDGAIdeal.quotientPresentation`: the bundled universal
  property of the quotient.
-/

noncomputable section

namespace DRW

universe u v w

variable (p : ℕ) [Fact p.Prime]

namespace FVProComplex

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

-- Extensionality for FVProComplex.Hom lives in FVProComplex.lean (Hom.ext).

section Quotient

variable (C : FVProComplex.{u, v, v} p R S) (I : GradedDGAIdeal p C)

/-- The quotient of the graded multiplication. -/
noncomputable def GradedDGAIdeal.qMul {n i j : ℕ}
    (x : C.P n i ⧸ I.carrier n i) (y : C.P n j ⧸ I.carrier n j) :
    C.P n (j + i) ⧸ I.carrier n (j + i) :=
  Quotient.liftOn₂ x y
    (fun a b => Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a b))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      rw [Submodule.Quotient.eq (p := I.carrier n (j + i))]
      have ha' : a₁ - a₂ ∈ I.carrier n i :=
        (Submodule.Quotient.eq (p := I.carrier n i)).mp (Quotient.sound ha)
      have hb' : b₁ - b₂ ∈ I.carrier n j :=
        (Submodule.Quotient.eq (p := I.carrier n j)).mp (Quotient.sound hb)
      have h1 : C.mul (a₁ - a₂) b₁ ∈ I.carrier n (j + i) :=
        I.mul_right_mem (x := a₁ - a₂) (y := b₁) ha'
      have h2 : C.mul a₂ (b₁ - b₂) ∈ I.carrier n (j + i) :=
        I.mul_left_mem (x := a₂) (y := b₁ - b₂) hb'
      have hcalc : C.mul a₁ b₁ - C.mul a₂ b₂ =
          C.mul (a₁ - a₂) b₁ + C.mul a₂ (b₁ - b₂) := by
        rw [mul_sub_left p C a₁ a₂ b₁, mul_sub_right p C a₂ b₁ b₂]
        abel
      rw [hcalc]
      exact add_mem h1 h2)

/-- The quotient of the differential. -/
noncomputable def GradedDGAIdeal.qD {n i : ℕ} (x : C.P n i ⧸ I.carrier n i) :
    C.P n (i + 1) ⧸ I.carrier n (i + 1) :=
  Quotient.liftOn x
    (fun a => Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d a))
    (by
      intro a₁ a₂ ha
      rw [Submodule.Quotient.eq (p := I.carrier n (i + 1))]
      have ha' : a₁ - a₂ ∈ I.carrier n i :=
        (Submodule.Quotient.eq (p := I.carrier n i)).mp (Quotient.sound ha)
      have h : C.d (a₁ - a₂) ∈ I.carrier n (i + 1) := I.d_mem ha'
      simpa [d_sub p C a₁ a₂] using h)

/-- The quotient of the restriction map. -/
noncomputable def GradedDGAIdeal.qR {n i : ℕ} (x : C.P (n + 1) i ⧸ I.carrier (n + 1) i) :
    C.P n i ⧸ I.carrier n i :=
  Quotient.liftOn x
    (fun a => Submodule.Quotient.mk (p := I.carrier n i) (C.R a))
    (by
      intro a₁ a₂ ha
      rw [Submodule.Quotient.eq (p := I.carrier n i)]
      have ha' : a₁ - a₂ ∈ I.carrier (n + 1) i :=
        (Submodule.Quotient.eq (p := I.carrier (n + 1) i)).mp (Quotient.sound ha)
      have h : C.R (a₁ - a₂) ∈ I.carrier n i := I.R_mem ha'
      simpa [R_sub p C a₁ a₂] using h)

/-- The quotient of Frobenius. -/
noncomputable def GradedDGAIdeal.qF {n i : ℕ} (x : C.P (n + 1) i ⧸ I.carrier (n + 1) i) :
    C.P n i ⧸ I.carrier n i :=
  Quotient.liftOn x
    (fun a => Submodule.Quotient.mk (p := I.carrier n i) (C.F a))
    (by
      intro a₁ a₂ ha
      rw [Submodule.Quotient.eq (p := I.carrier n i)]
      have ha' : a₁ - a₂ ∈ I.carrier (n + 1) i :=
        (Submodule.Quotient.eq (p := I.carrier (n + 1) i)).mp (Quotient.sound ha)
      have h : C.F (a₁ - a₂) ∈ I.carrier n i := I.F_mem ha'
      simpa [F_sub p C a₁ a₂] using h)

/-- The quotient of Verschiebung. -/
noncomputable def GradedDGAIdeal.qV {n i : ℕ} (x : C.P n i ⧸ I.carrier n i) :
    C.P (n + 1) i ⧸ I.carrier (n + 1) i :=
  Quotient.liftOn x
    (fun a => Submodule.Quotient.mk (p := I.carrier (n + 1) i) (C.V a))
    (by
      intro a₁ a₂ ha
      rw [Submodule.Quotient.eq (p := I.carrier (n + 1) i)]
      have ha' : a₁ - a₂ ∈ I.carrier n i :=
        (Submodule.Quotient.eq (p := I.carrier n i)).mp (Quotient.sound ha)
      have h : C.V (a₁ - a₂) ∈ I.carrier (n + 1) i := I.V_mem ha'
      simpa [V_sub p C a₁ a₂] using h)

/-- The quotient unit. -/
noncomputable def GradedDGAIdeal.qOne (n : ℕ) : C.P n 0 ⧸ I.carrier n 0 :=
  Submodule.Quotient.mk (p := I.carrier n 0) (C.one n)

/-- The quotient structure map. -/
noncomputable def GradedDGAIdeal.qScalar (n : ℕ) (a : TruncatedWittVector p n S) :
    C.P n 0 ⧸ I.carrier n 0 :=
  Submodule.Quotient.mk (p := I.carrier n 0) (C.scalar n a)

/-- Transporting the quotient of a representative along a degree equality is the
quotient of the transported representative. -/
theorem GradedDGAIdeal.qCast_mkQ {n i j : ℕ} (h : i = j) (x : C.P n i) :
    Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h)
        (Submodule.Quotient.mk (p := I.carrier n i) x) =
      Submodule.Quotient.mk (p := I.carrier n j) (Eq.mp (congrArg (C.P n) h) x) := by
  cases h
  rfl

/-- Casts along two proofs of the same degree equality agree on the underlying
module (proof irrelevance). -/
theorem GradedDGAIdeal.pCast_irrel {n i j : ℕ} (h₁ h₂ : i = j) (x : C.P n i) :
    Eq.mp (congrArg (C.P n) h₁) x = Eq.mp (congrArg (C.P n) h₂) x := by
  have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rw [hh]

/-- Casts along two proofs of the same degree equality agree on the quotient
(proof irrelevance). -/
theorem GradedDGAIdeal.qCast_irrel {n i j : ℕ} (h₁ h₂ : i = j)
    (x : C.P n i) :
    Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h₁)
        (Submodule.Quotient.mk (p := I.carrier n i) x) =
      Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h₂)
        (Submodule.Quotient.mk (p := I.carrier n i) x) := by
  have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
  rw [hh]

/-- Scalar multiplication commutes with transport (Eq.mp) on quotients.
    This is needed because `FVProComplex.d_mul` places the sign inside the Eq.mp,
    but we need it outside for `qCast_mkQ` to match. -/
theorem GradedDGAIdeal.qCast_zsmul {n i j : ℕ} (h : i = j) (c : ℤ)
    (x : C.P n i) :
    Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h)
        (c • Submodule.Quotient.mk (p := I.carrier n i) x) =
      c • Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h)
        (Submodule.Quotient.mk (p := I.carrier n i) x) := by
  cases h; rfl

/-- Transport then zsmul equals zsmul then transport (on the element side).
    Both `h₁` and `h₂` prove the same equality, so proof irrelevance applies. -/
theorem GradedDGAIdeal.mk_mp_zsmul {n i j : ℕ} (h₁ h₂ : i = j) (c : ℤ)
    (x : C.P n i) :
    Submodule.Quotient.mk (p := I.carrier n j)
      (Eq.mp (congrArg (C.P n) h₁) (c • x)) =
    c • Submodule.Quotient.mk (p := I.carrier n j)
      (Eq.mp (congrArg (C.P n) h₂) x) := by
  cases h₁
  cases h₂
  rfl

/-- The element-level transport + zsmul equals the quotient-level transport + zsmul.
    This bridges `C.d_mul` (which uses `congrArg (C.P n)`) with the quotient goal
    (which uses `congrArg (fun k => C.P n k ⧸ I.carrier n k)`). -/
theorem GradedDGAIdeal.mk_mp_smul_eq_qmp {n i j : ℕ} (h₁ h₂ : i = j) (c : ℤ)
    (x : C.P n i) :
    Submodule.Quotient.mk (p := I.carrier n j)
      (Eq.mp (congrArg (C.P n) h₁) (c • x)) =
    Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) h₂)
      (c • Submodule.Quotient.mk (p := I.carrier n i) x) := by
  cases h₁
  cases h₂
  rfl

@[simp]
theorem GradedDGAIdeal.qAdd_mk {n i : ℕ} (a b : C.P n i) :
    Submodule.Quotient.mk (p := I.carrier n i) (a + b) =
      Submodule.Quotient.mk (p := I.carrier n i) a +
        Submodule.Quotient.mk (p := I.carrier n i) b := by
  rfl

@[simp]
theorem GradedDGAIdeal.qMul_mk {n i j : ℕ} (a : C.P n i) (b : C.P n j) :
    GradedDGAIdeal.qMul p C I (Submodule.Quotient.mk (p := I.carrier n i) a)
      (Submodule.Quotient.mk (p := I.carrier n j) b) =
      Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a b) := by
  rfl

@[simp]
theorem GradedDGAIdeal.qD_mk {n i : ℕ} (a : C.P n i) :
    GradedDGAIdeal.qD p C I (Submodule.Quotient.mk (p := I.carrier n i) a) =
      Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d a) := by
  rfl

@[simp]
theorem GradedDGAIdeal.qR_mk {n i : ℕ} (a : C.P (n + 1) i) :
    GradedDGAIdeal.qR p C I (Submodule.Quotient.mk (p := I.carrier (n + 1) i) a) =
      Submodule.Quotient.mk (p := I.carrier n i) (C.R a) := by
  rfl

@[simp]
theorem GradedDGAIdeal.qF_mk {n i : ℕ} (a : C.P (n + 1) i) :
    GradedDGAIdeal.qF p C I (Submodule.Quotient.mk (p := I.carrier (n + 1) i) a) =
      Submodule.Quotient.mk (p := I.carrier n i) (C.F a) := by
  rfl

@[simp]
theorem GradedDGAIdeal.qV_mk {n i : ℕ} (a : C.P n i) :
    GradedDGAIdeal.qV p C I (Submodule.Quotient.mk (p := I.carrier n i) a) =
      Submodule.Quotient.mk (p := I.carrier (n + 1) i) (C.V a) := by
  rfl

/-- The quotient of an `F`-`V`-pro-complex by a graded differential ideal. -/
noncomputable def GradedDGAIdeal.quotientComplex : FVProComplex.{u, v, v} p R S where
  P := fun n i => C.P n i ⧸ I.carrier n i
  addCommGroup := fun n i => inferInstance
  module := fun n i => inferInstance
  mul := fun {n i j} => GradedDGAIdeal.qMul p C I
  one := GradedDGAIdeal.qOne p C I
  d := fun {n i} => GradedDGAIdeal.qD p C I
  R := fun {n i} => GradedDGAIdeal.qR p C I
  R_zero := by
    intro n i
    change Submodule.Quotient.mk (p := I.carrier n i) (C.R 0) = (0 : C.P n i ⧸ I.carrier n i)
    rw [C.R_zero]
    rfl
  R_neg := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n i) (C.R (-a)) =
      -Submodule.Quotient.mk (p := I.carrier n i) (C.R a)
    rw [C.R_neg]
    rfl
  R_add := by
    intro n i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n i) (C.R (a + b)) =
      Submodule.Quotient.mk (p := I.carrier n i) (C.R a) +
        Submodule.Quotient.mk (p := I.carrier n i) (C.R b)
    rw [C.R_add]
    rfl
  R_mul := by
    intro n i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.R (C.mul a b)) =
      Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul (C.R a) (C.R b))
    rw [C.R_mul]
  R_one := by
    intro n
    change Submodule.Quotient.mk (p := I.carrier n 0) (C.R (C.one (n + 1))) =
      Submodule.Quotient.mk (p := I.carrier n 0) (C.one n)
    rw [C.R_one]
  R_d := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.R (C.d a)) =
      Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d (C.R a))
    rw [C.R_d]
  F := fun {n i} => GradedDGAIdeal.qF p C I
  V := fun {n i} => GradedDGAIdeal.qV p C I
  R_F := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n i) (C.R (C.F a)) =
      Submodule.Quotient.mk (p := I.carrier n i) (C.F (C.R a))
    rw [C.R_F]
  R_V := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier (n + 2) i) (C.R (C.V a)) =
      Submodule.Quotient.mk (p := I.carrier (n + 2) i) (C.V (C.R a))
    rw [C.R_V]
  scalar := GradedDGAIdeal.qScalar p C I
  R_scalar := by
    intro n x
    change Submodule.Quotient.mk (p := I.carrier n 0)
        (C.R (C.scalar (n + 1) x)) =
      Submodule.Quotient.mk (p := I.carrier n 0)
        (C.scalar n (TruncatedWittVector.truncate (p := p)
          (n := n) (m := n + 1) (Nat.le_succ n) x))
    rw [C.R_scalar]
  scalar_mul := by
    intro n x y
    change Submodule.Quotient.mk (p := I.carrier n 0) (C.mul (C.scalar n x) (C.scalar n y)) =
      Submodule.Quotient.mk (p := I.carrier n 0) (C.scalar n (x * y))
    rw [C.scalar_mul]
  scalar_one := by
    intro n
    change Submodule.Quotient.mk (p := I.carrier n 0) (C.scalar n 1) =
      Submodule.Quotient.mk (p := I.carrier n 0) (C.one n)
    rw [C.scalar_one]
  d_sq := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n (i + 2)) (C.d (C.d a)) =
      (0 : C.P n (i + 2) ⧸ I.carrier n (i + 2))
    rw [C.d_sq]
    rfl
  d_add := by
    intro n i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d (a + b)) =
      Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d a) +
        Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d b)
    rw [C.d_add]
    rfl
  mul_add := by
    intro n i j x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a (b + c)) =
      Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a b) +
        Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a c)
    rw [C.mul_add]
    rfl
  add_mul := by
    intro n i j x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul (a + b) c) =
      Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul a c) +
        Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul b c)
    rw [C.add_mul]
    rfl
  one_mul := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n i) (C.mul (C.one n) a) =
      Submodule.Quotient.mk (p := I.carrier n i) a
    rw [C.one_mul]
  mul_one := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Eq.mp (congrArg (fun k => C.P n k ⧸ I.carrier n k) (by omega : 0 + i = i))
        (Submodule.Quotient.mk (p := I.carrier n (0 + i)) (C.mul a (C.one n))) =
      Submodule.Quotient.mk (p := I.carrier n i) a
    rw [GradedDGAIdeal.qCast_mkQ p C I]
    · apply congrArg
      rw [GradedDGAIdeal.pCast_irrel p C (n := n)]
      · exact C.mul_one (n := n) (i := i) a
      · exact Nat.zero_add i
      · exact Nat.zero_add i
    · exact Nat.zero_add i
  mul_assoc := by
    intro n i j k x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change Eq.mp (congrArg (fun kk => C.P n kk ⧸ I.carrier n kk)
          (by omega : k + (j + i) = (k + j) + i))
        (Submodule.Quotient.mk (p := I.carrier n (k + (j + i))) (C.mul (C.mul a b) c)) =
      Submodule.Quotient.mk (p := I.carrier n ((k + j) + i)) (C.mul a (C.mul b c))
    rw [GradedDGAIdeal.qCast_mkQ p C I]
    · apply congrArg
      rw [GradedDGAIdeal.pCast_irrel p C (n := n)]
      · exact C.mul_assoc (n := n) (i := i) (j := j) (k := k) a b c
      · exact (Nat.add_assoc k j i).symm
      · exact (Nat.add_assoc k j i).symm
    · exact (Nat.add_assoc k j i).symm
  d_mul := by
    intro n i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n ((j + i) + 1)) (C.d (C.mul a b)) =
      Submodule.Quotient.mk (p := I.carrier n (j + (i + 1))) (C.mul (C.d a) b) +
        Eq.mp (congrArg (fun kk => C.P n kk ⧸ I.carrier n kk)
          (by omega : (j + 1) + i = (j + i) + 1))
          ((-1 : ℤ) ^ i • Submodule.Quotient.mk (p := I.carrier n ((j + 1) + i)) (C.mul a (C.d b)))
    have key := C.d_mul (n := n) (i := i) (j := j) a b
    rw [key, GradedDGAIdeal.qAdd_mk p C I]
    -- After rw [C.d_mul, qAdd_mk], the goal is:
    -- A + mk (Eq.mp (congrArg (C.P n) h_d) ((-1)^i • x)) =
    -- A + Eq.mp (congrArg (fun k => ...) h_g) ((-1)^i • mk x)
    -- congr 1 reduces to matching the second summands.
    congr 1
    exact GradedDGAIdeal.mk_mp_smul_eq_qmp p C I (by omega) (by omega) ((-1 : ℤ) ^ i) (C.mul a (C.d b))

  F_add := by
    intro n i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n i) (C.F (a + b)) =
      Submodule.Quotient.mk (p := I.carrier n i) (C.F a) +
        Submodule.Quotient.mk (p := I.carrier n i) (C.F b)
    rw [C.F_add]
    rfl
  V_add := by
    intro n i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier (n + 1) i) (C.V (a + b)) =
      Submodule.Quotient.mk (p := I.carrier (n + 1) i) (C.V a) +
        Submodule.Quotient.mk (p := I.carrier (n + 1) i) (C.V b)
    rw [C.V_add]
    rfl
  F_mul := by
    intro n i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.F (C.mul a b)) =
      Submodule.Quotient.mk (p := I.carrier n (j + i)) (C.mul (C.F a) (C.F b))
    rw [C.F_mul]
  FV := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n i) (C.F (C.V a)) =
      (p : TruncatedWittVector p n S) • Submodule.Quotient.mk (p := I.carrier n i) a
    rw [C.FV]
    rfl
  FdV := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.F (C.d (C.V a))) =
      Submodule.Quotient.mk (p := I.carrier n (i + 1)) (C.d a)
    rw [C.FdV]
  proj := by
    intro n i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier (n + 1) (j + i)) (C.V (C.mul a (C.F b))) =
      Submodule.Quotient.mk (p := I.carrier (n + 1) (j + i)) (C.mul (C.V a) b)
    rw [C.proj]
  FdTeich := by
    intro n a
    change Submodule.Quotient.mk (p := I.carrier n 1)
        (C.F (C.d (C.scalar (n + 1)
          (WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a))))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        Submodule.Quotient.mk (p := I.carrier n 1)
          (C.d (C.scalar n (WittVector.truncate (p := p) n (WittVector.teichmuller p a))))
    rw [C.FdTeich]
    rfl
  scalar_mul' := by
    intro n i a x
    refine Quotient.inductionOn x ?_
    intro b
    change Submodule.Quotient.mk (p := I.carrier n i) (C.mul (C.scalar n a) b) =
      a • Submodule.Quotient.mk (p := I.carrier n i) b
    rw [C.scalar_mul']
    rfl
  d_scalar_p := by
    intro n
    change Submodule.Quotient.mk (p := I.carrier n 1)
        (C.d (C.scalar n (p : TruncatedWittVector p n S))) =
      (0 : C.P n 1 ⧸ I.carrier n 1)
    rw [C.d_scalar_p]
    rfl
  dV_one_zero := by
    intro n
    change Submodule.Quotient.mk (p := I.carrier (n + 1) 1) (C.d (C.V (C.one n))) =
      (0 : C.P (n + 1) 1 ⧸ I.carrier (n + 1) 1)
    rw [C.dV_one_zero]
    rfl
  F_scalar := by
    intro n x
    change Submodule.Quotient.mk (p := I.carrier n 0)
        (C.F (C.scalar (n + 1) x)) =
      Submodule.Quotient.mk (p := I.carrier n 0)
        (C.scalar n (TruncatedWittVector.truncFrobenius n x))
    rw [C.F_scalar]
  V_scalar := by
    intro n x
    change Submodule.Quotient.mk (p := I.carrier (n + 1) 0)
        (C.V (C.scalar n x)) =
      Submodule.Quotient.mk (p := I.carrier (n + 1) 0)
        (C.scalar (n + 1) (TruncatedWittVector.truncVerschiebung n x))
    rw [C.V_scalar]

/-- The quotient morphism `C → C ⧸ I`. -/
noncomputable def GradedDGAIdeal.quotientHom : Hom p C (GradedDGAIdeal.quotientComplex p C I) where
  toFun := fun n i x => Submodule.Quotient.mk (p := I.carrier n i) x
  map_add := by
    intro n i x y
    rfl
  map_mul := by
    intro n i j x y
    rfl
  map_one := by
    intro n
    rfl
  map_d := by
    intro n i x
    rfl
  map_R := by
    intro n i x
    rfl
  map_F := by
    intro n i x
    rfl
  map_V := by
    intro n i x
    rfl
  map_scalar := by
    intro n x
    rfl

/-- The quotient map kills the ideal. -/
theorem GradedDGAIdeal.quotientHom_kills {n i : ℕ} (x : C.P n i) (hx : x ∈ I.carrier n i) :
    (GradedDGAIdeal.quotientHom p C I).toFun n i x = 0 := by
  change Submodule.Quotient.mk (p := I.carrier n i) x = (0 : C.P n i ⧸ I.carrier n i)
  rw [show (0 : C.P n i ⧸ I.carrier n i) =
      Submodule.Quotient.mk (p := I.carrier n i) 0 by rfl]
  exact (Submodule.Quotient.eq (p := I.carrier n i)).mpr (by simpa using hx)

/-- The additive homomorphism underlying a morphism of `F`-`V`-pro-complexes. -/
noncomputable def GradedDGAIdeal.quotientFactorAddHom {D : FVProComplex.{u, v, v} p R S}
    (f : Hom p C D) (n i : ℕ) : C.P n i →+ D.P n i :=
  { toFun := f.toFun n i
    map_zero' := by
      apply eq_self_add_self
      simpa using (f.map_add (n := n) (i := i) (0 : C.P n i) (0 : C.P n i))
    map_add' := f.map_add (n := n) (i := i) }

/-- Factorization through the quotient, on a single level and degree. -/
noncomputable def GradedDGAIdeal.quotientFactorFun {D : FVProComplex.{u, v, v} p R S}
    (f : Hom p C D) (hf : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i → f.toFun n i x = 0)
    (n i : ℕ) : C.P n i ⧸ I.carrier n i → D.P n i :=
  QuotientAddGroup.lift (I.carrier n i).toAddSubgroup (GradedDGAIdeal.quotientFactorAddHom p C f n i)
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      exact hf x hx)

/-- The factorization of a morphism that kills the ideal, through the quotient. -/
noncomputable def GradedDGAIdeal.quotientFactor {D : FVProComplex.{u, v, v} p R S}
    (f : Hom p C D) (hf : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i → f.toFun n i x = 0) :
    Hom p (GradedDGAIdeal.quotientComplex p C I) D where
  toFun := GradedDGAIdeal.quotientFactorFun p C I f hf
  map_add := by
    intro n i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change GradedDGAIdeal.quotientFactorAddHom p C f n i (a + b) =
      GradedDGAIdeal.quotientFactorAddHom p C f n i a +
        GradedDGAIdeal.quotientFactorAddHom p C f n i b
    exact (GradedDGAIdeal.quotientFactorAddHom p C f n i).map_add a b
  map_mul := by
    intro n i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change f.toFun n (j + i) (C.mul a b) =
      D.mul (f.toFun n i a) (f.toFun n j b)
    rw [f.map_mul]
  map_one := by
    intro n
    change f.toFun n 0 (C.one n) = D.one n
    rw [f.map_one]
  map_d := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change f.toFun n (i + 1) (C.d a) = D.d (f.toFun n i a)
    rw [f.map_d]
  map_R := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change f.toFun n i (C.R a) = D.R (f.toFun (n + 1) i a)
    rw [f.map_R]
  map_F := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change f.toFun n i (C.F a) = D.F (f.toFun (n + 1) i a)
    rw [f.map_F]
  map_V := by
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change f.toFun (n + 1) i (C.V a) = D.V (f.toFun n i a)
    rw [f.map_V]
  map_scalar := by
    intro n x
    change f.toFun n 0 (C.scalar n x) = D.scalar n x
    rw [f.map_scalar]

/-- The quotient of a morphism that kills the ideal factors the morphism. -/
theorem GradedDGAIdeal.quotientFactor_comp {D : FVProComplex.{u, v, v} p R S}
    (f : Hom p C D) (hf : ∀ {n i} (x : C.P n i), x ∈ I.carrier n i → f.toFun n i x = 0) :
    Hom.comp p (GradedDGAIdeal.quotientFactor p C I f hf) (GradedDGAIdeal.quotientHom p C I) = f := by
  apply Hom.ext
  intro n i x
  change f.toFun n i x = f.toFun n i x
  rfl

/-- The bundled quotient presentation of `C ⧸ I`. -/
noncomputable def GradedDGAIdeal.quotientPresentation :
    QuotientPresentation p C (GradedDGAIdeal.quotientComplex p C I) I where
  quotient := GradedDGAIdeal.quotientHom p C I
  kills := by
    intro n i x hx
    exact GradedDGAIdeal.quotientHom_kills p C I x hx
  factor_comp := by
    intro E f hf
    exact ⟨GradedDGAIdeal.quotientFactor p C I f hf, GradedDGAIdeal.quotientFactor_comp p C I f hf⟩
  factor_unique := by
    intro E f hf g h hg hh
    apply Hom.ext
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change g.toFun n i (Submodule.Quotient.mk (p := I.carrier n i) a) =
      h.toFun n i (Submodule.Quotient.mk (p := I.carrier n i) a)
    exact (hg a).trans (hh a).symm
  factor_unique_comp := by
    intro E f g h hg hh
    apply Hom.ext
    intro n i x
    refine Quotient.inductionOn x ?_
    intro a
    change (Hom.comp p g (GradedDGAIdeal.quotientHom p C I)).toFun n i a =
      (Hom.comp p h (GradedDGAIdeal.quotientHom p C I)).toFun n i a
    rw [hg, hh]

end Quotient

end FVProComplex

end DRW
