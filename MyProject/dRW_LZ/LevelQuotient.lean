import MyProject.dRW_LZ.LevelDGA

/-!
# Single-level quotients of a `LevelDGA` by a homogeneous DGA ideal

`HomogeneousDGAIdeal C` is a family of `W_n(S)`-submodules `carrier i ⊆ C.P i`
closed under left/right multiplication and under `d` — exactly what is needed
to quotient one level of the de Rham–Witt induction step.  (The stronger
`R`/`F`/`V`-closedness of the legacy `GradedDGAIdeal` is deliberately absent:
for constructing a single new level, descent of `R`/`F`/`V` is proved
separately for each map, not assumed of the ideal.)

Main constructions:

* `HomogeneousDGAIdeal.quotientLevel` : the quotient `LevelDGA`;
* `HomogeneousDGAIdeal.quotientHom`   : the quotient morphism;
* `HomogeneousDGAIdeal.quotientFactor` : a `LevelDGA.Hom C D` killing `I`
  factors through `quotientHom`;
* `HomogeneousDGAIdeal.quotientFactor_comp` : the factor composed with the
  quotient hom equals the original morphism;
* `HomogeneousDGAIdeal.quotientFactor_unique` : uniqueness of the factor;
* `HomogeneousDGAIdeal.zeroIdeal` : the zero ideal (smoke test).

The proofs mirror the (already compiling) single-level portions of
`QuotientComplex.lean`, with the `R`/`F`/`V` fields removed.

No `sorry`.
-/

noncomputable section

universe u v w

namespace DRW

variable (p : ℕ) [Fact p.Prime]

namespace LevelDGA

variable {S : Type v} [CommRing S] {n : ℕ}

/-- A homogeneous differential graded ideal in a single `LevelDGA` level:
a graded family of submodules closed under left/right multiplication by
arbitrary homogeneous elements and under the differential. -/
structure HomogeneousDGAIdeal (C : LevelDGA p S n) where
  /-- The degree-`i` part of the ideal. -/
  carrier : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i)
  /-- Closure under right multiplication: `x ∈ I`, then `y · x ∈ I`
  (the ideal element is the right factor). -/
  mul_left_mem : ∀ {i j : ℕ} (x : C.P i) (y : C.P j), x ∈ carrier i →
    C.mul y x ∈ carrier (i + j)
  /-- Closure under left multiplication: `y ∈ I`, then `y · x ∈ I`
  (the ideal element is the left factor). -/
  mul_right_mem : ∀ {i j : ℕ} (x : C.P i) (y : C.P j), y ∈ carrier j →
    C.mul y x ∈ carrier (i + j)
  /-- Closure under the differential. -/
  d_mem : ∀ {i : ℕ} (x : C.P i), x ∈ carrier i → C.d x ∈ carrier (i + 1)

section Helpers

variable {C : LevelDGA p S n}

/-- `C.mul 0 x = 0`, with explicit degrees. -/
theorem mul_zero_left (i j : ℕ) (x : C.P j) : C.mul (0 : C.P i) x = 0 := by
  have h : C.mul ((0:C.P i) + 0) x = C.mul (0:C.P i) x + C.mul (0:C.P i) x :=
    C.add_mul _ _ _
  simpa using h

/-- `C.mul x 0 = 0`, derived from `mul_add`. -/
theorem mul_zero_right (i j : ℕ) (x : C.P i) : C.mul x (0 : C.P j) = 0 := by
  have h : C.mul x ((0:C.P j) + 0) = C.mul x (0:C.P j) + C.mul x (0:C.P j) :=
    C.mul_add _ _ _
  simpa using h

/-- The differential is odd: `d(-ω) = -d(ω)`. -/
theorem d_neg {i : ℕ} (ω : C.P i) : C.d (-ω) = -C.d ω := by
  have h1 : C.d (-ω) + C.d ω = (0 : C.P (i + 1)) := by
    have h0 : C.d (-ω + ω) = C.d (-ω) + C.d ω := C.d_add _ _
    rw [neg_add_cancel, LevelDGA.d_zero C] at h0
    exact h0.symm
  rw [eq_neg_iff_add_eq_zero]
  exact h1

/-- The differential of a difference. -/
theorem d_sub {i : ℕ} (a b : C.P i) : C.d (a - b) = C.d a - C.d b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, C.d_add, d_neg p]

/-- Multiplication of a difference (right subtraction law). -/
theorem mul_sub_left {i j : ℕ} (a b : C.P i) (c : C.P j) :
    C.mul (a - b) c = C.mul a c - C.mul b c := by
  have h2 : C.mul (-b) c = -(C.mul b c) := by
    have hh : C.mul (-b) c + C.mul b c = (0 : C.P (j + i)) := by
      have h5 : C.mul (-b) c + C.mul b c = C.mul (-b + b) c := (C.add_mul _ _ _).symm
      rw [h5, neg_add_cancel]
      exact LevelDGA.zero_mul C c
    rw [eq_neg_iff_add_eq_zero]
    exact hh
  show C.mul (a - b) c = C.mul a c - C.mul b c
  rw [sub_eq_add_neg, C.add_mul, sub_eq_add_neg, h2]

/-- Multiplication of a difference (left subtraction law). -/
theorem mul_sub_right {i j : ℕ} (a : C.P i) (b c : C.P j) :
    C.mul a (b - c) = C.mul a b - C.mul a c := by
  have h2 : C.mul a (-c) = -(C.mul a c) := by
    have hh : C.mul a (-c) + C.mul a c = (0 : C.P (j + i)) := by
      have h5 : C.mul a (-c) + C.mul a c = C.mul a (-c + c) := (C.mul_add _ _ _).symm
      rw [h5, neg_add_cancel]
      exact LevelDGA.mul_zero C a
    rw [eq_neg_iff_add_eq_zero]
    exact hh
  show C.mul a (b - c) = C.mul a b - C.mul a c
  rw [sub_eq_add_neg, C.mul_add, sub_eq_add_neg, h2]

end Helpers

section Quotient

variable (C)

/-- The quotient of the graded multiplication. -/
def HomogeneousDGAIdeal.qMul (I : HomogeneousDGAIdeal p (S := S) (n := n) C) {i j : ℕ}
    (x : C.P i ⧸ I.carrier i) (y : C.P j ⧸ I.carrier j) :
    C.P (j + i) ⧸ I.carrier (j + i) :=
  Quotient.liftOn₂ x y
    (fun a b => Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a b))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      rw [Submodule.Quotient.eq (p := I.carrier (j + i))]
      have ha' : a₁ - a₂ ∈ I.carrier i :=
        (Submodule.Quotient.eq (p := I.carrier i)).mp (Quotient.sound ha)
      have hb' : b₁ - b₂ ∈ I.carrier j :=
        (Submodule.Quotient.eq (p := I.carrier j)).mp (Quotient.sound hb)
      have h1 : C.mul (a₁ - a₂) b₁ ∈ I.carrier (j + i) :=
        I.mul_right_mem (x := b₁) (y := a₁ - a₂) ha'
      have h2 : C.mul a₂ (b₁ - b₂) ∈ I.carrier (j + i) :=
        I.mul_left_mem (x := b₁ - b₂) (y := a₂) hb'
      have hcalc : C.mul a₁ b₁ - C.mul a₂ b₂ =
          C.mul (a₁ - a₂) b₁ + C.mul a₂ (b₁ - b₂) := by
        rw [mul_sub_left p a₁ a₂ b₁, mul_sub_right p a₂ b₁ b₂]
        abel
      rw [hcalc]
      exact Submodule.add_mem _ h1 h2)

/-- The quotient of the differential. -/
def HomogeneousDGAIdeal.qD (I : HomogeneousDGAIdeal p (S := S) (n := n) C) {i : ℕ}
    (x : C.P i ⧸ I.carrier i) :
    C.P (i + 1) ⧸ I.carrier (i + 1) :=
  Quotient.liftOn x
    (fun a => Submodule.Quotient.mk (p := I.carrier (i + 1)) (C.d a))
    (by
      intro a₁ a₂ ha
      rw [Submodule.Quotient.eq (p := I.carrier (i + 1))]
      have ha' : a₁ - a₂ ∈ I.carrier i :=
        (Submodule.Quotient.eq (p := I.carrier i)).mp (Quotient.sound ha)
      have h : C.d (a₁ - a₂) ∈ I.carrier (i + 1) := I.d_mem (a₁ - a₂) ha'
      simpa [d_sub p a₁ a₂] using h)

/-- The quotient unit. -/
def HomogeneousDGAIdeal.qOne (I : HomogeneousDGAIdeal p (S := S) (n := n) C) : C.P 0 ⧸ I.carrier 0 :=
  Submodule.Quotient.mk (p := I.carrier 0) C.one

/-- The quotient structure map. -/
def HomogeneousDGAIdeal.qScalar (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    (a : TruncatedWittVector p n S) : C.P 0 ⧸ I.carrier 0 :=
  Submodule.Quotient.mk (p := I.carrier 0) (C.scalar a)

/-- The element-level transport + zsmul equals the quotient-level transport +
zsmul.  This bridges `C.d_mul` (which uses `congrArg C.P`) with the quotient
goal (which uses `congrArg (fun k => C.P k ⧸ I.carrier k)`). -/
theorem HomogeneousDGAIdeal.mk_mp_smul_eq_qmp (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {i j : ℕ} (h₁ h₂ : i = j) (c : ℤ) (x : C.P i) :
    Submodule.Quotient.mk (p := I.carrier j)
      (Eq.mp (congrArg C.P h₁) (c • x)) =
    Eq.mp (congrArg (fun k => C.P k ⧸ I.carrier k) h₂)
      (c • Submodule.Quotient.mk (p := I.carrier i) x) := by
  cases h₁
  cases h₂
  rfl

/-- `mk (x + y) = mk x + mk y` on the quotient. -/
theorem HomogeneousDGAIdeal.qAdd_mk (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {i : ℕ} (x y : C.P i) :
    Submodule.Quotient.mk (p := I.carrier i) (x + y) =
      Submodule.Quotient.mk (p := I.carrier i) x +
        Submodule.Quotient.mk (p := I.carrier i) y := by
  rfl

/-- `c • mk x = mk (c • x)` on the quotient. -/
theorem HomogeneousDGAIdeal.zsmul_mk (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {i : ℕ} (c : ℤ) (x : C.P i) :
    c • Submodule.Quotient.mk (p := I.carrier i) x =
      Submodule.Quotient.mk (p := I.carrier i) (c • x) := by
  rfl

/-- Transporting a quotient element along a degree equality. -/
theorem HomogeneousDGAIdeal.qCast_mk (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {i j : ℕ} (h : i = j) (x : C.P i) :
    Eq.mp (congrArg (fun k => C.P k ⧸ I.carrier k) h)
        (Submodule.Quotient.mk (p := I.carrier i) x) =
      Submodule.Quotient.mk (p := I.carrier j) (Eq.mp (congrArg C.P h) x) := by
  cases h
  rfl

/-- The quotient `LevelDGA` `C ⧸ I`. -/
def HomogeneousDGAIdeal.quotientLevel (I : HomogeneousDGAIdeal p (S := S) (n := n) C) :
    LevelDGA p S n where
  P := fun i => C.P i ⧸ I.carrier i
  addCommGroup := fun i => inferInstance
  module := fun i => inferInstance
  mul := fun {i j} => I.qMul
  one := I.qOne
  d := fun {i} => I.qD
  scalar := I.qScalar
  d_sq := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier (i + 2)) (C.d (C.d a)) =
      (0 : C.P (i + 2) ⧸ I.carrier (i + 2))
    rw [C.d_sq]
    rfl
  d_add := by
    intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier (i + 1)) (C.d (a + b)) =
      Submodule.Quotient.mk (p := I.carrier (i + 1)) (C.d a) +
        Submodule.Quotient.mk (p := I.carrier (i + 1)) (C.d b)
    rw [C.d_add]
    rfl
  mul_add := by
    intro i j x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a (b + c)) =
      Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a b) +
        Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a c)
    rw [C.mul_add]
    rfl
  add_mul := by
    intro i j x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul (a + b) c) =
      Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a c) +
        Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul b c)
    rw [C.add_mul]
    rfl
  one_mul := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    change Submodule.Quotient.mk (p := I.carrier i) (C.mul C.one a) =
      Submodule.Quotient.mk (p := I.carrier i) a
    rw [C.one_mul]
  mul_one := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    have hdeg : (0:ℕ) + i = i := by omega
    show Eq.mp (congrArg (fun k => C.P k ⧸ I.carrier k) hdeg)
        (Submodule.Quotient.mk (p := I.carrier (0 + i)) (C.mul a C.one)) =
      Submodule.Quotient.mk (p := I.carrier i) a
    rw [HomogeneousDGAIdeal.qCast_mk p C I (i := 0 + i) (j := i) hdeg (C.mul a C.one),
      C.mul_one]
  mul_assoc := by
    intro i j k x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    have hdeg : k + (j + i) = (k + j) + i := by omega
    have hcast := congrArg (fun kk => C.P kk ⧸ I.carrier kk) hdeg
    have hcast2 := congrArg C.P hdeg
    have hcore := C.mul_assoc (i := i) (j := j) (k := k) a b c
    show Eq.mp hcast (Submodule.Quotient.mk (p := I.carrier (k + (j + i))) (C.mul (C.mul a b) c)) =
      Submodule.Quotient.mk (p := I.carrier ((k + j) + i)) (C.mul a (C.mul b c))
    rw [HomogeneousDGAIdeal.qCast_mk p C I (i := k + (j + i)) (j := (k + j) + i) hdeg
      (C.mul (C.mul a b) c)]
    -- remaining: Submodule.Quotient.mk (Eq.mp hcast2 (C.mul (C.mul a b) c)) = mk (C.mul a (C.mul b c))
    exact congrArg (Submodule.Quotient.mk (p := I.carrier ((k + j) + i))) hcore
  d_mul := by
    intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Submodule.Quotient.mk (p := I.carrier ((j + i) + 1)) (C.d (C.mul a b)) =
      Submodule.Quotient.mk (p := I.carrier (j + (i + 1))) (C.mul (C.d a) b) +
        Eq.mp (congrArg (fun kk => C.P kk ⧸ I.carrier kk)
          (by omega : (j + 1) + i = (j + i) + 1))
          ((-1 : ℤ) ^ i • Submodule.Quotient.mk (p := I.carrier ((j + 1) + i))
            (C.mul a (C.d b)))
    have key := C.d_mul (i := i) (j := j) a b
    rw [key, I.qAdd_mk]
    congr 1
    -- goal: Eq.mp Qcast ((-1)^i • mk (C.mul a (C.d b))) = Eq.mp Qcast (mk ((-1)^i • C.mul a (C.d b)))
    rw [I.zsmul_mk]
    exact HomogeneousDGAIdeal.mk_mp_smul_eq_qmp p C I
      (show (j + 1) + i = (j + i) + 1 from by omega)
      (show (j + 1) + i = (j + i) + 1 from by omega)
      ((-1 : ℤ) ^ i) (C.mul a (C.d b))
  scalar_mul := by
    intro x y
    change Submodule.Quotient.mk (p := I.carrier 0) (C.mul (C.scalar x) (C.scalar y)) =
      Submodule.Quotient.mk (p := I.carrier 0) (C.scalar (x * y))
    rw [C.scalar_mul]
  scalar_one := by
    change Submodule.Quotient.mk (p := I.carrier 0) (C.scalar 1) =
      Submodule.Quotient.mk (p := I.carrier 0) C.one
    rw [C.scalar_one]
  scalar_mul' := by
    intro i a x
    refine Quotient.inductionOn x ?_
    intro b
    change Submodule.Quotient.mk (p := I.carrier i) (C.mul (C.scalar a) b) =
      a • Submodule.Quotient.mk (p := I.carrier i) b
    rw [C.scalar_mul']
    rfl

@[simp]
theorem HomogeneousDGAIdeal.qMul_mk (I : HomogeneousDGAIdeal p (S := S) (n := n) C) {i j : ℕ}
    (a : C.P i) (b : C.P j) :
    HomogeneousDGAIdeal.qMul p C I
      (Submodule.Quotient.mk (p := I.carrier i) a)
      (Submodule.Quotient.mk (p := I.carrier j) b) =
      Submodule.Quotient.mk (p := I.carrier (j + i)) (C.mul a b) := by
  rfl

@[simp]
theorem HomogeneousDGAIdeal.qD_mk (I : HomogeneousDGAIdeal p (S := S) (n := n) C) {i : ℕ} (a : C.P i) :
    HomogeneousDGAIdeal.qD p C I (Submodule.Quotient.mk (p := I.carrier i) a) =
      Submodule.Quotient.mk (p := I.carrier (i + 1)) (C.d a) := by
  rfl

/-- The quotient morphism `C → C ⧸ I`. -/
def HomogeneousDGAIdeal.quotientHom (I : HomogeneousDGAIdeal p (S := S) (n := n) C) :
    LevelDGA.Hom C (quotientLevel p C I) where
  toFun := fun i x => Submodule.Quotient.mk (p := I.carrier i) x
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_one := rfl
  map_d := fun _ => rfl
  map_scalar := fun _ => rfl

theorem HomogeneousDGAIdeal.quotientHom_surjective
    (I : HomogeneousDGAIdeal p (S := S) (n := n) C) (i : ℕ) :
    Function.Surjective (I.quotientHom.toFun i) := by
  intro x
  exact Quotient.mk_surjective x

/-- The zero ideal: membership is always false. -/
def HomogeneousDGAIdeal.zeroIdeal (C : LevelDGA p S n) :
    HomogeneousDGAIdeal p (S := S) (n := n) C where
  carrier i := ⊥
  mul_left_mem := by
    intro i j x y hx
    have h0 : x = 0 := by simpa using hx
    rw [h0]
    simp only [Submodule.mem_bot]
    exact LevelDGA.mul_zero C y
  mul_right_mem := by
    intro i j x y hy
    have h0 : y = 0 := by simpa using hy
    rw [h0]
    simp only [Submodule.mem_bot]
    exact LevelDGA.zero_mul C x
  d_mem := by
    intro i x hx
    have h0 : x = 0 := by simpa using hx
    rw [h0]
    simp only [Submodule.mem_bot]
    exact LevelDGA.d_zero C

/-- A `Hom` killing the ideal in every degree. -/
def HomogeneousDGAIdeal.KillsIdeal (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {D : LevelDGA p S n} (f : LevelDGA.Hom C D) : Prop :=
  ∀ {i : ℕ} (x : C.P i), x ∈ I.carrier i → f.toFun i x = 0

/-- Factor a morphism through the quotient when it kills the ideal. -/
def HomogeneousDGAIdeal.quotientFactor (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {D : LevelDGA p S n} (f : LevelDGA.Hom C D) (hf : HomogeneousDGAIdeal.KillsIdeal p C I f) :
    LevelDGA.Hom (quotientLevel p C I) D where
  toFun := fun i (x : C.P i ⧸ I.carrier i) =>
    (Quotient.lift (f.toFun i)
      (fun a b (h : (Submodule.quotientRel (p := I.carrier i)) a b) => by
        have hab : a - b ∈ I.carrier i :=
          (Submodule.quotientRel_def (p := I.carrier i)).mp h
        have h1 : f.toFun i (a - b) = 0 := hf (a - b) hab
        have h2 : f.toFun i (a - b) = f.toFun i a - f.toFun i b := f.map_sub a b
        rw [h1] at h2
        have h3 : f.toFun i a - f.toFun i b = 0 := h2.symm
        rw [sub_eq_zero] at h3
        exact h3) : C.P i ⧸ I.carrier i → D.P i) x
  map_add := by
    intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_add a b
  map_mul := by
    intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_mul a b
  map_one := f.map_one
  map_d := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    exact f.map_d a
  map_scalar := fun x => f.map_scalar x

/-- `quotientHom` kills the ideal. -/
theorem HomogeneousDGAIdeal.quotientHom_kills (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {i : ℕ} (x : C.P i) (hx : x ∈ I.carrier i) :
    I.quotientHom.toFun i x = 0 :=
  (Submodule.Quotient.mk_eq_zero (p := I.carrier i)).mpr hx

/-- The factor map composed with the projection is the original map. -/
theorem HomogeneousDGAIdeal.quotientFactor_comp
    (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {D : LevelDGA p S n} (f : LevelDGA.Hom C D) (hf : HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n) C I f)
    {i : ℕ} (x : C.P i) :
    (HomogeneousDGAIdeal.quotientFactor (p := p) (S := S) (n := n) C I f hf).toFun i (I.quotientHom.toFun i x) = f.toFun i x :=
  rfl

/-- Uniqueness of the factor: any morphism `g : C/I → D` whose composite with the
projection is `f` agrees with `quotientFactor f`. -/
theorem HomogeneousDGAIdeal.quotientFactor_unique
    (I : HomogeneousDGAIdeal p (S := S) (n := n) C)
    {D : LevelDGA p S n} (f : LevelDGA.Hom C D) (hf : HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n) C I f)
    (g : LevelDGA.Hom (quotientLevel p C I) D)
    (hg : ∀ (i : ℕ) (x : C.P i), g.toFun i (I.quotientHom.toFun i x) = f.toFun i x) :
    ∀ (i : ℕ) (x : C.P i ⧸ I.carrier i), g.toFun i x =
      (HomogeneousDGAIdeal.quotientFactor (p := p) (S := S) (n := n) C I f hf).toFun i x := by
  intro i x
  induction x using Quotient.inductionOn with
  | h a => exact hg i a

/-! The same universal property for a cross-level map.  This is the form used
by restriction and Frobenius: the source is the new level `n+1`, while the
target is the already constructed level `n`, so scalar compatibility uses
Witt truncation rather than an identity ring map. -/

def HomogeneousDGAIdeal.CrossKillsIdeal
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.CrossLevelHom C D) : Prop :=
  ∀ {i : ℕ} (x : C.P i), x ∈ I.carrier i → f.toFun i x = 0

def HomogeneousDGAIdeal.quotientFactorCross
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.CrossLevelHom C D)
    (hf : HomogeneousDGAIdeal.CrossKillsIdeal (p := p) (S := S) (n := n) I f) :
    LevelDGA.CrossLevelHom (HomogeneousDGAIdeal.quotientLevel p C I) D where
  toFun := fun i (x : C.P i ⧸ I.carrier i) =>
    Quotient.lift (f.toFun i)
      (fun a b (h : Submodule.quotientRel (p := I.carrier i) a b) => by
        have hab : a - b ∈ I.carrier i :=
          (Submodule.quotientRel_def (p := I.carrier i)).mp h
        have h1 : f.toFun i (a - b) = 0 := hf (a - b) hab
        have hzero : f.toFun i (0 : C.P i) = 0 := by
          have hz := f.map_add (i := i) (0 : C.P i) 0
          rw [add_zero] at hz
          have hz' : f.toFun i 0 + f.toFun i 0 = f.toFun i 0 := hz.symm
          have hz4 : f.toFun i 0 + f.toFun i 0 - f.toFun i 0 =
              f.toFun i 0 - f.toFun i 0 := by rw [hz']
          simp at hz4
          exact hz4
        have hneg : f.toFun i (-b) = -f.toFun i b := by
          have hn := f.map_add (i := i) (-b) b
          rw [neg_add_cancel, hzero] at hn
          exact eq_neg_iff_add_eq_zero.mpr hn.symm
        have h2 : f.toFun i (a - b) = f.toFun i a - f.toFun i b := by
          rw [sub_eq_add_neg, f.map_add, hneg, sub_eq_add_neg]
        rw [h1] at h2
        exact sub_eq_zero.mp h2.symm) x
  map_add := by
    intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_add a b
  map_mul := by
    intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_mul a b
  map_one := f.map_one
  map_d := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    exact f.map_d a
  map_scalar := by
    intro x
    exact f.map_scalar x

theorem HomogeneousDGAIdeal.quotientFactorCross_comp
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.CrossLevelHom C D)
    (hf : HomogeneousDGAIdeal.CrossKillsIdeal (p := p) (S := S) (n := n) I f)
    {i : ℕ} (x : C.P i) :
    (HomogeneousDGAIdeal.quotientFactorCross (p := p) (S := S) (n := n)
      I f hf).toFun i
      (I.quotientHom.toFun i x) = f.toFun i x := rfl

theorem HomogeneousDGAIdeal.quotientFactorCross_unique
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.CrossLevelHom C D)
    (hf : HomogeneousDGAIdeal.CrossKillsIdeal (p := p) (S := S) (n := n) I f)
    (g : LevelDGA.CrossLevelHom (HomogeneousDGAIdeal.quotientLevel p C I) D)
    (hg : ∀ (i : ℕ) (x : C.P i),
      g.toFun i (I.quotientHom.toFun i x) = f.toFun i x) :
    ∀ (i : ℕ) (x : C.P i ⧸ I.carrier i),
      g.toFun i x = (HomogeneousDGAIdeal.quotientFactorCross (p := p) (S := S)
        (n := n) I f hf).toFun i x := by
  intro i x
  induction x using Quotient.inductionOn with
  | h a => exact hg i a

/- The corresponding ideal descent for Frobenius-semilinear cross maps. -/
def HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossLevelHom C D) : Prop :=
  ∀ {i : ℕ} (x : C.P i), x ∈ I.carrier i → f.toFun i x = 0

def HomogeneousDGAIdeal.quotientFactorFrobeniusCross
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossLevelHom C D)
    (hf : HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n) I f) :
    LevelDGA.FrobeniusCrossLevelHom
      (HomogeneousDGAIdeal.quotientLevel p C I) D where
  toFun := fun i (x : C.P i ⧸ I.carrier i) =>
    Quotient.lift (f.toFun i)
      (fun a b (h : Submodule.quotientRel (p := I.carrier i) a b) => by
        have hab : a - b ∈ I.carrier i :=
          (Submodule.quotientRel_def (p := I.carrier i)).mp h
        have h1 : f.toFun i (a - b) = 0 := hf (a - b) hab
        have h2 := f.map_sub a b
        rw [h1] at h2
        exact sub_eq_zero.mp h2.symm) x
  map_add := by
    intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_add a b
  map_mul := by
    intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_mul a b
  map_one := f.map_one
  map_d := by
    intro i x
    refine Quotient.inductionOn x ?_
    intro a
    exact f.map_d a
  map_scalar := by
    intro x
    exact f.map_scalar x

theorem HomogeneousDGAIdeal.quotientFactorFrobeniusCross_comp
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossLevelHom C D)
    (hf : HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n) I f)
    {i : ℕ} (x : C.P i) :
      (HomogeneousDGAIdeal.quotientFactorFrobeniusCross (p := p) (S := S)
       (n := n) I f hf).toFun i (I.quotientHom.toFun i x) = f.toFun i x := rfl

/-! The corresponding quotient API for the genuine de Rham--Witt
Frobenius.  Unlike `FrobeniusCrossLevelHom`, this map is only required to be
an algebra map; the differential identities `F(dV x) = d x` and the
Teichmuller formula are supplied separately at the stage where they are
actually available. -/

def HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossAlgebraMap C D) : Prop :=
  ∀ {i : ℕ} (x : C.P i), x ∈ I.carrier i → f.toFun i x = 0

def HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (hf : HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n) I f) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (HomogeneousDGAIdeal.quotientLevel p C I) D where
  toFun := fun i (x : C.P i ⧸ I.carrier i) =>
    Quotient.lift (f.toFun i)
      (fun a b (h : Submodule.quotientRel (p := I.carrier i) a b) => by
        have hab : a - b ∈ I.carrier i :=
          (Submodule.quotientRel_def (p := I.carrier i)).mp h
        have h1 : f.toFun i (a - b) = 0 := hf (a - b) hab
        have h2 := f.map_sub a b
        rw [h1] at h2
        exact sub_eq_zero.mp h2.symm) x
  map_add := by
    intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_add a b
  map_mul := by
    intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact f.map_mul a b
  map_one := f.map_one
  map_scalar := by
    intro x
    exact f.map_scalar x

theorem HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross_comp
    {C : LevelDGA p S (n + 1)}
    (I : HomogeneousDGAIdeal p (S := S) (n := n + 1) C)
    {D : LevelDGA p S n} (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (hf : HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n) I f)
    {i : ℕ} (x : C.P i) :
    (HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross
      (p := p) (S := S) (n := n) I f hf).toFun i
      (I.quotientHom.toFun i x) = f.toFun i x := rfl

/-- Zero-ideal smoke test: with `I = 0` the factor exists for every `f`. -/
def HomogeneousDGAIdeal.killsZeroIdeal {D : LevelDGA p S n} (f : LevelDGA.Hom C D) :
    HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n) C
      (HomogeneousDGAIdeal.zeroIdeal (p := p) (S := S) (n := n) C) f := by
  intro i x hx
  rw [HomogeneousDGAIdeal.zeroIdeal] at hx
  have h0 : x = 0 := (Submodule.mem_bot (R := TruncatedWittVector p n S) (M := C.P i)).mp hx
  rw [h0]
  exact LevelDGA.Hom.map_zero f

end Quotient

section Generated

variable {p : ℕ} [Fact p.Prime] {S : Type v} [CommRing S] {n : ℕ}

/-- Inductive membership predicate for the homogeneous DGA ideal generated by
a graded family of seed submodules: seeds, additive subgroup operations,
scalar multiples, both-sided multiplications, and the differential. -/
inductive DGAIdealMember (C : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i)) :
    ∀ i, C.P i → Prop
  | ofSeed {i : ℕ} (x : C.P i) (hx : x ∈ seeds i) : DGAIdealMember C seeds i x
  | zero {i : ℕ} : DGAIdealMember C seeds i 0
  | add {i : ℕ} (a b : C.P i) :
      DGAIdealMember C seeds i a → DGAIdealMember C seeds i b →
      DGAIdealMember C seeds i (a + b)
  | neg {i : ℕ} (a : C.P i) :
      DGAIdealMember C seeds i a → DGAIdealMember C seeds i (-a)
  | smul {i : ℕ} (c : TruncatedWittVector p n S) (a : C.P i) :
      DGAIdealMember C seeds i a → DGAIdealMember C seeds i (c • a)
  | mulLeft {i j : ℕ} (y : C.P j) (x : C.P i) :
      DGAIdealMember C seeds i x → DGAIdealMember C seeds (i + j) (C.mul y x)
  | mulRight {i j : ℕ} (x : C.P i) (y : C.P j) :
      DGAIdealMember C seeds j y → DGAIdealMember C seeds (i + j) (C.mul y x)
  | dMem {i : ℕ} (x : C.P i) :
      DGAIdealMember C seeds i x → DGAIdealMember C seeds (i + 1) (C.d x)

/-- The homogeneous DGA ideal generated by the seeds, presented through the
inductive closure `DGAIdealMember`. -/
def HomogeneousDGAIdeal.fromSeeds (C : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i)) :
    HomogeneousDGAIdeal p (S := S) (n := n) C where
  carrier i :=
    Submodule.mk
      {carrier := {x : C.P i | DGAIdealMember C seeds i x},
        add_mem' := @fun (a b : C.P i) (ha : DGAIdealMember C seeds i a)
          (hb : DGAIdealMember C seeds i b) => DGAIdealMember.add a b ha hb,
        zero_mem' := @DGAIdealMember.zero p _ _ _ _ C seeds i}
      (@fun (c : TruncatedWittVector p n S) (a : C.P i)
        (ha : DGAIdealMember C seeds i a) => DGAIdealMember.smul c a ha)
  mul_left_mem := by
    intro i j x y hx
    exact DGAIdealMember.mulLeft y x hx
  mul_right_mem := by
    intro i j x y hy
    exact DGAIdealMember.mulRight x y hy
  d_mem := by
    intro i x hx
    exact DGAIdealMember.dMem x hx

theorem mem_fromSeeds_of_mem (C : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i))
    (k : ℕ) (x : C.P k) (hx : x ∈ seeds k) :
    x ∈ (HomogeneousDGAIdeal.fromSeeds C seeds).carrier k := by
  show DGAIdealMember C seeds k x
  exact DGAIdealMember.ofSeed x hx

/- A generated-ideal killing lemma for algebra-only cross maps.  The extra
`d_kill` hypothesis is deliberately local to generated members; it replaces
the invalid global chain-map assumption while still handling the differential
closure built into `fromSeeds`. -/
theorem frobeniusAlgebraCross_kills_fromSeeds
    {n : ℕ}
    (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p (n + 1) S) (C.P i))
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (hseeds : ∀ k (x : C.P k), x ∈ seeds k → f.toFun k x = 0)
    (d_kill : ∀ {i : ℕ} (x : C.P i),
      DGAIdealMember C seeds i x → f.toFun (i + 1) (C.d x) = 0)
    {i : ℕ} (x : C.P i)
    (hx : x ∈ (HomogeneousDGAIdeal.fromSeeds C seeds).carrier i) :
    f.toFun i x = 0 := by
  induction hx with
  | ofSeed _ hx => exact hseeds _ _ hx
  | @zero i => exact FrobeniusCrossAlgebraMap.map_zero f
  | @add i a b _ _ iha ihb =>
      rw [f.map_add, iha, ihb, add_zero]
  | @neg i a _ iha =>
      rw [FrobeniusCrossAlgebraMap.map_neg f, iha, neg_zero]
  | @smul i c a _ iha =>
      rw [FrobeniusCrossAlgebraMap.map_smul f, iha, smul_zero]
  | @mulLeft i j y a _ iha =>
      rw [f.map_mul, iha, LevelDGA.mul_zero]
  | @mulRight i j a y _ iha =>
      rw [f.map_mul, iha, LevelDGA.zero_mul]
  | @dMem i a ha => exact d_kill a ha

/- A simultaneous closure lemma: if an algebra cross-map kills both the
   generators and their differentials, it kills every generated member and
   the differential of every generated member.  This is the differential
   closure needed for the second quotient; it does not assume that the cross
   map is a chain map. -/
theorem frobeniusAlgebraCross_kills_and_d_fromSeeds
    {n : ℕ}
    (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p (n + 1) S) (C.P i))
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (hseeds : ∀ i (x : C.P i), x ∈ seeds i → f.toFun i x = 0)
    (hdseeds : ∀ i (x : C.P i), x ∈ seeds i →
      f.toFun (i + 1) (C.d x) = 0) :
    ∀ {i : ℕ} (x : C.P i), DGAIdealMember C seeds i x →
      f.toFun i x = 0 ∧ f.toFun (i + 1) (C.d x) = 0 := by
  have map_zsmul' : ∀ (k : ℕ) (z : ℤ) (u : C.P k),
      f.toFun k (z • u) = z • f.toFun k u := by
    intro k z u
    let g : C.P k →+ D.P k :=
      { toFun := f.toFun k
        map_add' := fun a b => f.map_add a b
        map_zero' := FrobeniusCrossAlgebraMap.map_zero f }
    exact g.map_zsmul z u
  intro i x hx
  induction hx with
  | ofSeed x hx => exact ⟨hseeds _ _ hx, hdseeds _ _ hx⟩
  | @zero i => simp [LevelDGA.d_zero, FrobeniusCrossAlgebraMap.map_zero]
  | @add i a b ha hb iha ihb =>
      rw [f.map_add, iha.1, ihb.1, add_zero]
      constructor
      · exact rfl
      · rw [C.d_add, f.map_add, iha.2, ihb.2, add_zero]
  | @neg i a ha iha =>
      rw [FrobeniusCrossAlgebraMap.map_neg, iha.1, neg_zero]
      constructor
      · exact rfl
      · rw [d_neg p a, FrobeniusCrossAlgebraMap.map_neg, iha.2, neg_zero]
  | @smul i c a ha iha =>
      rw [FrobeniusCrossAlgebraMap.map_smul, iha.1, smul_zero]
      constructor
      · exact rfl
      · rw [← C.scalar_mul' c a, C.d_mul, f.map_add]
        have h1 := f.map_mul (C.d (C.scalar c)) a
        have h2 := f.map_mul (C.scalar c) (C.d a)
        rw [h1, iha.1, LevelDGA.mul_zero, zero_add]
        simp only [pow_zero, one_zsmul]
        have hdeg2 : (i + 1) + 0 = i + 1 := by omega
        have h2c := f.map_cast hdeg2
          (C.mul (i := 0) (j := i + 1) (C.scalar c) (C.d (i := i) a))
        rw [f.map_mul] at h2c
        calc
          _ = cast (congrArg D.P hdeg2)
              (D.mul (f.toFun 0 (C.scalar c))
                (f.toFun (i + 1) (C.d (i := i) a))) := by
                simpa using h2c
          _ = 0 := by
            rw [iha.2, LevelDGA.mul_zero]
            exact DRW.LevelDGA.cast_zero (D := D) hdeg2
  | @mulLeft i j y a ha iha =>
      rw [f.map_mul, iha.1, LevelDGA.mul_zero]
      constructor
      · exact rfl
      · rw [C.d_mul, f.map_add]
        have hdeg1 : i + (j + 1) = i + j + 1 := by omega
        have h1 := f.map_cast hdeg1
          (C.mul (i := j + 1) (j := i) (C.d (i := j) y) a)
        rw [f.map_mul] at h1
        have h1zero : f.toFun (i + j + 1)
              (C.mul (i := j + 1) (j := i) (C.d (i := j) y) a) = 0 := by
          calc
            _ = cast (congrArg D.P hdeg1)
                (D.mul (f.toFun (j + 1) (C.d (i := j) y)) (f.toFun i a)) := by
                  simpa using h1
            _ = 0 := by simp [iha.1, LevelDGA.mul_zero]
        rw [h1zero, zero_add]
        have hdeg2 : (i + 1) + j = i + j + 1 := by omega
        have h2 := f.map_cast hdeg2
          (((-1 : ℤ) ^ j) •
            C.mul (i := j) (j := i + 1) y (C.d (i := i) a))
        have hz := map_zsmul' ((i + 1) + j) ((-1 : ℤ) ^ j)
          (C.mul (i := j) (j := i + 1) y (C.d (i := i) a))
        rw [hz, f.map_mul] at h2
        calc
          _ = cast (congrArg D.P hdeg2)
              (((-1 : ℤ) ^ j) •
                D.mul (f.toFun j y) (f.toFun (i + 1) (C.d (i := i) a))) := by
                simpa using h2
          _ = 0 := by
            rw [iha.2, LevelDGA.mul_zero, smul_zero]
            exact DRW.LevelDGA.cast_zero (D := D) hdeg2
  | @mulRight i j a y hy ihy =>
      rw [f.map_mul, ihy.1, LevelDGA.zero_mul]
      constructor
      · exact rfl
      · rw [C.d_mul, f.map_add]
        have hdeg1 : i + (j + 1) = i + j + 1 := by omega
        have h1 := f.map_cast hdeg1
          (C.mul (i := j + 1) (j := i) (C.d (i := j) y) a)
        rw [f.map_mul] at h1
        have h1zero : f.toFun (i + j + 1)
              (C.mul (i := j + 1) (j := i) (C.d (i := j) y) a) = 0 := by
          calc
            _ = cast (congrArg D.P hdeg1)
                (D.mul (f.toFun (j + 1) (C.d (i := j) y)) (f.toFun i a)) := by
                  simpa using h1
            _ = 0 := by simp [ihy.2, LevelDGA.zero_mul]
        rw [h1zero, zero_add]
        have hdeg2 : (i + 1) + j = i + j + 1 := by omega
        have h2 := f.map_cast hdeg2
          (((-1 : ℤ) ^ j) •
            C.mul (i := j) (j := i + 1) y (C.d (i := i) a))
        have hz := map_zsmul' ((i + 1) + j) ((-1 : ℤ) ^ j)
          (C.mul (i := j) (j := i + 1) y (C.d (i := i) a))
        rw [hz, f.map_mul] at h2
        calc
          _ = cast (congrArg D.P hdeg2)
              (((-1 : ℤ) ^ j) •
                D.mul (f.toFun j y) (f.toFun (i + 1) (C.d (i := i) a))) := by
                simpa using h2
          _ = 0 := by
            rw [ihy.1, LevelDGA.zero_mul, smul_zero]
            exact DRW.LevelDGA.cast_zero (D := D) hdeg2
  | @dMem i a ha iha =>
      rw [C.d_sq, FrobeniusCrossAlgebraMap.map_zero]
      exact ⟨iha.2, rfl⟩

/-- An additive map between abelian groups sends 0 to 0. -/
theorem addMap_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hadd : ∀ a b : A, f (a + b) = f a + f b) : f 0 = 0 := by
  have h1 : f (0 + 0) = f 0 + f 0 := hadd 0 0
  have h2 : (0 : A) + 0 = 0 := add_zero 0
  rw [h2] at h1
  -- h1 : f 0 = f 0 + f 0, so `f 0 - f 0 = f 0` by `sub_eq_of_eq_add`
  have h4 : f 0 - f 0 = f 0 := sub_eq_of_eq_add h1
  rw [sub_self] at h4
  exact h4.symm

/-- **Descent lemma.** A family `f` of maps that is additive, smul-, mul- and
d-compatible and kills the seeds sends the whole generated ideal into `K`. -/
theorem DGAIdealMember_descent {C D : LevelDGA p S n}
    (seeds : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i))
    (K : HomogeneousDGAIdeal p (S := S) (n := n) D)
    (f : ∀ i, C.P i → D.P i)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    (f_smul : ∀ {i : ℕ} (c : TruncatedWittVector p n S) (a : C.P i), f i (c • a) = c • f i a)
    (f_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j), f (i + j) (C.mul y x) = D.mul (f j y) (f i x))
    (f_d : ∀ {i : ℕ} (x : C.P i), f (i + 1) (C.d x) = D.d (f i x))
    (hseeds : ∀ k (x : C.P k), x ∈ seeds k → f k x ∈ K.carrier k)
    {i : ℕ} (x : C.P i) (hx : DGAIdealMember C seeds i x) :
    f i x ∈ K.carrier i := by
  induction hx with
  | ofSeed _ h => exact hseeds _ _ h
  | @zero i =>
      have h0 : f i (0 : C.P i) = 0 :=
        addMap_zero _ (fun x y => f_add x y)
      rw [h0]; exact Submodule.zero_mem (K.carrier i)
    | @add i a b _ _ iha ihb =>
      have : f i (a + b) = f i a + f i b := f_add a b
      rw [this]
      exact Submodule.add_mem _ iha ihb
      | @neg i a _ iha =>
      have hneg : f i (-a) = -(f i a) := by
        have h1 : f i (a + (-a)) = f i a + f i (-a) := f_add a (-a)
        have h2 : a + (-a) = 0 := add_neg_cancel a
        have h0 : f i (0 : C.P i) = 0 := addMap_zero _ (fun x y => f_add x y)
        rw [h2, h0] at h1
        -- h1 : 0 = f i a + f i (-a)
        have h3 : f i a + f i (-a) = 0 := h1.symm
        exact (neg_eq_iff_add_eq_zero.mpr h3).symm
      rw [hneg]
      exact Submodule.neg_mem _ iha
  | @smul i c a _ iha =>
      have : f i (c • a) = c • f i a := f_smul c a
      rw [this]
      exact Submodule.smul_mem _ c iha
  | @mulLeft i j y x _ ih =>
      have : f (i + j) (C.mul y x) = D.mul (f j y) (f i x) := f_mul x y
      rw [this]
      exact K.mul_left_mem (f i x) (f j y) ih
  | @mulRight i j x y _ ih =>
      have : f (i + j) (C.mul y x) = D.mul (f j y) (f i x) := f_mul x y
      rw [this]
      exact K.mul_right_mem (f i x) (f j y) ih
  | @dMem i x _ ih =>
      have : f (i + 1) (C.d x) = D.d (f i x) := f_d x
      rw [this]
      exact K.d_mem (f i x) ih

end Generated

end LevelDGA

end DRW
