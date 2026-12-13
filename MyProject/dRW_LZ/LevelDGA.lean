import MyProject.dRW_LZ.FVProComplex

/-!
# Single-level differential graded algebra (`LevelDGA`)

A single fixed Witt level `n` of a de Rham–Witt-type tower, stripped of all
`R`/`F`/`V` structure: only the graded-algebra + differential data, exactly the
DGA subset of the `FVProComplex` fields.  This is the object that the
induction step of Theorem 5.6 acts on:

* the raw object `U_{n+1} = PDOmega(W_{n+1}(R), W_{n+1}(S), gamma_{n+1})`
  (packed in `RawPDLevel.lean`),
* the first quotient `overlineU_{n+1} = U_{n+1} / I_{n+1}`,
* the second quotient `W_{n+1} Omega^* = overlineU_{n+1} / J_{n+1}`

are all `LevelDGA`s; `R`/`F`/`V` maps between levels are separate data
constructed on top, never part of the level itself.

No `sorry`.
-/

noncomputable section

universe u v w

namespace DRW

variable (p : ℕ) [Fact p.Prime]

/-- A single fixed Witt level of a graded DGA over `W_n(S)`: the DGA subset
of `FVProComplex` fields, with `n` fixed and no `R`/`F`/`V`. -/
structure LevelDGA (S : Type v) [CommRing S] (n : ℕ) where
  /-- The degree-`i` component. -/
  P : ℕ → Type w
  [addCommGroup : ∀ i, AddCommGroup (P i)]
  [module : ∀ i, Module (TruncatedWittVector p n S) (P i)]
  /-- Multiplication `Pⁱ → Pʲ → P^{j+i}`.  Sum order matches `FVProComplex.mul`
  so ported proofs transfer verbatim. -/
  mul : ∀ {i j : ℕ}, P i → P j → P (j + i)
  /-- The unit `1 ∈ P⁰`. -/
  one : P 0
  /-- The differential `d : Pⁱ → P^{i+1}`. -/
  d : ∀ {i : ℕ}, P i → P (i + 1)
  /-- The structure map `W_n(S) → P⁰`. -/
  scalar : TruncatedWittVector p n S → P 0
  /-- d² = 0. -/
  d_sq : ∀ {i : ℕ} (ω : P i), d (d ω) = 0
  /-- d is additive. -/
  d_add : ∀ {i : ℕ} (ω η : P i), d (ω + η) = d ω + d η
  /-- Right distributivity. -/
  mul_add : ∀ {i j : ℕ} (ω : P i) (η ζ : P j), mul ω (η + ζ) = mul ω η + mul ω ζ
  /-- Left distributivity. -/
  add_mul : ∀ {i j : ℕ} (ω η : P i) (ζ : P j), mul (ω + η) ζ = mul ω ζ + mul η ζ
  /-- `1·ω = ω`. -/
  one_mul : ∀ {i : ℕ} (ω : P i), mul one ω = ω
  /-- `ω·1 = ω` (degree cast as in `FVProComplex`). -/
  mul_one : ∀ {i : ℕ} (ω : P i),
    Eq.mp (congrArg P (by omega : 0 + i = i)) (mul ω one) = ω
  /-- Associativity with degree casts as in `FVProComplex`. -/
  mul_assoc : ∀ {i j k : ℕ} (ω : P i) (η : P j) (ζ : P k),
    Eq.mp (congrArg P (by omega : k + (j + i) = (k + j) + i))
      (mul (mul ω η) ζ) =
    mul ω (mul η ζ)
  /-- Leibniz rule with degree casts as in `FVProComplex`. -/
  d_mul : ∀ {i j : ℕ} (ω : P i) (η : P j),
    d (mul ω η) =
      mul (d ω) η +
      Eq.mp (congrArg P (by omega : (j + 1) + i = (j + i) + 1))
          ((-1 : ℤ) ^ i • mul ω (d η))
  /-- The structure map is multiplicative. -/
  scalar_mul : ∀ (x y : TruncatedWittVector p n S),
    mul (scalar x) (scalar y) = scalar (x * y)
  /-- The structure map sends `1` to `1`. -/
  scalar_one : scalar 1 = one
  /-- The module action agrees with multiplication by the structure map. -/
  scalar_mul' : ∀ {i : ℕ} (a : TruncatedWittVector p n S) (ω : P i),
    mul (scalar a) ω = a • ω

attribute [instance] LevelDGA.addCommGroup LevelDGA.module

namespace LevelDGA

variable {p : ℕ} [Fact p.Prime] {S : Type v} [CommRing S] {n : ℕ} (C : LevelDGA p S n)

theorem mul_zero {i j : ℕ} (ω : C.P i) : C.mul ω (0 : C.P j) = 0 := by
  have h2 := LevelDGA.mul_add C ω (0 : C.P j) (0 : C.P j)
  rw [add_zero] at h2
  have h3 : C.mul ω (0 : C.P j) + C.mul ω (0 : C.P j) = C.mul ω (0 : C.P j) := h2.symm
  have h4 : C.mul ω (0 : C.P j) + C.mul ω (0 : C.P j) - C.mul ω (0 : C.P j) = C.mul ω (0 : C.P j) - C.mul ω (0 : C.P j) := by
    rw [h3]
  simp at h4
  exact h4

theorem zero_mul {i j : ℕ} (ω : C.P j) : C.mul (0 : C.P i) ω = 0 := by
  have h2 := LevelDGA.add_mul C (0 : C.P i) (0 : C.P i) ω
  rw [add_zero] at h2
  have h3 : C.mul (0 : C.P i) ω + C.mul (0 : C.P i) ω = C.mul (0 : C.P i) ω := h2.symm
  have h4 : C.mul (0 : C.P i) ω + C.mul (0 : C.P i) ω - C.mul (0 : C.P i) ω = C.mul (0 : C.P i) ω - C.mul (0 : C.P i) ω := by
    rw [h3]
  simp at h4
  exact h4

theorem d_zero {i : ℕ} : C.d (0 : C.P i) = 0 := by
  have h2 := LevelDGA.d_add C (0 : C.P i) (0 : C.P i)
  rw [add_zero] at h2
  have h3 : C.d (0 : C.P i) + C.d (0 : C.P i) = C.d (0 : C.P i) := h2.symm
  have h4 : C.d (0 : C.P i) + C.d (0 : C.P i) - C.d (0 : C.P i) = C.d (0 : C.P i) - C.d (0 : C.P i) := by
    rw [h3]
  simp at h4
  exact h4






variable {p : ℕ} [Fact p.Prime]

/-- A morphism of `LevelDGA`s over the same base ring `W_n(S)`: additive in
each degree, multiplicative, unit- and d-preserving, scalar-preserving. -/
structure Hom {S : Type v} [CommRing S] {n : ℕ} (C D : LevelDGA p S n) where
  toFun : ∀ i, C.P i → D.P i
  map_add : ∀ {i : ℕ} (x y : C.P i), toFun i (x + y) = toFun i x + toFun i y
  map_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
    toFun (j + i) (C.mul x y) = D.mul (toFun i x) (toFun j y)
  map_one : toFun 0 C.one = D.one
  map_d : ∀ {i : ℕ} (x : C.P i), toFun (i + 1) (C.d x) = D.d (toFun i x)
  map_scalar : ∀ x : TruncatedWittVector p n S, toFun 0 (C.scalar x) = D.scalar x

theorem Hom.map_smul {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : Hom C D) {i : ℕ}
    (a : TruncatedWittVector p n S) (x : C.P i) :
    f.toFun i (a • x) = a • f.toFun i x := by
  rw [← C.scalar_mul' a x]
  have h : f.toFun i (C.mul (C.scalar a) x) =
      D.mul (f.toFun 0 (C.scalar a)) (f.toFun i x) := by
    convert f.map_mul (C.scalar a) x using 1 <;> simp
  rw [h, f.map_scalar, D.scalar_mul']

/-- A `LevelDGA.Hom` preserves integer scalar multiplication. We express the
integer action as the scalar action of the base ring, where `map_smul` applies. -/
theorem Hom.map_zsmul {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : Hom C D) {i : ℕ}
    (z : ℤ) (x : C.P i) :
    f.toFun i (z • x) = z • f.toFun i x := by
  rw [← Int.cast_smul_eq_zsmul
    (R := TruncatedWittVector p n S)]
  rw [f.map_smul]
  rw [Int.cast_smul_eq_zsmul]

/-- A level morphism commutes with transport along an equality of degrees. -/
theorem Hom.map_cast {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : Hom C D) {i j : ℕ}
    (h : i = j) (x : C.P i) :
    f.toFun j (cast (congrArg C.P h) x) =
      cast (congrArg D.P h) (f.toFun i x) := by
  cases h
  rfl

/-- Signed graded commutativity descends along a degreewise-surjective
`LevelDGA.Hom`. This is the quotient-induction principle used for the
Verschiebung and projection-formula quotients. -/
theorem Hom.map_graded_comm_of_surjective
    {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : Hom C D)
    (hsurj : ∀ i, Function.Surjective (f.toFun i))
    (hcomm : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
      C.mul x y =
        Eq.mp (congrArg C.P (Nat.add_comm i j))
          (((-1 : ℤ) ^ (i * j)) • C.mul y x))
    {i j : ℕ} (x : D.P i) (y : D.P j) :
    D.mul x y =
      Eq.mp (congrArg D.P (Nat.add_comm i j))
        (((-1 : ℤ) ^ (i * j)) • D.mul y x) := by
  obtain ⟨a, rfl⟩ := hsurj i x
  obtain ⟨b, rfl⟩ := hsurj j y
  calc
    D.mul (f.toFun i a) (f.toFun j b) =
        f.toFun (j + i) (C.mul a b) := (f.map_mul a b).symm
    _ = f.toFun (j + i)
        (Eq.mp (congrArg C.P (Nat.add_comm i j))
          (((-1 : ℤ) ^ (i * j)) • C.mul b a)) := by
            exact congrArg (f.toFun (j + i)) (hcomm a b)
    _ = Eq.mp (congrArg D.P (Nat.add_comm i j))
          (f.toFun (i + j) (((-1 : ℤ) ^ (i * j)) • C.mul b a)) :=
            f.map_cast (Nat.add_comm i j) _
    _ = Eq.mp (congrArg D.P (Nat.add_comm i j))
          (((-1 : ℤ) ^ (i * j)) • f.toFun (i + j) (C.mul b a)) := by
            rw [f.map_zsmul]
    _ = Eq.mp (congrArg D.P (Nat.add_comm i j))
          (((-1 : ℤ) ^ (i * j)) •
            D.mul (f.toFun j b) (f.toFun i a)) := by
            rw [f.map_mul]

/-- Identity morphism. -/
def Hom.id {S : Type v} [CommRing S] {n : ℕ} (C : LevelDGA p S n) : Hom C C where
  toFun := fun _ x => x
  map_add := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl
  map_d := by intros; rfl
  map_scalar := by intros; rfl

/-- Composition of morphisms. -/
def Hom.comp {S : Type v} [CommRing S] {n : ℕ} {C D E : LevelDGA p S n}
    (g : Hom D E) (f : Hom C D) : Hom C E where
  toFun := fun i x => g.toFun i (f.toFun i x)
  map_add := by
    intro i x y
    rw [f.map_add, g.map_add]
  map_mul := by
    intro i j x y
    rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]
  map_d := by
    intro i x
    rw [f.map_d, g.map_d]
  map_scalar := by
    intro x
    rw [f.map_scalar, g.map_scalar]

/-- Extensionality for morphisms. -/
theorem Hom.ext {S : Type v} [CommRing S] {n : ℕ} {C D : LevelDGA p S n}
    {f g : Hom C D}    (h : ∀ (i : ℕ) (x : C.P i), f.toFun i x = g.toFun i x) : f = g := by
  cases f
  cases g
  simp only [Hom.mk.injEq]
  congr! 1
  funext i x
  exact h i x

/-- A morphism preserves zero. -/
theorem Hom.map_zero {S : Type v} [CommRing S] {n : ℕ} {C D : LevelDGA p S n}
    (f : Hom C D) {i : ℕ} : f.toFun i (0 : C.P i) = 0 := by
  have h1 : f.toFun i (0 : C.P i) + f.toFun i (0 : C.P i) = f.toFun i (0 : C.P i) := by
    rw [← f.map_add (i := i) 0 0, add_zero]
  have h4 : f.toFun i (0 : C.P i) + f.toFun i (0 : C.P i) - f.toFun i (0 : C.P i) = f.toFun i (0 : C.P i) - f.toFun i (0 : C.P i) := by
    rw [h1]
  simp at h4
  exact h4

/-- Additivity implies neg-compatibility. -/
theorem Hom.map_neg {S : Type v} [CommRing S] {n : ℕ} {C D : LevelDGA p S n}
    (f : Hom C D) {i : ℕ} (a : C.P i) :
    f.toFun i (-a) = -f.toFun i a := by
  have h1 : f.toFun i (-a) + f.toFun i a = f.toFun i (-a + a) := (f.map_add (i := i) (-a) a).symm
  rw [neg_add_cancel] at h1
  have h2 : f.toFun i (-a) + f.toFun i a = 0 := h1.trans (Hom.map_zero f)
  rw [eq_neg_iff_add_eq_zero]
  exact h2

/-- Difference preservation. -/
theorem Hom.map_sub {S : Type v} [CommRing S] {n : ℕ} {C D : LevelDGA p S n}
    (f : Hom C D) {i : ℕ} (a b : C.P i) :
    f.toFun i (a - b) = f.toFun i a - f.toFun i b := by
  have h1 := f.map_add (i := i) a (-b)
  rw [sub_eq_add_neg, h1, sub_eq_add_neg, f.map_neg]

/-- Cross-level DGA morphism: a map `C.P i → D.P i` for each degree `i`,
preserving the DGA structure, where `C` lives at level `n+1` and `D` at level `n`.
The scalar compatibility is twisted by the truncation ring hom. -/
structure CrossLevelHom {S : Type v} [CommRing S]
    {n : ℕ} (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n) where
  toFun : ∀ i, C.P i → D.P i
  map_add : ∀ {i : ℕ} (x y : C.P i), toFun i (x + y) = toFun i x + toFun i y
  map_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
    toFun (j + i) (C.mul x y) = D.mul (toFun i x) (toFun j y)
  map_one : toFun 0 C.one = D.one
  map_d : ∀ {i : ℕ} (x : C.P i), toFun (i + 1) (C.d x) = D.d (toFun i x)
  /-- The scalar map: `toFun 0 (C.scalar x) = D.scalar (truncate n x)`. -/
  map_scalar : ∀ (x : TruncatedWittVector p (n + 1) S),
    toFun 0 (C.scalar x) = D.scalar
      (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n) x)

theorem CrossLevelHom.map_smul {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : CrossLevelHom C D) {i : ℕ}
    (a : TruncatedWittVector p (n + 1) S) (x : C.P i) :
    f.toFun i (a • x) =
      TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
        (Nat.le_succ n) a • f.toFun i x := by
  rw [← C.scalar_mul' a x]
  have h : f.toFun i (C.mul (C.scalar a) x) =
      D.mul (f.toFun 0 (C.scalar a)) (f.toFun i x) := by
    convert f.map_mul (C.scalar a) x using 1 <;> simp
  rw [h, f.map_scalar, D.scalar_mul']

/-- Postcomposition of a cross-level DGA morphism with a same-level DGA
homomorphism.  This is the canonical composition used when a cross-level map
is followed by a quotient map. -/
def CrossLevelHom.postcomp {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D E : LevelDGA p S n}
    (f : CrossLevelHom C D) (g : Hom D E) : CrossLevelHom C E where
  toFun := fun i x => g.toFun i (f.toFun i x)
  map_add := by
    intro i x y
    rw [f.map_add, g.map_add]
  map_mul := by
    intro i j x y
    rw [f.map_mul, g.map_mul]
  map_one := by
    rw [f.map_one, g.map_one]
  map_d := by
    intro i x
    rw [f.map_d, g.map_d]
  map_scalar := by
    intro c
    rw [f.map_scalar, g.map_scalar]

/- A Frobenius cross-level morphism has the same DGA laws, but its scalar
map is the level-lowering Frobenius rather than restriction. -/
structure FrobeniusCrossLevelHom {S : Type v} [CommRing S]
    {n : ℕ} (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n) where
  toFun : ∀ i, C.P i → D.P i
  map_add : ∀ {i : ℕ} (x y : C.P i), toFun i (x + y) = toFun i x + toFun i y
  map_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
    toFun (j + i) (C.mul x y) = D.mul (toFun i x) (toFun j y)
  map_one : toFun 0 C.one = D.one
  map_d : ∀ {i : ℕ} (x : C.P i), toFun (i + 1) (C.d x) = D.d (toFun i x)
  map_scalar : ∀ (x : TruncatedWittVector p (n + 1) S),
    toFun 0 (C.scalar x) = D.scalar
      (TruncatedWittVector.truncFrobenius n x)

/- A Frobenius cross-level algebra map deliberately omits `map_d`.  The
   de Rham--Witt Frobenius is not a chain map for the ordinary differential:
   its degree-one component is characterized by the divided relation
   `F(dV x) = d x` (and the corresponding Teichmüller formula).  Keeping
   this interface separate prevents the induction step from assuming the
   false identity `F(d x) = d(F x)`. -/
structure FrobeniusCrossAlgebraMap {S : Type v} [CommRing S]
    {n : ℕ} (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n) where
  toFun : ∀ i, C.P i → D.P i
  map_add : ∀ {i : ℕ} (x y : C.P i), toFun i (x + y) = toFun i x + toFun i y
  map_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
    toFun (j + i) (C.mul x y) = D.mul (toFun i x) (toFun j y)
  map_one : toFun 0 C.one = D.one
  map_scalar : ∀ (x : TruncatedWittVector p (n + 1) S),
    toFun 0 (C.scalar x) = D.scalar
      (TruncatedWittVector.truncFrobenius n x)

theorem FrobeniusCrossAlgebraMap.map_cast {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D)
    {a b : ℕ} (h : a = b) (x : C.P a) :
    f.toFun b (cast (congrArg C.P h) x) =
      cast (congrArg D.P h) (f.toFun a x) := by
  cases h
  rfl

/- A cast-aware form of multiplicativity.  Differential Leibniz proofs
often land in a degree written as an associatively different sum; keeping
the transport here avoids silently relying on proof-irrelevance rewrites at
each induction stage. -/
theorem FrobeniusCrossAlgebraMap.map_mul_cast {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D)
    {i j k : ℕ} (h : j + i = k)
    (x : C.P i) (y : C.P j) :
    f.toFun k (cast (congrArg C.P h) (C.mul x y)) =
      cast (congrArg D.P h)
        (D.mul (f.toFun i x) (f.toFun j y)) := by
  rw [f.map_cast h, f.map_mul]

theorem d_cast {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S n}
    {a b : ℕ} (h : a = b) (x : C.P a) :
    C.d (cast (congrArg C.P h) x) =
      cast (congrArg C.P (congrArg Nat.succ h)) (C.d x) := by
  cases h
  rfl

@[simp] theorem cast_zero {S : Type v} [CommRing S]
    {n : ℕ} {D : LevelDGA p S n} {a b : ℕ} (h : a = b) :
    cast (congrArg D.P h) (0 : D.P a) = 0 := by
  cases h
  rfl

@[simp] theorem eqmp_zero {S : Type v} [CommRing S]
    {n : ℕ} {D : LevelDGA p S n} {a b : ℕ} (h : a = b) :
    Eq.mp (congrArg D.P h) (0 : D.P a) = 0 := by
  cases h
  rfl

theorem FrobeniusCrossAlgebraMap.map_smul {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D) {i : ℕ}
    (a : TruncatedWittVector p (n + 1) S) (x : C.P i) :
    f.toFun i (a • x) =
      TruncatedWittVector.truncFrobenius n a • f.toFun i x := by
  rw [← C.scalar_mul' a x]
  have h : f.toFun i (C.mul (C.scalar a) x) =
      D.mul (f.toFun 0 (C.scalar a)) (f.toFun i x) := by
    convert f.map_mul (C.scalar a) x using 1 <;> simp
  rw [h, f.map_scalar, D.scalar_mul']

theorem FrobeniusCrossAlgebraMap.map_zero {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D) {i : ℕ} :
    f.toFun i (0 : C.P i) = 0 := by
  have h := f.map_add (i := i) (0 : C.P i) 0
  rw [add_zero] at h
  have h' : f.toFun i 0 + f.toFun i 0 = f.toFun i 0 := h.symm
  have h4 : f.toFun i 0 + f.toFun i 0 - f.toFun i 0 =
      f.toFun i 0 - f.toFun i 0 := by rw [h']
  simp at h4
  exact h4

theorem FrobeniusCrossAlgebraMap.map_neg {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D) {i : ℕ} (x : C.P i) :
    f.toFun i (-x) = -f.toFun i x := by
  have h := f.map_add (i := i) (-x) x
  rw [neg_add_cancel, FrobeniusCrossAlgebraMap.map_zero f] at h
  exact (eq_neg_iff_add_eq_zero.mpr h.symm)

theorem FrobeniusCrossAlgebraMap.map_zsmul {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D) {i : ℕ} (z : ℤ) (x : C.P i) :
    f.toFun i (z • x) = z • f.toFun i x := by
  let g : C.P i →+ D.P i :=
    { toFun := f.toFun i
      map_zero' := FrobeniusCrossAlgebraMap.map_zero f
      map_add' := fun a b => f.map_add a b }
  exact _root_.map_zsmul g z x

theorem FrobeniusCrossAlgebraMap.map_sub {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossAlgebraMap C D) {i : ℕ} (a b : C.P i) :
    f.toFun i (a - b) = f.toFun i a - f.toFun i b := by
  rw [sub_eq_add_neg, f.map_add, FrobeniusCrossAlgebraMap.map_neg,
    sub_eq_add_neg]

theorem FrobeniusCrossLevelHom.map_zero {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossLevelHom C D) {i : ℕ} :
    f.toFun i (0 : C.P i) = 0 := by
  have h := f.map_add (i := i) (0 : C.P i) 0
  rw [add_zero] at h
  have h' : f.toFun i 0 + f.toFun i 0 = f.toFun i 0 := h.symm
  have h4 : f.toFun i 0 + f.toFun i 0 - f.toFun i 0 =
      f.toFun i 0 - f.toFun i 0 := by rw [h']
  simp at h4
  exact h4

theorem FrobeniusCrossLevelHom.map_sub {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : FrobeniusCrossLevelHom C D) {i : ℕ} (a b : C.P i) :
    f.toFun i (a - b) = f.toFun i a - f.toFun i b := by
  have h := f.map_add (i := i) (-b) b
  rw [neg_add_cancel, FrobeniusCrossLevelHom.map_zero f] at h
  have hn : f.toFun i (-b) = -f.toFun i b :=
    eq_neg_of_add_eq_zero_left h.symm
  rw [sub_eq_add_neg, f.map_add, hn, sub_eq_add_neg]

theorem CrossLevelHom.map_zero {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : CrossLevelHom C D) {i : ℕ} :
    f.toFun i (0 : C.P i) = 0 := by
  have h := f.map_add (i := i) (0 : C.P i) 0
  rw [add_zero] at h
  have h' : f.toFun i 0 + f.toFun i 0 = f.toFun i 0 := h.symm
  have h4 : f.toFun i 0 + f.toFun i 0 - f.toFun i 0 =
      f.toFun i 0 - f.toFun i 0 := by rw [h']
  simp at h4
  exact h4

theorem CrossLevelHom.map_neg {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : CrossLevelHom C D) {i : ℕ} (a : C.P i) :
    f.toFun i (-a) = -f.toFun i a := by
  have h := f.map_add (i := i) (-a) a
  rw [neg_add_cancel, CrossLevelHom.map_zero f] at h
  exact (eq_neg_iff_add_eq_zero.mpr h.symm)

theorem CrossLevelHom.map_sub {S : Type v} [CommRing S]
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : CrossLevelHom C D) {i : ℕ} (a b : C.P i) :
    f.toFun i (a - b) = f.toFun i a - f.toFun i b := by
  rw [sub_eq_add_neg, f.map_add, CrossLevelHom.map_neg f,
    sub_eq_add_neg]

end LevelDGA


end DRW
