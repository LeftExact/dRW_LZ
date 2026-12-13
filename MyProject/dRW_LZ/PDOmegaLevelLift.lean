import MyProject.dRW_LZ.LevelDGA
import MyProject.dRW_LZ.PDDerivation
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Exterior lift of a degree-1 linear map into a `LevelDGA`

Builds maps `⋀^k M → P k` for the PD/Ω universal arrow
`rawFactor : LevelDGA.Hom (rawPDLevel … n) (levelOf E n)`.
-/

noncomputable section

universe u v w

namespace DRW

open exteriorPower Function

variable {p : ℕ} [Fact p.Prime]
variable {S : Type v} [CommRing S]
variable {n : ℕ}

local notation "W" => TruncatedWittVector p n S

/-- Ordered product of `k` degree-1 elements (left-associated). -/
def LevelDGA.mulOrdered (C : LevelDGA p S n) :
    ∀ k : ℕ, (Fin k → C.P 1) → C.P k
  | 0, _ => C.one
  | 1, v => v ⟨0, Nat.zero_lt_one⟩
  | k + 2, v =>
      let rest : C.P (k + 1) := C.mulOrdered (k + 1) (fun i : Fin (k + 1) => v i.succ)
      Eq.mp (congrArg C.P (by omega : (k + 1) + 1 = k + 2))
        (C.mul (v ⟨0, by omega⟩) rest)

@[simp] theorem LevelDGA.mulOrdered_zero (C : LevelDGA p S n) (v : Fin 0 → C.P 1) :
    C.mulOrdered 0 v = C.one := rfl

@[simp] theorem LevelDGA.mulOrdered_one (C : LevelDGA p S n) (v : Fin 1 → C.P 1) :
    C.mulOrdered 1 v = v ⟨0, Nat.zero_lt_one⟩ := rfl

theorem LevelDGA.d_mulOrdered_eq_zero (C : LevelDGA p S n) (k : ℕ)
    (v : Fin k → C.P 1) (hv : ∀ i, C.d (v i) = 0) :
    C.d (C.mulOrdered k v) = 0 := by
  have hone : C.d C.one = 0 := by
    have h := C.d_mul (i := 0) (j := 0) C.one C.one
    have hm : C.mul (C.d C.one) C.one = C.d C.one := by
      simpa using C.mul_one (i := 1) (C.d C.one)
    rw [C.one_mul] at h
    simpa [C.one_mul, hm] using h
  induction k with
  | zero => simpa using hone
  | succ k ih =>
      cases k with
      | zero => simpa using hv ⟨0, Nat.zero_lt_one⟩
      | succ k =>
          let rest : C.P (k + 1) :=
            C.mulOrdered (k + 1) (fun i : Fin (k + 1) => v i.succ)
          have hrest : C.d rest = 0 := by
            apply ih
            intro i
            exact hv i.succ
          change C.d (C.mul (v ⟨0, by omega⟩) rest) = 0
          rw [C.d_mul, hv, hrest]
          simp [LevelDGA.mul_zero, LevelDGA.zero_mul]

/-- Degree-0 structure elements act centrally from the right. -/
def LevelDGA.HasCentralScalars (C : LevelDGA p S n) : Prop :=
  ∀ {i : ℕ} (ω : C.P i) (a : W),
    Eq.mp (congrArg C.P (by omega : 0 + i = i)) (C.mul ω (C.scalar a)) = a • ω

/-- Degree-1 multiplication is strictly alternating. -/
class HasAlternatingMulDegreeOne (C : LevelDGA p S n) : Prop where
  mul_swap : ∀ (x y : C.P 1), C.mul x y = -C.mul y x
  mul_sq : ∀ (x : C.P 1), C.mul x x = 0

/-- Left cast through `mul`. -/
theorem LevelDGA.mul_eqmp_left {C : LevelDGA p S n} {i i' j : ℕ}
    (h : i = i') (x : C.P i) (y : C.P j) :
    C.mul (Eq.mp (congrArg C.P h) x) y =
      Eq.mp (congrArg C.P (by rw [h] : j + i = j + i')) (C.mul x y) := by
  cases h
  rfl

theorem LevelDGA.eqmp_smul {C : LevelDGA p S n} {a b : ℕ} (h : a = b) (c : W) (x : C.P a) :
    Eq.mp (congrArg C.P h) (c • x) = c • Eq.mp (congrArg C.P h) x := by
  cases h
  rfl

theorem LevelDGA.eqmp_comp {C : LevelDGA p S n} {a b c : ℕ}
    (h₁ : a = b) (h₂ : b = c) (x : C.P a) :
    Eq.mp (congrArg C.P h₂) (Eq.mp (congrArg C.P h₁) x) =
      Eq.mp (congrArg C.P (h₁.trans h₂)) x := by
  cases h₁
  cases h₂
  rfl

/-- `Eq.mp` is independent of which proof of a `Nat` equality is used. -/
theorem LevelDGA.eqmp_proof_irrel {C : LevelDGA p S n} {a b : ℕ}
    (h₁ h₂ : a = b) (x : C.P a) :
    Eq.mp (congrArg C.P h₁) x = Eq.mp (congrArg C.P h₂) x := by
  cases h₁
  rfl

/-- Invert an `Eq.mp` along a `Nat` index equality. -/
theorem LevelDGA.eqmp_symm_eq {C : LevelDGA p S n} {a b : ℕ}
    (h : a = b) (x : C.P a) (y : C.P b)
    (hxy : Eq.mp (congrArg C.P h) x = y) :
    x = Eq.mp (congrArg C.P h.symm) y := by
  cases h
  exact hxy

/-- Left `W`-linearity of `mul` in the first factor. -/
theorem LevelDGA.mul_smul_left (C : LevelDGA p S n) {i j : ℕ}
    (c : W) (a : C.P i) (b : C.P j) :
    C.mul (c • a) b = c • C.mul a b := by
  have ha : c • a = C.mul (C.scalar c) a := (C.scalar_mul' c a).symm
  rw [ha]
  have h1 := C.mul_assoc (C.scalar c) a b
  have h2 : C.mul (C.scalar c) (C.mul a b) = c • C.mul a b := C.scalar_mul' c _
  have h1' : C.mul (C.mul (C.scalar c) a) b = C.mul (C.scalar c) (C.mul a b) := by
    simpa using h1
  rw [h1', h2]

/-- Right `W`-linearity of `mul` in the second factor.

In Lean 4, `Nat.add` recurses on the second argument, so `n + 0 = n` is
definitional while `0 + n = n` is not. Centrality therefore carries an
`Eq.mp` along `0 + i = i`, and associativity carries one along
`j + (0 + i) = (j + 0) + i`. Since `(j + 0) + i` is definitionally `j + i`,
`cases` on the composite cast finishes the proof. -/
theorem LevelDGA.mul_smul_right (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    {i j : ℕ} (a : C.P i) (c : W) (b : C.P j) :
    C.mul a (c • b) = c • C.mul a b := by
  rw [← C.scalar_mul' c b]
  have e : j + (0 + i) = (j + 0) + i := by omega
  have h0i : 0 + i = i := by omega
  have hassoc := C.mul_assoc a (C.scalar c) b
  refine (hassoc.symm).trans ?_
  -- G: Eq.mp e (mul (mul a scalar) b) = c • mul a b
  have hcent' : Eq.mp (congrArg C.P h0i) (C.mul a (C.scalar c)) = c • a := by
    convert hCent a c
  have hpush0 := LevelDGA.mul_eqmp_left (C := C) h0i (C.mul a (C.scalar c)) b
  -- hpush0: mul (Eq.mp h0i (mul a scalar)) b
  --         = Eq.mp (by rw [h0i]) (mul (mul a scalar) b)
  rw [hcent'] at hpush0
  -- hpush0: mul (c•a) b = Eq.mp (by rw [h0i]) (mul (mul a scalar) b)
  have hpush :
      C.mul (c • a) b =
        Eq.mp (congrArg C.P e) (C.mul (C.mul a (C.scalar c)) b) := by
    refine hpush0.trans ?_
    exact LevelDGA.eqmp_proof_irrel
      (by rw [h0i] : j + (0 + i) = j + i) e
      (C.mul (C.mul a (C.scalar c)) b)
  -- Invert: mul (mul a scalar) b = Eq.mp e.symm (mul (c•a) b)
  have hrev :
      C.mul (C.mul a (C.scalar c)) b =
        Eq.mp (congrArg C.P e.symm) (C.mul (c • a) b) :=
    LevelDGA.eqmp_symm_eq e _ _ hpush.symm
  rw [hrev]
  rw [LevelDGA.eqmp_comp e.symm e]
  rw [LevelDGA.mul_smul_left]
  cases (e.symm.trans e) with
  | refl => rfl

/-- Lift of `f : M →ₗ P 1` to `⋀^1 M →ₗ P 1`. -/
noncomputable def LevelDGA.liftExteriorOne (C : LevelDGA p S n)
    {M : Type*} [AddCommGroup M] [Module W M]
    (f : M →ₗ[W] C.P 1) :
    (⋀[W]^1 M) →ₗ[W] C.P 1 :=
  f ∘ₗ (exteriorPower.oneEquiv (R := W) (M := M)).toLinearMap

@[simp] theorem LevelDGA.liftExteriorOne_symm (C : LevelDGA p S n)
    {M : Type*} [AddCommGroup M] [Module W M]
    (f : M →ₗ[W] C.P 1) (m : M) :
    C.liftExteriorOne f ((exteriorPower.oneEquiv (R := W) (M := M)).symm m) = f m := by
  simp [LevelDGA.liftExteriorOne]

/-- Degree-0 component of the PD/Ω lift. -/
def LevelDGA.liftDegreeZero (C : LevelDGA p S n) : W → C.P 0 :=
  C.scalar

@[simp] theorem LevelDGA.liftDegreeZero_one (C : LevelDGA p S n) :
    C.liftDegreeZero 1 = C.one := C.scalar_one

@[simp] theorem LevelDGA.liftDegreeZero_mul (C : LevelDGA p S n) (x y : W) :
    C.liftDegreeZero (x * y) = C.mul (C.liftDegreeZero x) (C.liftDegreeZero y) :=
  (C.scalar_mul x y).symm


/-- Helper: `Eq.mp` preserves addition. -/
theorem LevelDGA.eqmp_add {C : LevelDGA p S n} {a b : ℕ} (h : a = b) (x y : C.P a) :
    Eq.mp (congrArg C.P h) (x + y) =
      Eq.mp (congrArg C.P h) x + Eq.mp (congrArg C.P h) y := by
  cases h; rfl

/-- `mulOrdered` is additive in each argument. -/
theorem LevelDGA.mulOrdered_update_add (C : LevelDGA p S n)
    (k : ℕ) (v : Fin k → C.P 1) (j : Fin k) (x y : C.P 1) :
    C.mulOrdered k (Function.update v j (x + y)) =
      C.mulOrdered k (Function.update v j x) +
        C.mulOrdered k (Function.update v j y) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.eq_zero j]
      simp [mulOrdered, Function.update]
    | succ k' =>
      cases j using Fin.cases with
      | zero =>
        have hrest : (fun i : Fin (k' + 1) => Function.update v 0 (x + y) i.succ) =
            (fun i => v i.succ) := by
          ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ v
        have hrestx : (fun i : Fin (k' + 1) => Function.update v 0 x i.succ) =
            (fun i => v i.succ) := by
          ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ v
        have hresty : (fun i : Fin (k' + 1) => Function.update v 0 y i.succ) =
            (fun i => v i.succ) := by
          ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ v
        dsimp only [mulOrdered]
        have h0 : Function.update v (0 : Fin (k' + 2)) (x + y) ⟨0, by omega⟩ = x + y := by
          simp [Function.update]
        have h0x : Function.update v (0 : Fin (k' + 2)) x ⟨0, by omega⟩ = x := by
          simp [Function.update]
        have h0y : Function.update v (0 : Fin (k' + 2)) y ⟨0, by omega⟩ = y := by
          simp [Function.update]
        simp_rw [h0, h0x, h0y, hrest, hrestx, hresty]
        have e : (k' + 1) + 1 = k' + 2 := by omega
        have hmul2 := C.add_mul x y
          (C.mulOrdered (k' + 1) (fun i : Fin (k' + 1) => v i.succ))
        have hcast := congrArg (Eq.mp (congrArg C.P e)) hmul2
        rw [LevelDGA.eqmp_add e] at hcast
        exact hcast
      | succ j' =>
        have hhead : Function.update v (j'.succ) (x + y) ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
          Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j')) (x + y) v
        have hheadx : Function.update v (j'.succ) x ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
          Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j')) x v
        have hheady : Function.update v (j'.succ) y ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
          Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j')) y v
        have hrest : (fun i : Fin (k' + 1) => Function.update v j'.succ (x + y) i.succ) =
            Function.update (fun i => v i.succ) j' (x + y) := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [Function.update]
          · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        have hrestx : (fun i : Fin (k' + 1) => Function.update v j'.succ x i.succ) =
            Function.update (fun i => v i.succ) j' x := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [Function.update]
          · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        have hresty : (fun i : Fin (k' + 1) => Function.update v j'.succ y i.succ) =
            Function.update (fun i => v i.succ) j' y := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [Function.update]
          · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        dsimp only [mulOrdered]
        simp_rw [hhead, hheadx, hheady, hrest, hrestx, hresty]
        have ih' := ih (fun i : Fin (k' + 1) => v i.succ) j'
        have hchain :
            C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (k' + 1) (Function.update (fun i => v i.succ) j' (x + y))) =
              C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (k' + 1) (Function.update (fun i => v i.succ) j' x)) +
              C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (k' + 1) (Function.update (fun i => v i.succ) j' y)) := by
          rw [ih', C.mul_add]
        have e : (k' + 1) + 1 = k' + 2 := by omega
        have hcast := congrArg (Eq.mp (congrArg C.P e)) hchain
        rw [LevelDGA.eqmp_add e] at hcast
        exact hcast

/-- `mulOrdered` is `W`-linear in each argument. -/
theorem LevelDGA.mulOrdered_update_smul (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    (k : ℕ) (v : Fin k → C.P 1) (j : Fin k) (c : W) (x : C.P 1) :
    C.mulOrdered k (Function.update v j (c • x)) =
      c • C.mulOrdered k (Function.update v j x) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.eq_zero j]
      simp [mulOrdered, Function.update]
    | succ k' =>
      cases j using Fin.cases with
      | zero =>
        have hrest : (fun i : Fin (k' + 1) => Function.update v 0 (c • x) i.succ) =
            (fun i => v i.succ) := by
          ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ v
        have hrestx : (fun i : Fin (k' + 1) => Function.update v 0 x i.succ) =
            (fun i => v i.succ) := by
          ext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ v
        dsimp only [mulOrdered]
        have h0 : Function.update v (0 : Fin (k' + 2)) (c • x) ⟨0, by omega⟩ = c • x := by
          simp [Function.update]
        have h0x : Function.update v (0 : Fin (k' + 2)) x ⟨0, by omega⟩ = x := by
          simp [Function.update]
        simp_rw [h0, h0x, hrest, hrestx]
        have e : (k' + 1) + 1 = k' + 2 := by omega
        have hmul := LevelDGA.mul_smul_left C c x
          (C.mulOrdered (k' + 1) (fun i : Fin (k' + 1) => v i.succ))
        have hcast := congrArg (Eq.mp (congrArg C.P e)) hmul
        rw [LevelDGA.eqmp_smul e c] at hcast
        exact hcast
      | succ j' =>
        have hhead : Function.update v (j'.succ) (c • x) ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
          Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j')) (c • x) v
        have hheadx : Function.update v (j'.succ) x ⟨0, by omega⟩ = v ⟨0, by omega⟩ :=
          Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j')) x v
        have hrest : (fun i : Fin (k' + 1) => Function.update v j'.succ (c • x) i.succ) =
            Function.update (fun i => v i.succ) j' (c • x) := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [Function.update]
          · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        have hrestx : (fun i : Fin (k' + 1) => Function.update v j'.succ x i.succ) =
            Function.update (fun i => v i.succ) j' x := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp [Function.update]
          · have hne : i.succ ≠ j'.succ := fun h => hi (Fin.succ_injective _ h)
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        dsimp only [mulOrdered]
        simp_rw [hhead, hheadx, hrest, hrestx]
        have ih' := ih (fun i : Fin (k' + 1) => v i.succ) j'
        have hchain :
            C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (k' + 1) (Function.update (fun i => v i.succ) j' (c • x))) =
              c • C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (k' + 1) (Function.update (fun i => v i.succ) j' x)) := by
          rw [ih', LevelDGA.mul_smul_right C hCent]
        have e : (k' + 1) + 1 = k' + 2 := by omega
        have hcast := congrArg (Eq.mp (congrArg C.P e)) hchain
        rw [LevelDGA.eqmp_smul e c] at hcast
        exact hcast

/-- `mulOrdered` as a multilinear map (needs centrality for right `smul`). -/
noncomputable def LevelDGA.mulOrderedML (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    (k : ℕ) : MultilinearMap W (fun _ : Fin k => C.P 1) (C.P k) where
  toFun := C.mulOrdered k
  map_update_add' := fun v j x y => by convert C.mulOrdered_update_add k v j x y
  map_update_smul' := fun v j c x => by convert C.mulOrdered_update_smul hCent k v j c x


/-- Right cast through `mul`. -/
theorem LevelDGA.mul_eqmp_right {C : LevelDGA p S n} {i j j' : ℕ}
    (h : j = j') (x : C.P i) (y : C.P j) :
    C.mul x (Eq.mp (congrArg C.P h) y) =
      Eq.mp (congrArg C.P (by rw [h] : j + i = j' + i)) (C.mul x y) := by
  cases h; rfl

/-- If the first two degree-1 factors agree, the ordered product vanishes. -/
theorem LevelDGA.mulOrdered_eq_zero_of_head_eq (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] (k : ℕ) (v : Fin (k + 2) → C.P 1)
    (hv : v ⟨0, by omega⟩ = v ⟨1, by omega⟩) :
    C.mulOrdered (k + 2) v = 0 := by
  induction k with
  | zero =>
    dsimp only [mulOrdered]
    have hs : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = (⟨1, by omega⟩ : Fin 2) := rfl
    rw [hs]
    have hsq : C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 0 := by
      rw [← hv]
      exact HasAlternatingMulDegreeOne.mul_sq (C := C) (v ⟨0, by omega⟩)
    rw [hsq]
    exact LevelDGA.eqmp_zero (by omega)
  | succ k _ih =>
    dsimp only [mulOrdered]
    have hs : (⟨0, by omega⟩ : Fin (k + 2)).succ = (⟨1, by omega⟩ : Fin (k + 3)) := rfl
    rw [hs]
    rw [LevelDGA.mul_eqmp_right (by omega : (k + 1) + 1 = k + 2)]
    rw [LevelDGA.eqmp_comp (by omega) (by omega)]
    have hassoc :=
      (C.mul_assoc (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
        (C.mulOrdered (k + 1) (fun i : Fin (k + 1) => v i.succ.succ))).symm
    rw [hassoc]
    rw [LevelDGA.eqmp_comp (by omega) (by omega)]
    have hsq : C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 0 := by
      rw [← hv]
      exact HasAlternatingMulDegreeOne.mul_sq (C := C) (v ⟨0, by omega⟩)
    rw [hsq, C.zero_mul]
    exact LevelDGA.eqmp_zero (by omega)


/-- Left multiplication by a negation. -/
theorem LevelDGA.mul_neg_left (C : LevelDGA p S n) {i j : ℕ}
    (x : C.P i) (y : C.P j) :
    C.mul (-x) y = -C.mul x y := by
  have h := C.add_mul (-x) x y
  rw [neg_add_cancel, C.zero_mul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Right multiplication by a negation. -/
theorem LevelDGA.mul_neg_right (C : LevelDGA p S n) {i j : ℕ}
    (x : C.P i) (y : C.P j) :
    C.mul x (-y) = -C.mul x y := by
  have h := C.mul_add x (-y) y
  rw [neg_add_cancel, C.mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Negation passes through a degree `Eq.mp`. -/
theorem LevelDGA.eqmp_neg {C : LevelDGA p S n} {a b : ℕ} (h : a = b) (x : C.P a) :
    Eq.mp (congrArg C.P h) (-x) = -Eq.mp (congrArg C.P h) x := by
  cases h; rfl


/-- Swap an arbitrary adjacent pair `i` and `i.succ`, compared by `Fin.val`. -/
def LevelDGA.swapAdjacent {α : Type*} {m : ℕ} (v : Fin (m + 2) → α)
    (i : Fin (m + 1)) : Fin (m + 2) → α :=
  fun j =>
    if j.1 = i.1 then v ⟨i.1 + 1, by omega⟩
    else if j.1 = i.1 + 1 then v ⟨i.1, by omega⟩
    else v j

/-- Family with indices `0` and `1` exchanged. -/
def LevelDGA.swap01 {α : Type*} {m : ℕ} (v : Fin (m + 2) → α) : Fin (m + 2) → α :=
  swapAdjacent v (0 : Fin (m + 1))

@[simp] lemma LevelDGA.swap01_zero {α} {m : ℕ} (v : Fin (m + 2) → α) :
    swap01 v ⟨0, by omega⟩ = v ⟨1, by omega⟩ := by
  simp [swap01, swapAdjacent]

@[simp] lemma LevelDGA.swap01_one {α} {m : ℕ} (v : Fin (m + 2) → α) :
    swap01 v ⟨1, by omega⟩ = v ⟨0, by omega⟩ := by
  simp [swap01, swapAdjacent]

lemma LevelDGA.swap01_succ_succ {α} {m : ℕ} (v : Fin (m + 2) → α) (i : Fin m) :
    swap01 v i.succ.succ = v i.succ.succ := by
  simp [swap01, swapAdjacent]

lemma LevelDGA.swapAdjacent_of_ne {α} {m : ℕ} (v : Fin (m + 2) → α)
    (i : Fin (m + 1)) (j : Fin (m + 2))
    (h0 : j.1 ≠ i.1) (h1 : j.1 ≠ i.1 + 1) :
    swapAdjacent v i j = v j := by
  simp [swapAdjacent, h0, h1]

/-- Factor the leading binary product out of `mulOrdered`. -/
theorem LevelDGA.mulOrdered_factor2 (C : LevelDGA p S n) (m : ℕ)
    (v : Fin (m + 2) → C.P 1) :
    C.mulOrdered (m + 2) v =
      Eq.mp (congrArg C.P (by omega : m + (1 + 1) = m + 2))
        (C.mul (C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩))
          (C.mulOrdered m (fun i : Fin m => v i.succ.succ))) := by
  cases m with
  | zero =>
    dsimp only [mulOrdered]
    have hs : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = (⟨1, by omega⟩ : Fin 2) := rfl
    rw [hs]
    simpa [mulOrdered] using
      (C.mul_one (C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩))).symm
  | succ m =>
    change
      Eq.mp (congrArg C.P (by omega : (m + 2) + 1 = m + 3))
          (C.mul (v ⟨0, by omega⟩)
            (C.mulOrdered (m + 2) (fun i : Fin (m + 2) => v i.succ))) =
        Eq.mp (congrArg C.P (by omega : (m + 1) + (1 + 1) = m + 3))
          (C.mul (C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩))
            (C.mulOrdered (m + 1) (fun i : Fin (m + 1) => v i.succ.succ)))
    have hrest :
        C.mulOrdered (m + 2) (fun i : Fin (m + 2) => v i.succ) =
          Eq.mp (congrArg C.P (by omega : (m + 1) + 1 = m + 2))
            (C.mul (v (⟨0, by omega⟩ : Fin (m + 2)).succ)
              (C.mulOrdered (m + 1) (fun i : Fin (m + 1) => v i.succ.succ))) := by
      change
          Eq.mp (congrArg C.P (by omega : (m + 1) + 1 = m + 2))
              (C.mul ((fun i : Fin (m + 2) => v i.succ) ⟨0, by omega⟩)
                (C.mulOrdered (m + 1)
                  (fun i : Fin (m + 1) => (fun j : Fin (m + 2) => v j.succ) i.succ))) =
            Eq.mp (congrArg C.P (by omega : (m + 1) + 1 = m + 2))
              (C.mul (v (⟨0, by omega⟩ : Fin (m + 2)).succ)
                (C.mulOrdered (m + 1) (fun i : Fin (m + 1) => v i.succ.succ)))
      rfl
    have hs : (⟨0, by omega⟩ : Fin (m + 2)).succ = (⟨1, by omega⟩ : Fin (m + 3)) := rfl
    rw [hrest, hs]
    rw [LevelDGA.mul_eqmp_right (by omega)]
    rw [LevelDGA.eqmp_comp (by omega) (by omega)]
    have hA :=
      (C.mul_assoc (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
        (C.mulOrdered (m + 1) (fun i : Fin (m + 1) => v i.succ.succ))).symm
    rw [hA]
    rw [LevelDGA.eqmp_comp (by omega) (by omega)]

/-- Swapping the first two factors introduces a minus sign. -/
theorem LevelDGA.mulOrdered_swap01 (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] (m : ℕ) (v : Fin (m + 2) → C.P 1) :
    C.mulOrdered (m + 2) (swap01 v) = -C.mulOrdered (m + 2) v := by
  rw [mulOrdered_factor2 C m (swap01 v), mulOrdered_factor2 C m v]
  have htail :
      (fun i : Fin m => swap01 v i.succ.succ) = fun i : Fin m => v i.succ.succ := by
    funext i; exact swap01_succ_succ v i
  rw [swap01_zero, swap01_one, htail]
  rw [HasAlternatingMulDegreeOne.mul_swap (C := C) (v ⟨1, by omega⟩) (v ⟨0, by omega⟩)]
  rw [mul_neg_left]
  exact LevelDGA.eqmp_neg (by omega) _


/-- Vanishing on an adjacent equal pair at any position (no swap needed). -/
theorem LevelDGA.mulOrdered_eq_zero_of_adjacent_eq (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] :
    ∀ (m : ℕ) (v : Fin (m + 2) → C.P 1) (i : Fin (m + 1)),
      v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ →
      C.mulOrdered (m + 2) v = 0 := by
  intro m
  induction m with
  | zero =>
    intro v i hv
    have hi : i = (0 : Fin 1) := Fin.ext (by omega)
    subst hi
    exact C.mulOrdered_eq_zero_of_head_eq 0 v hv
  | succ m ih =>
    intro v i hv
    cases i using Fin.cases with
    | zero =>
      exact C.mulOrdered_eq_zero_of_head_eq (m + 1) v hv
    | succ i' =>
      have hrest :
          (fun j : Fin (m + 2) => v j.succ) ⟨i'.1, by omega⟩ =
            (fun j : Fin (m + 2) => v j.succ) ⟨i'.1 + 1, by omega⟩ := by
        simpa [Fin.val_succ] using hv
      have hz := ih (fun j : Fin (m + 2) => v j.succ) i' hrest
      have e : (m + 2) + 1 = m + 3 := by omega
      have hunfold :
          C.mulOrdered (m + 3) v =
            Eq.mp (congrArg C.P e)
              (C.mul (v ⟨0, by omega⟩)
                (C.mulOrdered (m + 2) (fun j : Fin (m + 2) => v j.succ))) := by
        rfl
      rw [hunfold, hz, C.mul_zero]
      exact LevelDGA.eqmp_zero e

/-! An ordered product is a left-associated product of its head and tail. -/
theorem LevelDGA.mulOrdered_cons (C : LevelDGA p S n) (k : ℕ)
    (x : C.P 1) (v : Fin k → C.P 1) :
    C.mulOrdered (k + 1) (Fin.cons x v) =
      C.mul x (C.mulOrdered k v) := by
  cases k with
  | zero =>
      simpa [mulOrdered] using (C.mul_one x).symm
  | succ k =>
      rfl

/-! Ordered products are invariant under a degree equality, after transporting
the indexing family by the inverse equality. -/
theorem LevelDGA.mulOrdered_cast (C : LevelDGA p S n)
    {a b : ℕ} (h : a = b) (v : Fin a → C.P 1) :
    Eq.mp (congrArg C.P h) (C.mulOrdered a v) =
      C.mulOrdered b (fun i => v (Fin.cast h.symm i)) := by
  cases h
  rfl

/-! Multiplication commutes with the transports induced by equal degree
indices.  These lemmas keep the dependent casts out of the main induction. -/
theorem LevelDGA.mul_cast_right (C : LevelDGA p S n)
    {i j k : ℕ} (h : j = k) (x : C.P i) (y : C.P j) :
    Eq.mp (congrArg C.P (by omega : j + i = k + i)) (C.mul x y) =
      C.mul x (Eq.mp (congrArg C.P h) y) := by
  cases h
  rfl

theorem LevelDGA.mul_cast_left (C : LevelDGA p S n)
    {i j k : ℕ} (h : i = k) (x : C.P i) (y : C.P j) :
    Eq.mp (congrArg C.P (by omega : j + i = j + k)) (C.mul x y) =
      C.mul (Eq.mp (congrArg C.P h) x) y := by
  cases h
  rfl

theorem LevelDGA.mul_cast_right_comp (C : LevelDGA p S n)
    {i j k l : ℕ} (h : j = k)
    (h₁ : j + i = l) (h₂ : k + i = l)
    (x : C.P i) (y : C.P j) :
    Eq.mp (congrArg C.P h₁) (C.mul x y) =
      Eq.mp (congrArg C.P h₂)
        (C.mul x (Eq.mp (congrArg C.P h) y)) := by
  cases h
  rfl

theorem LevelDGA.cast_cast (C : LevelDGA p S n)
    {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : C.P a) :
    Eq.mp (congrArg C.P h₂) (Eq.mp (congrArg C.P h₁) x) =
      Eq.mp (congrArg C.P (h₁.trans h₂)) x := by
  cases h₁
  cases h₂
  rfl

/-! The only non-definitional `Fin` transport needed when peeling the first
entry from a concatenated tuple. -/
theorem fin_append_cons_cast {α : Sort*} (m q : ℕ)
    (v : Fin (m + 1) → α) (w : Fin q → α)
    (h : m + 1 + q = (m + q) + 1) :
    Fin.append v w =
      (fun i : Fin (m + 1 + q) =>
        @Fin.cons (m + q) (fun _ => α) (v 0)
          (Fin.append (fun j : Fin m => v j.succ) w) (Fin.cast h i)) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> clear i
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.append_left]
      have hi : Fin.cast h (Fin.castAdd q 0) = (0 : Fin (m + q + 1)) := by
        apply Fin.ext
        rfl
      rw [hi, Fin.cons_zero]
    · rw [Fin.append_left]
      have hi : Fin.cast h (Fin.castAdd q j.succ) =
          (Fin.succ (Fin.castAdd q j) : Fin (m + q + 1)) := by
        apply Fin.ext
        rfl
      rw [hi, Fin.cons_succ]
      rw [Fin.append_left]
  · intro i
    rw [Fin.append_right]
    have hi : Fin.cast h (Fin.natAdd (m + 1) i) =
        (Fin.succ (Fin.natAdd m i) : Fin (m + q + 1)) := by
      apply Fin.ext
      simp [Fin.cast, Fin.natAdd]
      omega
    rw [hi, Fin.cons_succ, Fin.append_right]

/-! Concatenating two tuples gives the product of their ordered products. -/
theorem LevelDGA.mulOrdered_append (C : LevelDGA p S n)
    (m q : ℕ) (v : Fin m → C.P 1) (w : Fin q → C.P 1) :
    Eq.mp (congrArg C.P (by omega : m + q = q + m))
        (C.mulOrdered (m + q) (Fin.append v w)) =
      C.mul (C.mulOrdered m v) (C.mulOrdered q w) := by
  induction m with
  | zero =>
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      have hfun :
          (fun i : Fin q => Fin.append Fin.elim0 w (Fin.cast (by omega : q = 0 + q) i)) = w := by
        funext i
        rw [Fin.elim0_append]
        simp
      have hcast := C.mulOrdered_cast (by omega : 0 + q = q) (Fin.append Fin.elim0 w)
      rw [hcast, hfun, mulOrdered_zero, C.one_mul]
  | succ m ihm =>
      let tail : Fin (m + q) → C.P 1 :=
        Fin.append (fun i : Fin m => v i.succ) w
      let u : Fin ((m + q) + 1) → C.P 1 :=
        @Fin.cons (m + q) (fun _ => C.P 1) (v 0) tail
      have h : m + 1 + q = (m + q) + 1 := by omega
      have happ := fin_append_cons_cast m q v w h
      have hmulfun := congrArg (C.mulOrdered (m + 1 + q)) happ
      have hrec := C.mulOrdered_cast h.symm u
      have hrec' :
          C.mulOrdered (m + 1 + q) (Fin.append v w) =
            Eq.mp (congrArg C.P h.symm) (C.mulOrdered ((m + q) + 1) u) := by
        rw [hmulfun]
        simpa [u, Function.comp_def] using hrec.symm
      rw [hrec']
      rw [C.mulOrdered_cons]
      have htail := C.mulOrdered_cast (by omega : m + q = q + m) tail
      have hassoc := C.mul_assoc (v 0)
        (C.mulOrdered m (fun i : Fin m => v i.succ))
        (C.mulOrdered q w)
      have hvcons : v = Fin.cons (v 0) (fun i : Fin m => v i.succ) := by
        funext i
        refine Fin.cases rfl (fun j => rfl) i
      rw [hvcons, C.mulOrdered_cons m (v 0) (fun i : Fin m => v i.succ)]
      simp only [Fin.cons_zero]
      have htailEq : m + q = q + m := by omega
      have houter : m + 1 + q = q + (m + 1) := by omega
      have hcomp : (m + q) + 1 = q + (m + 1) := h.symm.trans houter
      have hright : (q + m) + 1 = q + (m + 1) := by omega
      have hcast := C.cast_cast h.symm houter
        (C.mul (v 0) (C.mulOrdered (m + q) tail))
      rw [hcast]
      rw [C.mul_cast_right_comp htailEq hcomp hright (v 0)
        (C.mulOrdered (m + q) tail)]
      have hi := ihm (fun i : Fin m => v i.succ)
      rw [hi]
      simpa using hassoc.symm

/-! Swapping any adjacent pair changes the sign of an ordered product. -/
theorem LevelDGA.mulOrdered_swapAdjacent (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] (m : ℕ) (v : Fin (m + 2) → C.P 1)
    (i : Fin (m + 1)) :
    C.mulOrdered (m + 2) (swapAdjacent v i) =
      -C.mulOrdered (m + 2) v := by
  induction m with
  | zero =>
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      subst hi
      simpa [swap01] using C.mulOrdered_swap01 0 v
  | succ m ih =>
      cases i using Fin.cases with
      | zero =>
          simpa [swap01] using C.mulOrdered_swap01 (m + 1) v
      | succ i =>
          let tail : Fin (m + 2) → C.P 1 := fun j => v j.succ
          have htail := ih tail i
          have hfun : swapAdjacent v i.succ =
              Fin.cons (v ⟨0, by omega⟩) (swapAdjacent tail i) := by
            funext j
            cases j using Fin.cases with
            | zero => rfl
            | succ j =>
                simp [tail, swapAdjacent]
          have hvc : v = Fin.cons (v ⟨0, by omega⟩) tail := by
            funext j
            cases j using Fin.cases with
            | zero => rfl
            | succ j => rfl
          rw [hfun, hvc, C.mulOrdered_cons, C.mulOrdered_cons, htail,
            C.mul_neg_right]
          rfl

/-! Move an equal factor next to the head by adjacent transpositions. -/
theorem LevelDGA.mulOrdered_eq_zero_of_head_eq_at (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] (m : ℕ) (j : Fin (m + 2))
    (v : Fin (m + 2) → C.P 1)
    (h : v ⟨0, by omega⟩ = v j) (hne : (⟨0, by omega⟩ : Fin (m + 2)) ≠ j) :
    C.mulOrdered (m + 2) v = 0 := by
  revert v
  induction j using Fin.induction with
  | zero =>
      exact (hne rfl).elim
  | succ j ih =>
      intro v h
      by_cases hj : j = 0
      · subst j
        exact C.mulOrdered_eq_zero_of_head_eq m v h
      · let w := swapAdjacent v j
        have hjpos : 0 < j.1 := by
          exact Nat.pos_of_ne_zero (fun hz => hj (Fin.ext hz))
        have hw : w ⟨0, by omega⟩ = w j.castSucc := by
          rw [show w ⟨0, by omega⟩ = v ⟨0, by omega⟩ by
            apply LevelDGA.swapAdjacent_of_ne v j
            · simpa using (Nat.ne_of_gt hjpos).symm
            · exact Nat.zero_ne_add_one _]
          simp [w, swapAdjacent]
          exact h
        have hne' : (⟨0, by omega⟩ : Fin (m + 2)) ≠ j.castSucc := by
          intro heq
          apply hj
          apply Fin.ext
          simpa using (congrArg Fin.val heq).symm
        have hz : C.mulOrdered (m + 2) w = 0 := ih hne' w hw
        have hs := C.mulOrdered_swapAdjacent m v j
        rw [hs] at hz
        exact neg_eq_zero.mp hz

/-! The full relation needed by the exterior-power presentation. -/
class HasAlternatingMulOrdered (C : LevelDGA p S n) : Prop where
  map_eq_zero_of_eq : ∀ (k : ℕ) (v : Fin k → C.P 1) (i j : Fin k),
    v i = v j → i ≠ j → C.mulOrdered k v = 0

/-! Full alternating relation for ordered products. -/
theorem LevelDGA.mulOrdered_eq_zero_of_eq (C : LevelDGA p S n)
    [HasAlternatingMulDegreeOne C] (k : ℕ) (v : Fin k → C.P 1)
    (i j : Fin k) (h : v i = v j) (hne : i ≠ j) :
    C.mulOrdered k v = 0 := by
  induction k with
  | zero =>
      exact Fin.elim0 i
  | succ k ih =>
      cases k with
      | zero =>
          have hi : i = (0 : Fin 1) := Fin.ext (by omega)
          have hj : j = (0 : Fin 1) := Fin.ext (by omega)
          exact (hne (hi.trans hj.symm)).elim
      | succ m =>
          cases i using Fin.cases with
          | zero =>
              exact C.mulOrdered_eq_zero_of_head_eq_at m j v h hne
          | succ i =>
              cases j using Fin.cases with
              | zero =>
                  exact C.mulOrdered_eq_zero_of_head_eq_at m i.succ v h.symm hne.symm
              | succ j =>
                  let tail : Fin (m + 1) → C.P 1 := fun r => v r.succ
                  have ht : tail i = tail j := h
                  have hne' : i ≠ j := by
                    intro hij
                    apply hne
                    simpa using congrArg Fin.succ hij
                  have hz : C.mulOrdered (m + 1) tail = 0 := ih tail i j ht hne'
                  have hvc : v = Fin.cons (v ⟨0, by omega⟩) tail := by
                    funext r
                    cases r using Fin.cases with
                    | zero => rfl
                    | succ r => rfl
                  rw [show C.mulOrdered (m + 2) v =
                      C.mul (v ⟨0, by omega⟩) (C.mulOrdered (m + 1) tail) by
                        rw [hvc]
                        exact C.mulOrdered_cons (m + 1)
                          (v ⟨0, by omega⟩) tail]
                  rw [hz, C.mul_zero]

theorem LevelDGA.hasAlternatingMulOrdered
    (C : LevelDGA p S n) [HasAlternatingMulDegreeOne C] :
    HasAlternatingMulOrdered C where
  map_eq_zero_of_eq := fun k v i j h hne =>
    C.mulOrdered_eq_zero_of_eq k v i j h hne

instance LevelDGA.instHasAlternatingMulOrdered
    (C : LevelDGA p S n) [HasAlternatingMulDegreeOne C] :
    HasAlternatingMulOrdered C := C.hasAlternatingMulOrdered

/-! ## Exterior-power lift

The exterior-power universal property requires vanishing whenever two input
vectors coincide.  Degree-one skew-commutativity alone is deliberately not
silently treated as enough here: the target law is recorded explicitly in
`HasAlternatingMulOrdered`.  This keeps the universal-factor construction
honest for arbitrary target complexes and makes the missing target-category
obligation visible at its first use.
-/

noncomputable def LevelDGA.mulOrderedAlternating
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    [HasAlternatingMulOrdered C] (k : ℕ) :
    C.P 1 [⋀^Fin k]→ₗ[W] C.P k where
  toMultilinearMap := C.mulOrderedML hCent k
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact HasAlternatingMulOrdered.map_eq_zero_of_eq k v i j hij hne

@[simp] theorem LevelDGA.mulOrderedAlternating_apply
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    [HasAlternatingMulOrdered C] (k : ℕ) (v : Fin k → C.P 1) :
    C.mulOrderedAlternating hCent k v = C.mulOrdered k v := rfl

/-- The genuine linear map induced by the alternating ordered product. -/
noncomputable def LevelDGA.liftExterior
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    [HasAlternatingMulOrdered C] {M : Type*}
    [AddCommGroup M] [Module W M]
    (f : M →ₗ[W] C.P 1) (k : ℕ) :
    (⋀[W]^k M) →ₗ[W] C.P k :=
  exteriorPower.alternatingMapLinearEquiv
    ((C.mulOrderedAlternating hCent k).compLinearMap f)

theorem LevelDGA.liftExterior_comp_ιMulti
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    [HasAlternatingMulOrdered C] {M : Type*}
    [AddCommGroup M] [Module W M]
    (f : M →ₗ[W] C.P 1) (k : ℕ) (v : Fin k → M) :
    C.liftExterior hCent f k (exteriorPower.ιMulti W k v) =
      C.mulOrdered k (fun i => f (v i)) := by
  change exteriorPower.alternatingMapLinearEquiv
      ((C.mulOrderedAlternating hCent k).compLinearMap f)
      (exteriorPower.ιMulti W k v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end DRW
