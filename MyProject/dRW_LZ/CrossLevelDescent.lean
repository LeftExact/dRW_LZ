import MyProject.dRW_LZ.LevelQuotient

/-! Generic quotient-theoretic lemmas for additive cross-level maps. -/

open DRW DRWWittVector WittVector

noncomputable section

universe u v

namespace DRW

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem crossMap_zero {n : ℕ} {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n} (f : ∀ i, C.P i → D.P i)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    {i : ℕ} :
    f i (0 : C.P i) = (0 : D.P i) :=
  LevelDGA.addMap_zero (f i) (fun a b => f_add a b)

theorem crossMap_neg {n : ℕ} {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n} (f : ∀ i, C.P i → D.P i)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    {i : ℕ} (a : C.P i) :
    f i (-a) = -f i a := by
  have h1 : f i (a + (-a)) = f i a + f i (-a) := f_add a (-a)
  have h0 : f i (0 : C.P i) = (0 : D.P i) := crossMap_zero p f f_add
  rw [add_neg_cancel, h0] at h1
  rw [eq_neg_iff_add_eq_zero]
  rw [add_comm]
  exact h1.symm

theorem crossLevel_kills_member {n : ℕ}
    (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p (n + 1) S) (C.P i))
    (f : ∀ i, C.P i → D.P i)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    (f_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S) (a : C.P i),
      f i (c • a) = TruncatedWittVector.truncFrobenius n c • f i a)
    (f_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
      f (i + j) (C.mul y x) = D.mul (f j y) (f i x))
    (f_d : ∀ {i : ℕ} (x : C.P i), f (i + 1) (C.d x) = D.d (f i x))
    (hseeds : ∀ k (x : C.P k), x ∈ seeds k → f k x = 0)
    {i : ℕ} (x : C.P i)
    (hx : LevelDGA.DGAIdealMember C seeds i x) :
    f i x = 0 := by
  induction hx with
  | ofSeed x hx => exact hseeds _ x hx
  | zero => exact crossMap_zero p f f_add
  | add a b _ _ iha ihb => rw [f_add, iha, ihb, add_zero]
  | neg a _ iha => rw [crossMap_neg p f f_add a, iha, neg_zero]
  | smul c a _ iha => rw [f_smul, iha, smul_zero]
  | mulLeft y x _ ih => rw [f_mul, ih, LevelDGA.mul_zero]
  | mulRight x y _ ih => rw [f_mul, ih, LevelDGA.zero_mul]
  | dMem x _ ih => rw [f_d, ih, LevelDGA.d_zero]

theorem crossLevel_kills_fromSeeds {n : ℕ}
    (C : LevelDGA p S (n + 1)) (D : LevelDGA p S n)
    (seeds : ∀ i, Submodule (TruncatedWittVector p (n + 1) S) (C.P i))
    (f : ∀ i, C.P i → D.P i)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    (f_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S) (a : C.P i),
      f i (c • a) = TruncatedWittVector.truncFrobenius n c • f i a)
    (f_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
      f (i + j) (C.mul y x) = D.mul (f j y) (f i x))
    (f_d : ∀ {i : ℕ} (x : C.P i), f (i + 1) (C.d x) = D.d (f i x))
    (hseeds : ∀ k (x : C.P k), x ∈ seeds k → f k x = 0)
    {i : ℕ} (x : C.P i)
    (hx : x ∈ (LevelDGA.HomogeneousDGAIdeal.fromSeeds C seeds).carrier i) :
    f i x = 0 :=
  crossLevel_kills_member p C D seeds f
    (fun a b => f_add a b) (fun c a => f_smul c a)
    (fun x y => f_mul x y) (fun x => f_d x) hseeds x hx

/-! The ideal-valued version used by restriction descent: the same generated
ideal induction works when seed images land in a target ideal rather than
being zero. -/
theorem crossLevel_DGAIdeal_descent {n : ℕ}
    {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (seeds : ∀ i, Submodule (TruncatedWittVector p (n + 1) S) (C.P i))
    (K : LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n) D)
    (f : ∀ i, C.P i → D.P i)
    (σ : TruncatedWittVector p (n + 1) S →
      TruncatedWittVector p n S)
    (f_add : ∀ {i : ℕ} (a b : C.P i), f i (a + b) = f i a + f i b)
    (f_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S) (a : C.P i),
      f i (c • a) = σ c • f i a)
    (f_mul : ∀ {i j : ℕ} (x : C.P i) (y : C.P j),
      f (i + j) (C.mul y x) = D.mul (f j y) (f i x))
    (f_d : ∀ {i : ℕ} (x : C.P i), f (i + 1) (C.d x) = D.d (f i x))
    (hseeds : ∀ k (x : C.P k), x ∈ seeds k → f k x ∈ K.carrier k)
    {i : ℕ} (x : C.P i)
    (hx : LevelDGA.DGAIdealMember C seeds i x) :
    f i x ∈ K.carrier i := by
  induction hx with
  | ofSeed _ hx => exact hseeds _ _ hx
  | @zero i =>
      have h0 : f i (0 : C.P i) = 0 :=
        crossMap_zero p f (fun a b => f_add a b)
      rw [h0]
      exact Submodule.zero_mem (K.carrier i)
  | @add i a b _ _ iha ihb =>
      have hadd : f i (a + b) = f i a + f i b := f_add a b
      rw [hadd]
      exact Submodule.add_mem _ iha ihb
  | @neg i a _ iha =>
      have hneg : f i (-a) = -(f i a) :=
        crossMap_neg p f (fun a b => f_add a b) a
      rw [hneg]
      exact Submodule.neg_mem _ iha
  | @smul i c a _ iha =>
      have hsmul : f i (c • a) =
          σ c • f i a := f_smul c a
      rw [hsmul]
      exact Submodule.smul_mem _ (σ c) iha
  | @mulLeft i j y x _ ih =>
      have hmul : f (i + j) (C.mul y x) =
          D.mul (f j y) (f i x) := f_mul x y
      rw [hmul]
      exact K.mul_left_mem (f i x) (f _ y) ih
  | @mulRight i j x y _ ih =>
      have hmul : f (i + j) (C.mul y x) =
          D.mul (f j y) (f i x) := f_mul x y
      rw [hmul]
      exact K.mul_right_mem (f i x) (f j y) ih
  | @dMem i x _ ih =>
      have hd : f (i + 1) (C.d x) = D.d (f i x) := f_d x
      rw [hd]
      exact K.d_mem (f i x) ih

end DRW
