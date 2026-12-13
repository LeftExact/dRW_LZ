import MyProject.dRW_LZ.PDOmegaLevelLift

/-!
# Exterior lifts with alternation required only on the image

The quotient-based universal arrow does not need every target one-form to
square to zero.  It only needs the ordered products of images of the chosen
linear map to vanish on repeated inputs.  This module isolates that exact
interface while preserving the older global-alternation API.
-/

noncomputable section

universe u v w

namespace DRW

variable {p : ℕ} [Fact p.Prime]
variable {S : Type v} [CommRing S]
variable {n : ℕ}

local notation "W" => TruncatedWittVector p n S

/-- Signed interchange for target one-forms. -/
class HasSkewMulDegreeOne (C : LevelDGA p S n) : Prop where
  mul_swap : ∀ x y : C.P 1, C.mul x y = -C.mul y x

theorem LevelDGA.mulOrdered_swap01_of_skew (C : LevelDGA p S n)
    [HasSkewMulDegreeOne C] (m : ℕ) (v : Fin (m + 2) → C.P 1) :
    C.mulOrdered (m + 2) (swap01 v) = -C.mulOrdered (m + 2) v := by
  rw [mulOrdered_factor2 C m (swap01 v), mulOrdered_factor2 C m v]
  have htail :
      (fun i : Fin m => swap01 v i.succ.succ) = fun i : Fin m => v i.succ.succ := by
    funext i
    exact swap01_succ_succ v i
  rw [swap01_zero, swap01_one, htail]
  rw [HasSkewMulDegreeOne.mul_swap (C := C) (v ⟨1, by omega⟩) (v ⟨0, by omega⟩)]
  rw [mul_neg_left]
  exact LevelDGA.eqmp_neg (by omega) _

theorem LevelDGA.mulOrdered_swapAdjacent_of_skew (C : LevelDGA p S n)
    [HasSkewMulDegreeOne C] (m : ℕ) (v : Fin (m + 2) → C.P 1)
    (i : Fin (m + 1)) :
    C.mulOrdered (m + 2) (swapAdjacent v i) = -C.mulOrdered (m + 2) v := by
  induction m with
  | zero =>
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      subst hi
      simpa [swap01] using C.mulOrdered_swap01_of_skew 0 v
  | succ m ih =>
      cases i using Fin.cases with
      | zero =>
          simpa [swap01] using C.mulOrdered_swap01_of_skew (m + 1) v
      | succ i =>
          let tail : Fin (m + 2) → C.P 1 := fun j => v j.succ
          have htail := ih tail i
          have hfun : swapAdjacent v i.succ =
              Fin.cons (v ⟨0, by omega⟩) (swapAdjacent tail i) := by
            funext j
            cases j using Fin.cases with
            | zero => rfl
            | succ j => simp [tail, swapAdjacent]
          have hvc : v = Fin.cons (v ⟨0, by omega⟩) tail := by
            funext j
            cases j using Fin.cases with
            | zero => rfl
            | succ j => rfl
          rw [hfun, hvc, C.mulOrdered_cons, C.mulOrdered_cons, htail,
            C.mul_neg_right]
          rfl

/-- Repeated adjacent one-form factors force the ordered product to vanish
when their individual squares vanish. -/
theorem LevelDGA.mulOrdered_eq_zero_of_head_eq_of_sq_skew
    (C : LevelDGA p S n) [HasSkewMulDegreeOne C] (m : ℕ)
    (v : Fin (m + 2) → C.P 1)
    (hsq : ∀ i, C.mul (v i) (v i) = 0)
    (h : v ⟨0, by omega⟩ = v ⟨1, by omega⟩) :
    C.mulOrdered (m + 2) v = 0 := by
  induction m with
  | zero =>
      dsimp only [mulOrdered]
      have hs : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = (⟨1, by omega⟩ : Fin 2) := rfl
      rw [hs, ← h, hsq ⟨0, by omega⟩]
      exact LevelDGA.eqmp_zero (by omega)
  | succ m ih =>
      dsimp only [mulOrdered]
      have hs : (⟨0, by omega⟩ : Fin (m + 2)).succ = (⟨1, by omega⟩ : Fin (m + 3)) := rfl
      rw [hs]
      rw [LevelDGA.mul_eqmp_right (by omega : (m + 1) + 1 = m + 2)]
      rw [LevelDGA.eqmp_comp (by omega) (by omega)]
      have hassoc :=
        (C.mul_assoc (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
          (C.mulOrdered (m + 1) (fun i : Fin (m + 1) => v i.succ.succ))).symm
      rw [hassoc]
      rw [LevelDGA.eqmp_comp (by omega) (by omega)]
      have hsq0 : C.mul (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) = 0 := by
        rw [← h]
        exact hsq ⟨0, by omega⟩
      rw [hsq0, C.zero_mul]
      exact LevelDGA.eqmp_zero (by omega)

theorem LevelDGA.mulOrdered_eq_zero_of_head_eq_at_of_sq_skew
    (C : LevelDGA p S n) [HasSkewMulDegreeOne C] (m : ℕ) (j : Fin (m + 2))
    (v : Fin (m + 2) → C.P 1)
    (hsq : ∀ i, C.mul (v i) (v i) = 0)
    (h : v ⟨0, by omega⟩ = v j)
    (hne : (⟨0, by omega⟩ : Fin (m + 2)) ≠ j) :
    C.mulOrdered (m + 2) v = 0 := by
  revert v hsq h
  induction j using Fin.induction with
  | zero => exact fun _ _ _ => (hne rfl).elim
  | succ j ih =>
      intro v hsq h
      by_cases hj : j = 0
      · subst j
        exact C.mulOrdered_eq_zero_of_head_eq_of_sq_skew m v hsq h
      · let w := swapAdjacent v j
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun hz => hj (Fin.ext hz))
        have hfirst : w ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
          apply LevelDGA.swapAdjacent_of_ne v j
          · exact (Nat.ne_of_gt hjpos).symm
          · exact Nat.zero_ne_add_one _
        have hw : w ⟨0, by omega⟩ = w j.castSucc := by
          rw [hfirst]
          simp [w, swapAdjacent]
          exact h
        have hne' : (⟨0, by omega⟩ : Fin (m + 2)) ≠ j.castSucc := by
          intro heq
          apply hj
          apply Fin.ext
          simpa using (congrArg Fin.val heq).symm
        have hsqw : ∀ i, C.mul (w i) (w i) = 0 := by
          intro i
          simp only [w, swapAdjacent]
          split_ifs <;> exact hsq _
        have hz := ih hne' w hsqw hw
        have hs := C.mulOrdered_swapAdjacent_of_skew m v j
        rw [hs] at hz
        exact neg_eq_zero.mp hz

theorem LevelDGA.mulOrdered_eq_zero_of_adjacent_eq_of_sq_skew
    (C : LevelDGA p S n) [HasSkewMulDegreeOne C] :
    ∀ (m : ℕ) (v : Fin (m + 2) → C.P 1),
      (∀ i, C.mul (v i) (v i) = 0) →
      ∀ i : Fin (m + 1), v ⟨i.1, by omega⟩ = v ⟨i.1 + 1, by omega⟩ →
        C.mulOrdered (m + 2) v = 0 := by
  intro m
  induction m with
  | zero =>
      intro v hsq i hv
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      subst hi
      exact C.mulOrdered_eq_zero_of_head_eq_of_sq_skew 0 v hsq hv
  | succ m ih =>
      intro v hsq i hv
      cases i using Fin.cases with
      | zero => exact C.mulOrdered_eq_zero_of_head_eq_of_sq_skew (m + 1) v hsq hv
      | succ i' =>
          have hrest :
              (fun j : Fin (m + 2) => v j.succ) ⟨i'.1, by omega⟩ =
                (fun j : Fin (m + 2) => v j.succ) ⟨i'.1 + 1, by omega⟩ := by
            simpa [Fin.val_succ] using hv
          have hsqrest : ∀ j : Fin (m + 2), C.mul (v j.succ) (v j.succ) = 0 :=
            fun j => hsq j.succ
          have hz := ih (fun j : Fin (m + 2) => v j.succ) hsqrest i' hrest
          have e : (m + 2) + 1 = m + 3 := by omega
          have hunfold : C.mulOrdered (m + 3) v =
              Eq.mp (congrArg C.P e)
                (C.mul (v ⟨0, by omega⟩)
                  (C.mulOrdered (m + 2) (fun j : Fin (m + 2) => v j.succ))) := by rfl
          rw [hunfold, hz, C.mul_zero]
          exact LevelDGA.eqmp_zero e

theorem LevelDGA.mulOrdered_eq_zero_of_eq_of_sq_skew
    (C : LevelDGA p S n) [HasSkewMulDegreeOne C] (k : ℕ)
    (v : Fin k → C.P 1) (hsq : ∀ i, C.mul (v i) (v i) = 0)
    (i j : Fin k) (h : v i = v j) (hne : i ≠ j) :
    C.mulOrdered k v = 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      cases k with
      | zero =>
          have hi : i = (0 : Fin 1) := Fin.ext (by omega)
          have hj : j = (0 : Fin 1) := Fin.ext (by omega)
          exact (hne (hi.trans hj.symm)).elim
      | succ m =>
          cases i using Fin.cases with
          | zero =>
              exact C.mulOrdered_eq_zero_of_head_eq_at_of_sq_skew m j v hsq h hne
          | succ i =>
              cases j using Fin.cases with
              | zero =>
                  exact C.mulOrdered_eq_zero_of_head_eq_at_of_sq_skew m i.succ v hsq h.symm hne.symm
              | succ j =>
                  let tail : Fin (m + 1) → C.P 1 := fun r => v r.succ
                  have htail : tail i = tail j := h
                  have hne' : i ≠ j := by
                    intro hij
                    apply hne
                    simpa using congrArg Fin.succ hij
                  have hsq' : ∀ r, C.mul (tail r) (tail r) = 0 := fun r => hsq r.succ
                  have hz := ih tail hsq' i j htail hne'
                  have hvc : v = Fin.cons (v ⟨0, by omega⟩) tail := by
                    funext r
                    cases r using Fin.cases with
                    | zero => rfl
                    | succ r => rfl
                  rw [show C.mulOrdered (m + 2) v =
                      C.mul (v ⟨0, by omega⟩) (C.mulOrdered (m + 1) tail) by
                        rw [hvc]
                        exact C.mulOrdered_cons (m + 1) (v ⟨0, by omega⟩) tail]
                  rw [hz, C.mul_zero]

/-- Ordered products of images of `f` vanish whenever two source arguments
agree.  This is the precise exterior-power descent condition; it is weaker
than alternation of all degree-one elements of the target. -/
class HasAlternatingMulOrderedUnder (C : LevelDGA p S n)
    {M : Type*} [AddCommGroup M] [Module W M] (f : M →ₗ[W] C.P 1) : Prop where
  map_eq_zero_of_eq : ∀ (k : ℕ) (v : Fin k → M) (i j : Fin k),
    v i = v j → i ≠ j → C.mulOrdered k (fun r => f (v r)) = 0

theorem LevelDGA.hasAlternatingMulOrderedUnder_of_sq
    (C : LevelDGA p S n) [HasSkewMulDegreeOne C]
    {M : Type*} [AddCommGroup M] [Module W M] (f : M →ₗ[W] C.P 1)
    (hsq : ∀ x, C.mul (f x) (f x) = 0) : HasAlternatingMulOrderedUnder C f where
  map_eq_zero_of_eq := by
    intro k v i j h hne
    exact C.mulOrdered_eq_zero_of_eq_of_sq_skew k (fun r => f (v r))
      (fun r => hsq (v r)) i j (congrArg f h) hne

/-- The alternating map induced by the ordered product after applying `f`. -/
noncomputable def LevelDGA.mulOrderedAlternatingUnder
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    {M : Type*} [AddCommGroup M] [Module W M] (f : M →ₗ[W] C.P 1)
    [HasAlternatingMulOrderedUnder C f] (k : ℕ) :
    AlternatingMap W M (C.P k) (Fin k) where
  toMultilinearMap := (C.mulOrderedML hCent k).compLinearMap (fun _ => f)
  map_eq_zero_of_eq' := fun v i j hij hne =>
    HasAlternatingMulOrderedUnder.map_eq_zero_of_eq (C := C) k v i j hij hne

/-- Genuine exterior-power lift using alternation on the image of `f`. -/
noncomputable def LevelDGA.liftExteriorUnder
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    {M : Type*} [AddCommGroup M] [Module W M] (f : M →ₗ[W] C.P 1)
    [HasAlternatingMulOrderedUnder C f] (k : ℕ) :
    (⋀[W]^k M) →ₗ[W] C.P k :=
  exteriorPower.alternatingMapLinearEquiv (C.mulOrderedAlternatingUnder hCent f k)

theorem LevelDGA.liftExteriorUnder_comp_ιMulti
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars)
    {M : Type*} [AddCommGroup M] [Module W M] (f : M →ₗ[W] C.P 1)
    [HasAlternatingMulOrderedUnder C f] (k : ℕ) (v : Fin k → M) :
    C.liftExteriorUnder hCent f k (exteriorPower.ιMulti W k v) =
      C.mulOrdered k (fun i => f (v i)) := by
  change exteriorPower.alternatingMapLinearEquiv
      (C.mulOrderedAlternatingUnder hCent f k) (exteriorPower.ιMulti W k v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change ((C.mulOrderedML hCent k).compLinearMap (fun _ => f)) v = _
  simp [LevelDGA.mulOrderedML, MultilinearMap.compLinearMap_apply]

end DRW

end
