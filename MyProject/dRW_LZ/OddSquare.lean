import MyProject.dRW_LZ.RawPDLevel
import MyProject.dRW_LZ.LevelQuotient

/-!
# Strict graded commutativity: odd elements square to zero

Signed graded commutativity gives only `2 · x² = 0` for `x` of odd degree.
Strict commutativity asks for `x² = 0`; the two differ only when `p = 2`.
This file proves strict commutativity for the raw PD de Rham level.  The
statement descends along surjective level maps, which gives it for every
level of the constructed tower (`relativeDRWLevel_odd_sq`).
-/

noncomputable section

universe v

namespace DRW

open exteriorPower

variable {p : ℕ} [Fact p.Prime]

/-- In a level with central scalars and signed graded commutativity in
degree `(i, i)`, `i` odd, the square map is additive and quadratic, so it
vanishes as soon as it vanishes on a spanning set. -/
theorem LevelDGA.mul_self_eq_zero_of_span {S : Type v} [CommRing S] {n : ℕ}
    (C : LevelDGA p S n) (hCent : C.HasCentralScalars) {i : ℕ} (hi : Odd i)
    (hcomm : ∀ x y : C.P i, C.mul x y =
      Eq.mp (congrArg C.P (Nat.add_comm i i)) (((-1 : ℤ) ^ (i * i)) • C.mul y x))
    (s : Set (C.P i))
    (hs : Submodule.span (TruncatedWittVector p n S) s = ⊤)
    (hgen : ∀ x ∈ s, C.mul x x = 0) (x : C.P i) :
    C.mul x x = 0 := by
  have hanti : ∀ a b : C.P i, C.mul a b + C.mul b a = 0 := by
    intro a b
    rw [hcomm a b, eq_mp_eq_cast, cast_eq, Odd.neg_one_pow (hi.mul hi), neg_one_zsmul,
      neg_add_cancel]
  have hx : x ∈ Submodule.span (TruncatedWittVector p n S) s := by
    rw [hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact hgen y hy
  | zero => exact LevelDGA.mul_zero_left p (C := C) i i 0
  | add a b _ _ ha hb =>
      rw [C.add_mul, C.mul_add, C.mul_add, ha, hb, zero_add, add_zero]
      exact hanti a b
  | smul c a _ ha =>
      rw [C.mul_smul_left, C.mul_smul_right hCent, ha, smul_zero, smul_zero]

/-- Strict commutativity descends along a degreewise surjective level map. -/
theorem LevelDGA.Hom.map_odd_sq_of_surjective {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : LevelDGA.Hom C D)
    (hsurj : ∀ k, Function.Surjective (f.toFun k))
    (hC : ∀ {i : ℕ}, Odd i → ∀ x : C.P i, C.mul x x = 0)
    {i : ℕ} (hi : Odd i) (y : D.P i) : D.mul y y = 0 := by
  obtain ⟨x, rfl⟩ := hsurj i y
  rw [← f.map_mul, hC hi x, LevelDGA.Hom.map_zero]

variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

set_option maxHeartbeats 1000000 in
/-- Strict graded commutativity of the raw PD de Rham level. -/
theorem rawPDLevel_odd_sq (n : ℕ) {i : ℕ} (hi : Odd i)
    (x : (rawPDLevel p hR hZ n).P i) :
    (rawPDLevel p hR hZ n).mul x x = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by obtain ⟨k, hk⟩ := hi; omega⟩
  refine LevelDGA.mul_self_eq_zero_of_span (rawPDLevel p hR hZ n)
    (fun ω a => rawPDLevel_central p hR hZ n ω a) hi
    (fun a b => rawPDLevel_graded_comm p hR hZ n a b)
    (Set.range fun g : Fin (q + 1) → TruncatedWittVector p n S =>
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1) fun k =>
        universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ) (g k) :
        PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ) (q + 1)))
    (span_pdOmega_exact_eq_top _ _ _ q) ?_ x
  rintro _ ⟨g, rfl⟩
  apply Subtype.ext
  change ((pdOmegaMul (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) _ _ :
        PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ) ((q + 1) + (q + 1))) :
      ExteriorAlgebra (TruncatedWittVector p n S)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ))) = 0
  rw [pdOmegaMul_coe]
  dsimp only
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro hinj
  have h := hinj (a₁ := Fin.castAdd (q + 1) 0) (a₂ := Fin.natAdd (q + 1) 0)
    (by rw [Fin.append_left, Fin.append_right])
  exact absurd (congrArg Fin.val h) (by simp)

end DRW
