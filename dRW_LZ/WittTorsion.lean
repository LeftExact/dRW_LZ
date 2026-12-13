import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.WittPolynomial

/-!
# p-torsion-freeness of Witt vectors (infrastructure for Section 4)

The additivity of the Frobenius map `Fν` (Proposition 4.11 of the notes)
rests on the key Witt-ring identity (4.4), whose proof requires cancelling
a factor of `p`.  This file supplies the necessary torsion-freeness
infrastructure in the form of the ghost-polynomial formula for
`ghostComponent` and the statement that multiplication by `p` is injective
on `𝕎 R` whenever it is injective on `R` (Proposition 3.7(vii) of the
notes: "each `Wₙ(R)` is ℤ-torsion-free, hence so is the limit").

## Main declarations

* `DRW.WittTorsion.ghostComponent_eq_sum` — the `n`-th ghost component is
  the ghost-polynomial evaluation
  `ghostComponent n x = Σ_{i ≤ n} p^i · (x.coeff i) ^ p^(n-i)`;
* `DRW.WittTorsion.eq_zero_of_p_nsmul_eq_zero` — if multiplication by `p`
  is injective on `R`, then it is injective on `𝕎 R`;
* `DRW.WittTorsion.eq_zero_of_p_mul_eq_zero` — the same in the
  `x * (p : 𝕎 R) = 0` formulation.
-/

noncomputable section

namespace DRW

namespace WittTorsion

open WittVector MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `n`-th ghost component is the ghost-polynomial evaluation:
`ghostComponent n x = Σ_{i ≤ n} p^i · (x.coeff i) ^ p^(n-i)` (in `R`). -/
lemma ghostComponent_eq_sum {R : Type*} [CommRing R] (n : ℕ) (x : WittVector p R) :
    ghostComponent n x =
      ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * (x.coeff i) ^ p ^ (n - i) := by
  rw [ghostComponent_apply]
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  -- the constant `(p : ℤ)^i` evaluates to `(p : R)^i`
  norm_cast

/-- The `0`-th ghost component is the constant coefficient. -/
lemma ghostComponent_zero {R : Type*} [CommRing R] (x : WittVector p R) :
    ghostComponent 0 x = x.coeff 0 := by
  rw [ghostComponent_apply, wittPolynomial_zero]
  simp

/-- If multiplication by `p` is injective on `R`, then it is injective on
the Witt vectors `𝕎 R` (coefficient induction via the ghost components). -/
theorem eq_zero_of_p_nsmul_eq_zero {R : Type*} [CommRing R]
    (hR : ∀ x : R, p • x = 0 → x = 0) :
    ∀ x : WittVector p R, p • x = 0 → x = 0 := by
  intro x hx
  have hRpow : ∀ (k : ℕ) (y : R), p ^ k • y = 0 → y = 0 := by
    intro k
    induction k with
    | zero =>
        intro y hy
        simpa using hy
    | succ k ih =>
        intro y hy
        apply ih
        apply hR
        simpa [← mul_nsmul', pow_succ', mul_assoc, mul_left_comm] using hy
  have hcoeff : ∀ m : ℕ, x.coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        -- ghost components of `p • x` vanish
        have hg : p • ghostComponent m x = 0 := by
          have hg' : ghostComponent m (p • x) = 0 := by
            simpa using congrArg (fun y : WittVector p R => ghostComponent m y) hx
          simpa [map_nsmul] using hg'
        -- the lower coefficients vanish by the induction hypothesis, so
        -- `ghostComponent m x = (p : R)^m · x.coeff m`
        have hsum : (∑ i ∈ Finset.range (m + 1), (p : R) ^ i * (x.coeff i) ^ p ^ (m - i)) =
            (p : R) ^ m * x.coeff m := by
          rw [Finset.sum_range_succ]
          have htail : (∑ i ∈ Finset.range m, (p : R) ^ i * (x.coeff i) ^ p ^ (m - i)) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            have hxi : x.coeff i = 0 := ih i (Finset.mem_range.mp hi)
            have hpow : p ^ (m - i) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
            rw [hxi, zero_pow hpow, mul_zero]
          rw [htail, zero_add]
          simp [tsub_self]
        rw [ghostComponent_eq_sum m x] at hg
        rw [hsum] at hg
        have hpz : p ^ (m + 1) • x.coeff m = 0 := by
          simpa [nsmul_eq_mul, pow_succ', mul_assoc, Nat.cast_pow] using hg
        exact hRpow (m + 1) (x.coeff m) hpz
  ext n
  simpa using hcoeff n

/-- If multiplication by `p` is injective on `R`, then multiplication by
the constant `(p : 𝕎 R)` is injective on `𝕎 R`. -/
theorem eq_zero_of_p_mul_eq_zero {R : Type*} [CommRing R]
    (hR : ∀ x : R, p • x = 0 → x = 0) (x : WittVector p R) :
    x * (p : WittVector p R) = 0 → x = 0 := by
  intro h
  apply eq_zero_of_p_nsmul_eq_zero hR x
  simpa [nsmul_eq_mul, mul_comm] using h

end WittTorsion

end DRW
