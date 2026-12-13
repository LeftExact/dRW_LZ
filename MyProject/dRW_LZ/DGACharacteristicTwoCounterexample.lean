import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic

/-!
# A characteristic-two test for the DGA/alternation gap

This small model isolates a logical issue in the target-category audit.  It is
a graded differential algebra over `𝔽₂` satisfying signed graded
commutativity and the Leibniz rule, with a square-zero differential, but the
differential of the degree-zero generator has nonzero square.  It is not an
F–V-pro-complex; in particular it does not settle whether the full tower
axioms force the generator-image relation needed by Theorem 5.6.
-/

namespace DRW.DGACharacteristicTwoCounterexample

noncomputable section

abbrev K := ZMod 2
abbrev P (_i : ℕ) := Polynomial K

def mul {i j : ℕ} (x : P i) (y : P j) : P (i + j) := x * y

def d {i : ℕ} (x : P i) : P (i + 1) := Polynomial.derivative x

theorem derivative_derivative_eq_zero (f : Polynomial K) :
    Polynomial.derivative (Polynomial.derivative f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.derivative_add, hf, hg]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.derivative_monomial_succ]
      cases n with
      | zero => simp
      | succ n =>
       rw [Polynomial.derivative_monomial_succ]
       have he : Even ((n + 2) * (n + 1)) := by
         simpa [Nat.mul_comm] using Nat.even_mul_succ_self (n + 1)
       have hc : (((n + 1) * (n + 2) : ℕ) : K) = 0 :=
         ZMod.natCast_eq_zero_iff_even.mpr (by simpa [Nat.mul_comm] using he)
       simp only [Nat.cast_mul] at hc
       simp only [Nat.cast_succ] at hc
       have hc' : ((n : K) + 1) * ((n : K) + 2) = 0 := by
         convert hc using 1 <;> ring
       have hcoef : a * ((n : K) + 2) * ((n : K) + 1) = 0 := by
         calc
           a * ((n : K) + 2) * ((n : K) + 1) =
               a * (((n : K) + 1) * ((n : K) + 2)) := by ring
           _ = a * 0 := by rw [hc']
           _ = 0 := mul_zero _
       have hcoefTarget :
           a * (((n + 1 : ℕ) : K) + 1) * (((n : ℕ) : K) + 1) = 0 := by
         convert hcoef using 1 <;> simp only [Nat.cast_succ] <;> ring
       simpa using congrArg (Polynomial.monomial n) hcoefTarget

theorem d_squared_zero {i : ℕ} (x : P i) : d (d x) = 0 :=
  derivative_derivative_eq_zero x

theorem graded_sign_commutativity {i j : ℕ} (x : P i) (y : P j) :
    mul x y = ((-1 : K) ^ (i * j)) • mul y x := by
  have hneg : (-1 : K) = 1 := by decide
  simp [mul, hneg, one_smul, mul_comm]

theorem graded_leibniz {i j : ℕ} (x : P i) (y : P j) :
    d (mul x y) = mul (d x) y + ((-1 : K) ^ i) • mul x (d y) := by
  have hneg : (-1 : K) = 1 := by decide
  change Polynomial.derivative (x * y) =
    Polynomial.derivative x * y + ((-1 : K) ^ i) • (x * Polynomial.derivative y)
  rw [Polynomial.derivative_mul]
  simp [hneg, one_smul]

theorem differential_generator : d (Polynomial.X : P 0) = (1 : P 1) := by
  simp [d]

theorem differential_generator_square_ne_zero :
    mul (i := 1) (j := 1) (d (i := 0) (Polynomial.X : P 0))
      (d (i := 0) (Polynomial.X : P 0)) ≠ (0 : P 2) := by
  rw [differential_generator]
  simp [mul]

end

end DRW.DGACharacteristicTwoCounterexample
