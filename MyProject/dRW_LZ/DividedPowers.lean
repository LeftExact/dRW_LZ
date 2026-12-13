import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.MulCoeff
import Mathlib.RingTheory.WittVector.WittPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import MyProject.Witt_n.TruncatedFV

/-!
# Divided powers (Section 3 of `Short.tex`)
-/

noncomputable section

open scoped BigOperators

namespace DRW

namespace LocalIdentities
variable {p : ℕ} [Fact p.Prime]
private theorem nsmul_right_comm' {R : Type*} [CommRing R] (k : ℕ) (a _b : R) :
    k • a * _b = k • (a * _b) := by simp only [nsmul_eq_mul]; ring_nf
private theorem nsmul_mul_nsmul' {R : Type*} [CommRing R] (k l : ℕ) (a _b : R) :
    k • (l • a) = (k * l) • a := by simp only [nsmul_eq_mul]; ring_nf; simp [mul_comm]
theorem verschiebung_mul_verschiebung {R : Type*} [CommRing R]
    (x y : WittVector p R) :
    WittVector.verschiebung x * WittVector.verschiebung y =
      p • WittVector.verschiebung (x * y) := by
  rw [← WittVector.verschiebung_mul_frobenius x (WittVector.verschiebung y)]
  rw [WittVector.frobenius_verschiebung]
  rw [show x * (y * ↑p) = p • (x * y) from by ring]
  rw [map_nsmul WittVector.verschiebung p (x * y)]
end LocalIdentities

open LocalIdentities

lemma nsmul_mul_eq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (k • a) * b = k • (a * b) := by simp only [nsmul_eq_mul]; ring
lemma mul_nsmul_eq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    a * (k • b) = k • (a * b) := by simp only [nsmul_eq_mul]; ring
lemma nsmul_mul_nsmul_eq {R : Type*} [CommRing R] (k l : ℕ) (a b : R) :
    (k • a) * (l • b) = (k * l : ℕ) • (a * b) := by
  simp only [nsmul_eq_mul]
  rw [Nat.cast_mul]
  ring
lemma nsmul_pow_eq {R : Type*} [CommRing R] (k : ℕ) (a : R) (r : ℕ) :
    (k • a) ^ r = (k ^ r : ℕ) • a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, ih]
      rw [nsmul_mul_nsmul_eq]
      rw [← pow_succ, ← pow_succ]

/-- A divided power (PD) structure on an ideal `I` of a commutative ring `A`.
We package `γₙ : I → A` for all `n ≥ 0` with `γ₀(x) = 1`, `γ₁(x) = x`,
`γₙ(x) ∈ I` for `n ≥ 1`, and the standard PD axioms. -/
structure PDStructure {A : Type*} [CommRing A] (I : Ideal A) where
  gamma : ℕ → I → A
  gamma_one (x : I) : gamma 1 x = ↑x
  gamma_zero (x : I) : gamma 0 x = 1
  gamma_mem {n : ℕ} (hn : 0 < n) (x : I) : gamma n x ∈ I
  homog (n : ℕ) (a : A) (x : I) :
    gamma (n + 1) (a • x) = a ^ (n + 1) * gamma (n + 1) x
  add (n : ℕ) (x y : I) :
    gamma (n + 1) (x + y) =
      ∑ i ∈ Finset.range (n + 2), gamma i x * gamma (n + 1 - i) y
  mul (m n : ℕ) (x : I) :
    gamma (m + 1) x * gamma (n + 1) x =
      Nat.choose (m + n + 2) (m + 1) * gamma (m + n + 2) x
  comp (m n : ℕ) (hm : 0 < m + 1) (x : I) :
    gamma (n + 1) ⟨gamma (m + 1) x, gamma_mem hm x⟩ =
      ((Nat.factorial ((m + 1) * (n + 1)) /
        (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) : ℕ) : A) *
        gamma ((m + 1) * (n + 1)) x

namespace PDStructure

variable {A : Type*} [CommRing A] {I : Ideal A} (γ : PDStructure I)

theorem factorial_mul_gamma (n : ℕ) (a : I) :
    (Nat.factorial (n + 1) : A) * γ.gamma (n + 1) a = (a : A) ^ (n + 1) := by
  induction n with
  | zero => simp [γ.gamma_one]
  | succ n ih =>
    have hmul := γ.mul n 0 a
    have hchoose : (Nat.choose (n + 2) (n + 1) : A) = ((n + 2 : ℕ) : A) := by
      rw [show Nat.choose (n + 2) (n + 1) = n + 2 from by simp]
    have hγ : γ.gamma (n + 1) a * (a : A) =
        ((n + 2 : ℕ) : A) * γ.gamma (n + 2) a := by
      rw [hchoose] at hmul; simpa [γ.gamma_one] using hmul
    calc
      (Nat.factorial (n + 2) : A) * γ.gamma (n + 2) a
          = (Nat.factorial (n + 1) : A) *
              (((n + 2 : ℕ) : A) * γ.gamma (n + 2) a) := by
              rw [show Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) from
                Nat.factorial_succ (n + 1) ▸ rfl]; push_cast; ring
      _ = (Nat.factorial (n + 1) : A) * (γ.gamma (n + 1) a * (a : A)) := by rw [hγ]
      _ = ((Nat.factorial (n + 1) : A) * γ.gamma (n + 1) a) * (a : A) := by ring
      _ = (a : A) ^ (n + 1) * (a : A) := by rw [ih]
      _ = (a : A) ^ (n + 2) := by rw [← pow_succ]

theorem gamma_zero_of_pos (n : ℕ) (hn : 1 ≤ n) : γ.gamma n (0 : I) = 0 := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have h := γ.homog (n - 1) (0 : A) (0 : I)
  rw [hn', zero_smul, zero_pow (by omega : n ≠ 0), zero_mul] at h; exact h

end PDStructure

section Verschiebung

variable (p : ℕ) [hp : Fact p.Prime]

def verschiebungIdeal (A : Type*) [CommRing A] : Ideal (WittVector p A) :=
  { carrier := Set.range (WittVector.verschiebung (p := p) (R := A))
    zero_mem' := by exact ⟨0, by simp⟩
    add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp [map_add]⟩
    smul_mem' := by
      rintro c _ ⟨a, rfl⟩
      refine ⟨a * WittVector.frobenius c, ?_⟩
      rw [WittVector.verschiebung_mul_frobenius]; simp [smul_eq_mul, mul_comm] }

/-- `verschiebung` is injective, since it only shifts coefficients up. -/
theorem verschiebung_injective {A : Type*} [CommRing A] :
    Function.Injective (WittVector.verschiebung (p := p) (R := A)) := by
  intro x y h
  apply WittVector.ext
  intro n
  have hc := congrArg (fun z : WittVector p A => z.coeff (n + 1)) h
  simpa [WittVector.verschiebung, WittVector.verschiebungFun_coeff_succ] using hc

/-- Any element of the verschiebung ideal is `V a` for some Witt vector `a`. -/
theorem rep_spec {A : Type*} [CommRing A] (x : verschiebungIdeal p A) :
    x.val ∈ Set.range (WittVector.verschiebung (p := p) (R := A)) :=
  Set.mem_range.mp x.property

/-- The representative of an element of the verschiebung ideal: since `V` is injective,
`x = V a` for a unique `a`. -/
noncomputable def rep {A : Type*} [CommRing A] (x : verschiebungIdeal p A) : WittVector p A :=
  Classical.choose (Set.mem_range.mp (rep_spec p x))

theorem verschiebung_rep {A : Type*} [CommRing A] (x : verschiebungIdeal p A) :
    WittVector.verschiebung (rep p x) = x.val :=
  Classical.choose_spec (Set.mem_range.mp (rep_spec p x))

theorem rep_verschiebung {A : Type*} [CommRing A] (a : WittVector p A) :
    rep p (⟨WittVector.verschiebung a, ⟨a, rfl⟩⟩ : verschiebungIdeal p A) = a := by
  apply verschiebung_injective p
  rw [verschiebung_rep]

theorem rep_add {A : Type*} [CommRing A] (x y : verschiebungIdeal p A) :
    rep p (x + y) = rep p x + rep p y := by
  apply verschiebung_injective p
  rw [verschiebung_rep, map_add, verschiebung_rep, verschiebung_rep]
  rfl

theorem rep_smul {A : Type*} [CommRing A] (c : WittVector p A) (x : verschiebungIdeal p A) :
    rep p (c • x) = rep p x * WittVector.frobenius c := by
  apply verschiebung_injective p
  rw [verschiebung_rep]
  change c * x.val = WittVector.verschiebung (rep p x * WittVector.frobenius c)
  rw [WittVector.verschiebung_mul_frobenius (rep p x) c]
  rw [verschiebung_rep]
  rw [mul_comm]

-- Unit criterion for Witt vectors: if `(m : R)` is a unit, then `(m : 𝕎 R)` is a unit.
-- This is the key ingredient for the PD-structure on the verschiebung ideal, since the
-- coefficient `p^(r-1)/r!` requires inverting the `p`-free part of `r!` in `𝕎 A`.
section UnitCriterion

variable {A : Type*} [CommRing A]

open scoped Matrix
open MvPolynomial

-- evaluation congruence: `peval φ` only depends on the first `m` coefficients
lemma peval_congr {k m : ℕ} (φ : MvPolynomial (Fin k × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range m)
    {a b : Fin k → ℕ → A} (hab : ∀ (i : Fin k) (n : ℕ), n < m → a i n = b i n) :
    WittVector.peval φ a = WittVector.peval φ b := by
  rw [WittVector.peval, WittVector.peval]
  apply eval₂Hom_congr' rfl _ rfl
  intro i hi _
  rcases i with ⟨i, n⟩
  have hn : n < m := by
    exact Finset.mem_range.mp ((Finset.mem_product.mp (hφ hi)).2)
  exact hab i n hn

/-- The inverse of `(m : 𝕎 R)`, given `m⁻¹ = u`, defined coefficient-by-coefficient. -/
noncomputable def invFull (m : ℕ) (u : A) : ℕ → A
  | 0 => u
  | n + 1 =>
    (-u) * (WittVector.peval (WittVector.polyOfInterest p n)
        ![((m : WittVector p A) : WittVector p A).coeff, fun k => if hk : k < n + 1 then invFull m u k else 0] +
      ((m : WittVector p A) : WittVector p A).coeff (n + 1) *
        ∑ j ∈ Finset.range (n + 1), (p : A) ^ j *
          (if hj : j < n + 1 then invFull m u j else 0) ^ p ^ (n + 1 - j))
  termination_by n => n
  decreasing_by all_goals omega

lemma invFull_zero (m : ℕ) (u : A) : invFull (p := p) m u 0 = u := by
  exact invFull.eq_1 (p := p) (A := A) (m := m) (u := u)

lemma ghostComponent_natCast (m k : ℕ) :
    WittVector.ghostComponent k (m : WittVector p A) = (m : A) := by
  exact map_natCast (WittVector.ghostComponent (p := p) (R := A) k) m

-- main formula: (x·y).coeff (n+1) = 0 for x = (m : 𝕎 R), y = mk p (invFull m u)
lemma natCast_mul_coeff_succ (m : ℕ) (u : A) (hu : (m : A) * u = 1) (n : ℕ) :
    ((m : WittVector p A) * WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) = 0 := by
  have hSx : ∑ i ∈ Finset.range (n + 2), (p : A) ^ i * ((m : WittVector p A) : WittVector p A).coeff i ^
        p ^ (n + 1 - i) = (m : A) := by
    rw [← ghostComponent_natCast (p := p) (A := A) m (n + 1)]
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow (p := p) (R := ℤ) (n := n + 1)]
    simp [MvPolynomial.aeval_sum, MvPolynomial.aeval_monomial]
  have hpe := WittVector.peval_polyOfInterest (p := p) n ((m : WittVector p A) : WittVector p A)
    (WittVector.mk p (invFull (p := p) m u))
  have hSy : ∑ i ∈ Finset.range (n + 2),
        (p : A) ^ i * (WittVector.mk p (invFull (p := p) m u)).coeff i ^ p ^ (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1),
          (p : A) ^ i * (WittVector.mk p (invFull (p := p) m u)).coeff i ^ p ^ (n + 1 - i) +
        (p : A) ^ (n + 1) * (WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    simp
  have hpe' : (((m : WittVector p A)) * WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) =
      WittVector.peval (WittVector.polyOfInterest p n)
        ![((m : WittVector p A) : WittVector p A).coeff,
          (WittVector.mk p (invFull (p := p) m u)).coeff] +
        (WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) * (m : A) +
        ((m : WittVector p A) : WittVector p A).coeff (n + 1) * ∑ i ∈ Finset.range (n + 1),
          (p : A) ^ i * (WittVector.mk p (invFull (p := p) m u)).coeff i ^ p ^ (n + 1 - i) := by
    rw [hSx, hSy] at hpe
    rw [hpe]
    ring
  rw [hpe']
  have hy : (WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) =
      (-u) * (WittVector.peval (WittVector.polyOfInterest p n)
              ![((m : WittVector p A) : WittVector p A).coeff,
                fun k : ℕ => if hk : k < n + 1 then invFull (p := p) m u k else 0] +
            ((m : WittVector p A) : WittVector p A).coeff (n + 1) * ∑ j ∈ Finset.range (n + 1),
              (p : A) ^ j *
                (if hj : j < n + 1 then invFull (p := p) m u j else 0) ^ p ^ (n + 1 - j)) := by
    rw [show (WittVector.mk p (invFull (p := p) m u)).coeff (n + 1) =
        invFull (p := p) m u (n + 1) from rfl]
    exact invFull.eq_2 (p := p) (A := A) (m := m) (u := u) n
  have hsum : ∑ i ∈ Finset.range (n + 1),
        (p : A) ^ i * (WittVector.mk p (invFull (p := p) m u)).coeff i ^ p ^ (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1),
        (p : A) ^ i * (if hi : i < n + 1 then invFull (p := p) m u i else 0) ^ p ^ (n + 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    have hlt : i < n + 1 := Finset.mem_range.mp hi
    simp [hlt]
  have hpeq : WittVector.peval (WittVector.polyOfInterest p n)
        ![((m : WittVector p A) : WittVector p A).coeff, (WittVector.mk p (invFull (p := p) m u)).coeff] =
      WittVector.peval (WittVector.polyOfInterest p n)
        ![((m : WittVector p A) : WittVector p A).coeff,
          fun k : ℕ => if hk : k < n + 1 then invFull (p := p) m u k else 0] := by
    apply peval_congr
    · exact WittVector.polyOfInterest_vars p n
    · intro i k hk
      fin_cases i
      · rfl
      · simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
        dsimp
        rw [if_pos hk]
  rw [hy, hpeq, hsum]
  have hu' : u * (m : A) = 1 := by rw [mul_comm]; exact hu
  let P : A := WittVector.peval (WittVector.polyOfInterest p n)
    ![((m : WittVector p A) : WittVector p A).coeff,
      fun k : ℕ => if hk : k < n + 1 then invFull (p := p) m u k else 0]
  let S : A := ∑ j ∈ Finset.range (n + 1),
    (p : A) ^ j * (if hj : j < n + 1 then invFull (p := p) m u j else 0) ^ p ^ (n + 1 - j)
  let xc : A := ((m : WittVector p A) : WittVector p A).coeff (n + 1)
  change P + ((-u) * (P + xc * S)) * (m : A) + xc * S = 0
  rw [show (-u) * (P + xc * S) * (m : A) = -(u * (m : A)) * (P + xc * S) by ring]
  rw [hu']
  ring

/-- The unit criterion: `(m : ℤ) prime to `p` gives `(m : 𝕎 A)` a unit, provided `(m : A)` is. -/
theorem natCast_isUnit (m : ℕ) (hm : IsUnit (m : A)) : IsUnit (m : WittVector p A) := by
  let u : A := ↑hm.unit⁻¹
  have hu : (m : A) * u = 1 := by
    simpa [u] using (Units.mul_inv hm.unit)
  have hmul : (m : WittVector p A) * WittVector.mk p (invFull (p := p) m u) = 1 := by
    apply WittVector.ext
    intro k
    cases k with
    | zero =>
        have hc0 : ((m : WittVector p A) : WittVector p A).coeff 0 = (m : A) := by
          exact map_natCast (WittVector.constantCoeff (p := p) (R := A)) m
        rw [WittVector.mul_coeff_zero]
        rw [hc0]
        change (m : A) * invFull (p := p) m u 0 = (1 : WittVector p A).coeff 0
        rw [invFull_zero (p := p) (A := A) (m := m) (u := u)]
        simpa using hu
    | succ n =>
        simpa using natCast_mul_coeff_succ (p := p) (A := A) (m := m) (u := u) (hu := hu) n
  refine ⟨⟨(m : WittVector p A), WittVector.mk p (invFull (p := p) m u), hmul, ?_⟩, rfl⟩
  rw [mul_comm]
  exact hmul

end UnitCriterion

section Coeff

variable {A : Type*} [CommRing A]
  (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : A))

/-- The `p`-adic valuation of `(r+1)!`. -/
noncomputable def vFact (r : ℕ) : ℕ :=
  padicValNat p (Nat.factorial (r + 1))

/-- The `p`-free part of `(r+1)!`. -/
def mfree (r : ℕ) : ℕ :=
  Nat.factorial (r + 1) / p ^ vFact p r

theorem vFact_le (r : ℕ) : vFact p r ≤ r := by
  exact Nat.lt_succ_iff.mp
    (padicValNat_factorial_lt_of_ne_zero p (n := r + 1) (by omega : r + 1 ≠ 0))

theorem factorial_eq_pow_mul (r : ℕ) :
    Nat.factorial (r + 1) = p ^ vFact p r * mfree p r := by
  unfold mfree vFact
  exact (Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := Nat.factorial (r + 1)))).symm

theorem mfree_ne_zero (r : ℕ) : mfree p r ≠ 0 := by
  intro h0
  have h := factorial_eq_pow_mul p r
  rw [h0, mul_zero] at h
  exact (Nat.factorial_ne_zero (r + 1)) h

theorem mfree_coprime (r : ℕ) : Nat.Coprime p (mfree p r) := by
  have hv : padicValNat p (mfree p r) = 0 := by
    unfold mfree vFact
    rw [padicValNat.div_pow (pow_padicValNat_dvd (p := p) (n := Nat.factorial (r + 1)))]
    exact Nat.sub_self _
  have hndvd : ¬ p ∣ mfree p r := by
    intro hd
    have hne : padicValNat p (mfree p r) ≠ 0 :=
      (dvd_iff_padicValNat_ne_zero (p := p) (n := mfree p r) (mfree_ne_zero p r)).mp hd
    exact hne hv
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hndvd

/-- The coefficient `p^r/(r+1)!` inside the `Z_(p)`-algebra `A`:
`(r+1)! = p^v · m` with `m` prime to `p`, so `p^r/(r+1)! = p^(r-v) · m⁻¹`. -/
noncomputable def coeff (r : ℕ) : A :=
  (p ^ (r - vFact p r) : ℕ) •
    ↑(((hZ (mfree p r) (mfree_coprime p r)).unit : Aˣ)⁻¹)

lemma natCast_mul_nsmul {R : Type*} [CommRing R] (a b : ℕ) (x : R) :
    (a : R) * (b • x) = (a * b : ℕ) • x := by
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

lemma nsmul_nsmul' {R : Type*} [CommRing R] (k l : ℕ) (a : R) :
    k • (l • a) = (k * l) • a := by
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

theorem coeff_mul_factorial (r : ℕ) :
    (Nat.factorial (r + 1) : A) * coeff p hZ r = (p ^ r : A) := by
  let u : Aˣ := (hZ (mfree p r) (mfree_coprime p r)).unit
  have hu : (mfree p r : A) * ↑u⁻¹ = 1 := by
    simpa [u, mul_comm] using (Units.inv_mul (hZ (mfree p r) (mfree_coprime p r)).unit)
  calc
    (Nat.factorial (r + 1) : A) * coeff p hZ r
        = (Nat.factorial (r + 1) * p ^ (r - vFact p r) : ℕ) • ↑u⁻¹ := by
          rw [coeff, natCast_mul_nsmul]
    _ = (p ^ vFact p r * mfree p r * p ^ (r - vFact p r) : ℕ) • ↑u⁻¹ := by
          rw [factorial_eq_pow_mul p r]
    _ = (p ^ (vFact p r + (r - vFact p r)) * mfree p r : ℕ) • ↑u⁻¹ := by
          congr 1
          rw [mul_assoc, mul_comm (mfree p r), ← mul_assoc, ← Nat.pow_add]
    _ = (p ^ r * mfree p r : ℕ) • ↑u⁻¹ := by
          rw [Nat.add_sub_of_le (vFact_le p r)]
    _ = (p ^ r : ℕ) • ((mfree p r : A) * ↑u⁻¹) := by
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    _ = (p ^ r : ℕ) • 1 := by rw [hu]
    _ = (p ^ r : A) := by simp

theorem coeff_zero : coeff p hZ 0 = 1 := by
  unfold coeff
  have hv : vFact p 0 = 0 := by
    unfold vFact
    rw [show Nat.factorial 1 = 1 from rfl]
    exact padicValNat.eq_zero_of_not_dvd (p := p) (Nat.Prime.not_dvd_one hp.out)
  have hm : mfree p 0 = 1 := by
    simp [mfree, hv]
  have hpow : p ^ (0 - vFact p 0) = 1 := by rw [hv]; simp
  have hu : (((hZ (mfree p 0) (mfree_coprime p 0)).unit⁻¹ : Aˣ) : A) = 1 := by
    have hmul : (((hZ (mfree p 0) (mfree_coprime p 0)).unit⁻¹ : Aˣ) : A) *
        ((hZ (mfree p 0) (mfree_coprime p 0)).unit : A) = 1 :=
      Units.inv_mul (hZ (mfree p 0) (mfree_coprime p 0)).unit
    have hunit : ((hZ (mfree p 0) (mfree_coprime p 0)).unit : A) = (1 : A) := by
      simpa [hm] using (hZ (mfree p 0) (mfree_coprime p 0)).unit_spec
    rw [hunit] at hmul
    simpa using hmul
  rw [hpow, hu]
  simp

end Coeff

-- The Witt-vector-valued coefficient `p^r/(r+1)! ∈ 𝕎 A` and the identities it satisfies.
-- These are the heart of the PD-structure on the verschiebung ideal (Lemma 3.9).
section CoeffW

variable {A : Type*} [CommRing A]
  (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : A))

/-- The `p`-free part of a natural number. -/
def pfree (a : ℕ) : ℕ := a / p ^ padicValNat p a

theorem pfree_ne_zero (a : ℕ) (ha : a ≠ 0) : pfree p a ≠ 0 := by
  unfold pfree
  intro h0
  have h := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := a))
  rw [h0, mul_zero] at h
  exact ha h.symm

theorem pfree_coprime (a : ℕ) (ha : a ≠ 0) : Nat.Coprime p (pfree p a) := by
  have hv : padicValNat p (pfree p a) = 0 := by
    unfold pfree
    rw [padicValNat.div_pow (p := p) (a := padicValNat p a) (b := a) (pow_padicValNat_dvd (p := p) (n := a))]
    exact Nat.sub_self _
  have hndvd : ¬ p ∣ pfree p a := by
    intro hd
    have hne : padicValNat p (pfree p a) ≠ 0 :=
      (dvd_iff_padicValNat_ne_zero (p := p) (n := pfree p a) (pfree_ne_zero p a ha)).mp hd
    exact hne hv
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hndvd

theorem pfree_mul_eq (a : ℕ) (_ha : a ≠ 0) :
    a = p ^ padicValNat p a * pfree p a := by
  unfold pfree
  exact (Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := a))).symm

theorem factorial_add (r s : ℕ) :
    Nat.factorial (r + s + 2) =
      Nat.factorial (r + 1) * Nat.factorial (s + 1) * Nat.choose (r + s + 2) (r + 1) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := r + s + 2) (k := r + 1) (by omega : r + 1 ≤ r + s + 2)
  rw [show (r + s + 2) - (r + 1) = s + 1 by omega] at h
  simpa [mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem vFact_add (r s : ℕ) :
    vFact p (r + s + 1) = vFact p r + vFact p s + padicValNat p (Nat.choose (r + s + 2) (r + 1)) := by
  unfold vFact
  rw [show (r + s + 1) + 1 = r + s + 2 by omega]
  rw [factorial_add r s]
  have hmul1 : padicValNat p (Nat.factorial (r + 1) * Nat.factorial (s + 1) * Nat.choose (r + s + 2) (r + 1)) =
      padicValNat p (Nat.factorial (r + 1) * Nat.factorial (s + 1)) + padicValNat p (Nat.choose (r + s + 2) (r + 1)) :=
    padicValNat.mul (p := p) (a := Nat.factorial (r + 1) * Nat.factorial (s + 1)) (b := Nat.choose (r + s + 2) (r + 1))
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (ne_of_gt (Nat.choose_pos (by omega : r + 1 ≤ r + s + 2)))
  have hmul2 : padicValNat p (Nat.factorial (r + 1) * Nat.factorial (s + 1)) =
      padicValNat p (Nat.factorial (r + 1)) + padicValNat p (Nat.factorial (s + 1)) :=
    padicValNat.mul (p := p) (a := Nat.factorial (r + 1)) (b := Nat.factorial (s + 1))
      (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [hmul1, hmul2]

/-- The `p`-free part of the binomial coefficient. -/
def Bfree (r s : ℕ) : ℕ := pfree p (Nat.choose (r + s + 2) (r + 1))

theorem Bfree_coprime (r s : ℕ) : Nat.Coprime p (Bfree p r s) := by
  exact pfree_coprime p (Nat.choose (r + s + 2) (r + 1))
    (ne_of_gt (Nat.choose_pos (by omega : r + 1 ≤ r + s + 2)))

theorem choose_eq_pow_mul_Bfree (r s : ℕ) :
    Nat.choose (r + s + 2) (r + 1) = p ^ padicValNat p (Nat.choose (r + s + 2) (r + 1)) * Bfree p r s := by
  unfold Bfree
  exact pfree_mul_eq p (Nat.choose (r + s + 2) (r + 1))
    (ne_of_gt (Nat.choose_pos (by omega : r + 1 ≤ r + s + 2)))

theorem mfree_mul (r s : ℕ) :
    mfree p r * mfree p s * Bfree p r s = mfree p (r + s + 1) := by
  have hLHS : p ^ vFact p (r + s + 1) * (mfree p r * mfree p s * Bfree p r s) =
      Nat.factorial (r + s + 2) := by
    calc
      p ^ vFact p (r + s + 1) * (mfree p r * mfree p s * Bfree p r s)
          = p ^ (vFact p r + vFact p s + padicValNat p (Nat.choose (r + s + 2) (r + 1))) *
              (mfree p r * mfree p s * Bfree p r s) := by rw [vFact_add p r s]
      _ = (p ^ vFact p r * mfree p r) * (p ^ vFact p s * mfree p s) *
              (p ^ padicValNat p (Nat.choose (r + s + 2) (r + 1)) * Bfree p r s) := by
            rw [Nat.pow_add, Nat.pow_add]
            ring
      _ = Nat.factorial (r + 1) * Nat.factorial (s + 1) * Nat.choose (r + s + 2) (r + 1) := by
            conv_rhs => rw [factorial_eq_pow_mul p r, factorial_eq_pow_mul p s, choose_eq_pow_mul_Bfree p r s]
      _ = Nat.factorial (r + s + 2) := (factorial_add r s).symm
  have hRHS : p ^ vFact p (r + s + 1) * mfree p (r + s + 1) = Nat.factorial (r + s + 2) := by
    rw [show (r + s + 1) + 1 = r + s + 2 by omega]
    exact (factorial_eq_pow_mul p (r + s + 1)).symm
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.Prime.ne_zero hp.out)) (hLHS.trans hRHS.symm)

theorem uniformBell_ne_zero (a b : ℕ) : Nat.uniformBell a b ≠ 0 := by
  intro h0
  by_cases hb : b = 0
  · rw [hb, Nat.uniformBell_zero_right] at h0
    exact (by norm_num : (1 : ℕ) ≠ 0) h0
  · have h := Nat.uniformBell_mul_eq a (n := b) (ne_of_gt (Nat.pos_of_ne_zero hb))
    rw [h0, zero_mul, zero_mul] at h
    exact (Nat.factorial_ne_zero (a * b)) h.symm

theorem factorial_pow (n m : ℕ) :
    Nat.factorial ((m + 1) * (n + 1)) =
      Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1) * Nat.uniformBell (n + 1) (m + 1) := by
  have h := Nat.uniformBell_mul_eq (n + 1) (n := m + 1) (by omega : m + 1 ≠ 0)
  rw [mul_comm (n + 1) (m + 1)] at h
  simpa [mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem vFact_pow (n m : ℕ) :
    vFact p ((m + 1) * (n + 1) - 1) = vFact p n + (n + 1) * vFact p m + padicValNat p (Nat.uniformBell (n + 1) (m + 1)) := by
  unfold vFact
  have hpos : 0 < (m + 1) * (n + 1) := by positivity
  rw [show ((m + 1) * (n + 1) - 1) + 1 = (m + 1) * (n + 1) by omega]
  rw [factorial_pow n m]
  have hmul1 : padicValNat p (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1) * Nat.uniformBell (n + 1) (m + 1)) =
      padicValNat p (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) + padicValNat p (Nat.uniformBell (n + 1) (m + 1)) :=
    padicValNat.mul (p := p) (a := Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) (b := Nat.uniformBell (n + 1) (m + 1))
      (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.factorial_ne_zero _)))
      (uniformBell_ne_zero _ _)
  have hmul2 : padicValNat p (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) =
      padicValNat p (Nat.factorial (n + 1)) + padicValNat p (Nat.factorial (m + 1) ^ (n + 1)) :=
    padicValNat.mul (p := p) (a := Nat.factorial (n + 1)) (b := Nat.factorial (m + 1) ^ (n + 1))
      (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.factorial_ne_zero _))
  have hpow : padicValNat p (Nat.factorial (m + 1) ^ (n + 1)) = (n + 1) * padicValNat p (Nat.factorial (m + 1)) :=
    padicValNat.pow (p := p) (a := Nat.factorial (m + 1)) (n := n + 1)
  rw [hmul1, hmul2, hpow]

/-- The `p`-free part of the uniformBell coefficient. -/
def Cfree (n m : ℕ) : ℕ := pfree p (Nat.uniformBell (n + 1) (m + 1))

theorem Cfree_coprime (n m : ℕ) : Nat.Coprime p (Cfree p n m) := by
  exact pfree_coprime p (Nat.uniformBell (n + 1) (m + 1)) (uniformBell_ne_zero _ _)

theorem uniformBell_eq_pow_mul_Cfree (n m : ℕ) :
    Nat.uniformBell (n + 1) (m + 1) = p ^ padicValNat p (Nat.uniformBell (n + 1) (m + 1)) * Cfree p n m := by
  unfold Cfree
  exact pfree_mul_eq p (Nat.uniformBell (n + 1) (m + 1)) (uniformBell_ne_zero (n + 1) (m + 1))

theorem mfree_pow (n m : ℕ) :
    mfree p n * (mfree p m) ^ (n + 1) * Cfree p n m = mfree p ((m + 1) * (n + 1) - 1) := by
  have hLHS : p ^ vFact p ((m + 1) * (n + 1) - 1) *
      (mfree p n * (mfree p m) ^ (n + 1) * Cfree p n m) = Nat.factorial ((m + 1) * (n + 1)) := by
    calc
      p ^ vFact p ((m + 1) * (n + 1) - 1) * (mfree p n * (mfree p m) ^ (n + 1) * Cfree p n m)
          = p ^ (vFact p n + (n + 1) * vFact p m + padicValNat p (Nat.uniformBell (n + 1) (m + 1))) *
              (mfree p n * (mfree p m) ^ (n + 1) * Cfree p n m) := by rw [vFact_pow p n m]
      _ = (p ^ vFact p n * mfree p n) * (p ^ vFact p m * mfree p m) ^ (n + 1) *
              (p ^ padicValNat p (Nat.uniformBell (n + 1) (m + 1)) * Cfree p n m) := by
            rw [show vFact p n + (n + 1) * vFact p m + padicValNat p (Nat.uniformBell (n + 1) (m + 1)) =
                vFact p n + ((n + 1) * vFact p m + padicValNat p (Nat.uniformBell (n + 1) (m + 1))) by omega]
            rw [Nat.pow_add, Nat.pow_add]
            rw [show (n + 1) * vFact p m = vFact p m * (n + 1) by ring]
            rw [pow_mul]
            rw [mul_pow]
            ring
      _ = Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1) * Nat.uniformBell (n + 1) (m + 1) := by
            conv_rhs => rw [factorial_eq_pow_mul p n, factorial_eq_pow_mul p m, uniformBell_eq_pow_mul_Cfree p n m]
      _ = Nat.factorial ((m + 1) * (n + 1)) := (factorial_pow n m).symm
  have hRHS : p ^ vFact p ((m + 1) * (n + 1) - 1) * mfree p ((m + 1) * (n + 1) - 1) =
      Nat.factorial ((m + 1) * (n + 1)) := by
    have hpos : 0 < (m + 1) * (n + 1) := by positivity
    rw [show (m + 1) * (n + 1) = ((m + 1) * (n + 1) - 1) + 1 by omega]
    exact (factorial_eq_pow_mul p ((m + 1) * (n + 1) - 1)).symm
  exact mul_left_cancel₀ (pow_ne_zero _ (Nat.Prime.ne_zero hp.out)) (hLHS.trans hRHS.symm)

/-- The unit `(M r : 𝕎 A)ˣ`, where `M r` is the `p`-free part of `(r+1)!`. -/
noncomputable def unitW (r : ℕ) : (WittVector p A)ˣ :=
  (natCast_isUnit (p := p) (A := A) (m := mfree p r) (hZ (mfree p r) (mfree_coprime p r))).unit

lemma unitW_val (r : ℕ) : ↑(unitW p hZ r) = (mfree p r : WittVector p A) :=
  (natCast_isUnit (p := p) (A := A) (m := mfree p r) (hZ (mfree p r) (mfree_coprime p r))).unit_spec

/-- The coefficient `p^r/(r+1)!` inside `𝕎 A`:
`p^r/(r+1)! = p^(r - v) · (M r)⁻¹` with `(r+1)! = p^v · M r`. -/
noncomputable def cW (r : ℕ) : WittVector p A :=
  (p ^ (r - vFact p r) : ℕ) • ↑((unitW p hZ r)⁻¹)

theorem cW_mul_factorial (r : ℕ) :
    (Nat.factorial (r + 1) : WittVector p A) * cW p hZ r = (p ^ r : WittVector p A) := by
  let u : (WittVector p A)ˣ := unitW p hZ r
  have hval : ↑u = (mfree p r : WittVector p A) := by
    exact (natCast_isUnit (p := p) (A := A) (m := mfree p r) (hZ (mfree p r) (mfree_coprime p r))).unit_spec
  have hu : (mfree p r : WittVector p A) * ↑u⁻¹ = 1 := by
    have hinv := Units.inv_mul (unitW p hZ r)
    rw [hval, mul_comm] at hinv
    simpa [u] using hinv
  calc
    (Nat.factorial (r + 1) : WittVector p A) * cW p hZ r
        = (Nat.factorial (r + 1) * p ^ (r - vFact p r) : ℕ) • ↑u⁻¹ := by
          rw [cW, natCast_mul_nsmul]
    _ = (p ^ vFact p r * mfree p r * p ^ (r - vFact p r) : ℕ) • ↑u⁻¹ := by
          rw [factorial_eq_pow_mul p r]
    _ = (p ^ (vFact p r + (r - vFact p r)) * mfree p r : ℕ) • ↑u⁻¹ := by
          congr 1
          rw [mul_assoc, mul_comm (mfree p r), ← mul_assoc, ← Nat.pow_add]
    _ = (p ^ r * mfree p r : ℕ) • ↑u⁻¹ := by
          rw [Nat.add_sub_of_le (vFact_le p r)]
    _ = (p ^ r : ℕ) • ((mfree p r : WittVector p A) * ↑u⁻¹) := by
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    _ = (p ^ r : ℕ) • 1 := by rw [hu]
    _ = (p ^ r : WittVector p A) := by simp

theorem cW_zero : cW p hZ 0 = 1 := by
  unfold cW
  have hv : vFact p 0 = 0 := by
    unfold vFact
    rw [show Nat.factorial 1 = 1 from rfl]
    exact padicValNat.eq_zero_of_not_dvd (p := p) (Nat.Prime.not_dvd_one hp.out)
  have hm : mfree p 0 = 1 := by
    simp [mfree, hv]
  have hpow : p ^ (0 - vFact p 0) = 1 := by rw [hv]; simp
  have hu : (((unitW p hZ 0)⁻¹ : (WittVector p A)ˣ) : WittVector p A) = 1 := by
    have hmul : (((unitW p hZ 0)⁻¹ : (WittVector p A)ˣ) : WittVector p A) *
        (unitW p hZ 0 : WittVector p A) = 1 :=
      Units.inv_mul (unitW p hZ 0)
    have hval : (unitW p hZ 0 : WittVector p A) = (1 : WittVector p A) := by
      have hv2 : (unitW p hZ 0 : WittVector p A) = (mfree p 0 : WittVector p A) := by
        exact (natCast_isUnit (p := p) (A := A) (m := mfree p 0) (hZ (mfree p 0) (mfree_coprime p 0))).unit_spec
      simpa [hm] using hv2
    rw [hval] at hmul
    simpa using hmul
  rw [hpow, hu]
  simp

/-- The unit `(a : 𝕎 A)ˣ` for `a` prime to `p`. -/
noncomputable def unitOf (a : ℕ) (ha : Nat.Coprime p a) : (WittVector p A)ˣ :=
  (natCast_isUnit (p := p) (A := A) (m := a) (hZ a ha)).unit

lemma unitOf_val (a : ℕ) (ha : Nat.Coprime p a) :
    ↑(unitOf p hZ a ha) = (a : WittVector p A) :=
  (natCast_isUnit (p := p) (A := A) (m := a) (hZ a ha)).unit_spec

/-- If `a * b * c = d` and `a, b, c` are prime to `p` (hence units in `𝕎 A`),
then `a⁻¹ · b⁻¹ = c · d⁻¹` in `𝕎 A`. -/
lemma unit_inv_mul_unit_inv {a b c d : ℕ} (habc : a * b * c = d)
    (ha : Nat.Coprime p a) (hb : Nat.Coprime p b) (hc : Nat.Coprime p c)
    (hd : Nat.Coprime p d) :
    ↑((unitOf p hZ a ha)⁻¹) * ↑((unitOf p hZ b hb)⁻¹) =
      (c : WittVector p A) * ↑((unitOf p hZ d hd)⁻¹) := by
  have hua : (unitOf p hZ a ha : WittVector p A) = (a : WittVector p A) := unitOf_val p hZ a ha
  have hub : (unitOf p hZ b hb : WittVector p A) = (b : WittVector p A) := unitOf_val p hZ b hb
  have huc : (unitOf p hZ c hc : WittVector p A) = (c : WittVector p A) := unitOf_val p hZ c hc
  have hud : (unitOf p hZ d hd : WittVector p A) = (d : WittVector p A) := unitOf_val p hZ d hd
  have hprod : unitOf p hZ a ha * unitOf p hZ b hb * unitOf p hZ c hc =
      unitOf p hZ d hd := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hua, hub, huc, hud]
    norm_cast
    rw [habc]
  have hinv : (unitOf p hZ c hc)⁻¹ * (unitOf p hZ b hb)⁻¹ * (unitOf p hZ a ha)⁻¹ =
      (unitOf p hZ d hd)⁻¹ := by
    calc
      (unitOf p hZ c hc)⁻¹ * (unitOf p hZ b hb)⁻¹ * (unitOf p hZ a ha)⁻¹
          = (unitOf p hZ a ha * unitOf p hZ b hb * unitOf p hZ c hc)⁻¹ := by group
      _ = (unitOf p hZ d hd)⁻¹ := by rw [hprod]
  have h2 : (unitOf p hZ b hb)⁻¹ * (unitOf p hZ a ha)⁻¹ =
      unitOf p hZ c hc * (unitOf p hZ d hd)⁻¹ := by
    calc
      (unitOf p hZ b hb)⁻¹ * (unitOf p hZ a ha)⁻¹
          = unitOf p hZ c hc * (unitOf p hZ c hc)⁻¹ * (unitOf p hZ b hb)⁻¹ *
              (unitOf p hZ a ha)⁻¹ := by group
      _ = unitOf p hZ c hc * ((unitOf p hZ c hc)⁻¹ * (unitOf p hZ b hb)⁻¹ *
              (unitOf p hZ a ha)⁻¹) := by group
      _ = unitOf p hZ c hc * (unitOf p hZ d hd)⁻¹ := by rw [hinv]
  have h2' : ↑((unitOf p hZ b hb)⁻¹) * ↑((unitOf p hZ a ha)⁻¹) =
      (c : WittVector p A) * ↑((unitOf p hZ d hd)⁻¹) := by
    simpa [huc] using congrArg (fun u : (WittVector p A)ˣ => (u : WittVector p A)) h2
  rw [mul_comm]
  exact h2'

/-- The exponent identity behind the `add`/`mul` PD axioms. -/
theorem coeff_mul_nat (r s : ℕ) :
    p ^ (r + s + 1 - vFact p r - vFact p s) * Bfree p r s =
      Nat.choose (r + s + 2) (r + 1) * p ^ (r + s + 1 - vFact p (r + s + 1)) := by
  let pv := padicValNat p (Nat.choose (r + s + 2) (r + 1))
  have hvf := vFact_add p r s
  have hch := choose_eq_pow_mul_Bfree p r s
  have hle : vFact p r + vFact p s + pv ≤ r + s + 1 := by
    rw [← hvf]
    exact vFact_le p (r + s + 1)
  calc
    p ^ (r + s + 1 - vFact p r - vFact p s) * Bfree p r s
        = p ^ (pv + (r + s + 1 - (vFact p r + vFact p s + pv))) * Bfree p r s := by
          have hexp : r + s + 1 - vFact p r - vFact p s =
              pv + (r + s + 1 - (vFact p r + vFact p s + pv)) := by omega
          rw [hexp]
    _ = p ^ (pv + (r + s + 1 - vFact p (r + s + 1))) * Bfree p r s := by
          rw [hvf]
    _ = (p ^ pv * Bfree p r s) * p ^ (r + s + 1 - vFact p (r + s + 1)) := by
          rw [pow_add]
          ring
    _ = Nat.choose (r + s + 2) (r + 1) * p ^ (r + s + 1 - vFact p (r + s + 1)) := by
          rw [hch]

/-- `cW r * cW s = p^(r - v + s - v) · Bfree · (M (r+s+1))⁻¹`. -/
theorem cW_mul_cW (r s : ℕ) :
    cW p hZ r * cW p hZ s =
      (p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s : ℕ) •
        ↑((unitW p hZ (r + s + 1))⁻¹) := by
  have hu : ↑((unitW p hZ r)⁻¹) * ↑((unitW p hZ s)⁻¹) =
      (Bfree p r s : WittVector p A) * ↑((unitW p hZ (r + s + 1))⁻¹) := by
    have h := unit_inv_mul_unit_inv (p := p) (hZ := hZ)
      (a := mfree p r) (b := mfree p s) (c := Bfree p r s) (d := mfree p (r + s + 1))
      (mfree_mul p r s) (mfree_coprime p r) (mfree_coprime p s) (Bfree_coprime p r s)
      (mfree_coprime p (r + s + 1))
    simpa [unitW, unitOf] using h
  calc
    cW p hZ r * cW p hZ s
        = ((p ^ (r - vFact p r) : ℕ) • ↑((unitW p hZ r)⁻¹)) *
            ((p ^ (s - vFact p s) : ℕ) • ↑((unitW p hZ s)⁻¹)) := by
          rfl
    _ = (p ^ (r - vFact p r) * p ^ (s - vFact p s) : ℕ) •
          (↑((unitW p hZ r)⁻¹) * ↑((unitW p hZ s)⁻¹)) := by
          rw [nsmul_mul_eq, mul_nsmul_eq, nsmul_nsmul']
    _ = (p ^ (r - vFact p r) * p ^ (s - vFact p s) : ℕ) •
          ((Bfree p r s : WittVector p A) * ↑((unitW p hZ (r + s + 1))⁻¹)) := by
          rw [hu]
    _ = (p ^ (r - vFact p r) * p ^ (s - vFact p s) * Bfree p r s : ℕ) •
          ↑((unitW p hZ (r + s + 1))⁻¹) := by
          simp [nsmul_eq_mul, Nat.cast_mul]
          ring
    _ = (p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s : ℕ) •
          ↑((unitW p hZ (r + s + 1))⁻¹) := by
          have hexp : p ^ (r - vFact p r) * p ^ (s - vFact p s) * Bfree p r s =
              p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s := by
            rw [← Nat.pow_add]
          rw [hexp]

/-- The coefficient identity behind the `add` and `mul` PD axioms:
`p · cW r · cW s = binom · cW (r+s+1)`. -/
theorem coeff_mul_identity (r s : ℕ) :
    (p : WittVector p A) * cW p hZ r * cW p hZ s =
      (Nat.choose (r + s + 2) (r + 1) : WittVector p A) * cW p hZ (r + s + 1) := by
  have hcm := cW_mul_cW p hZ r s
  have h1 : vFact p r ≤ r := vFact_le p r
  have h2 : vFact p s ≤ s := vFact_le p s
  calc
    (p : WittVector p A) * cW p hZ r * cW p hZ s
        = (p : WittVector p A) * (p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s : ℕ) •
            ↑((unitW p hZ (r + s + 1))⁻¹) := by
          rw [mul_assoc, hcm]
    _ = (p * (p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s) : ℕ) •
          ↑((unitW p hZ (r + s + 1))⁻¹) := by
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    _ = (p ^ (r + s + 1 - vFact p r - vFact p s) * Bfree p r s : ℕ) •
          ↑((unitW p hZ (r + s + 1))⁻¹) := by
          congr 1
          have hpow : p * p ^ (r - vFact p r + (s - vFact p s)) =
              p ^ (r + s + 1 - vFact p r - vFact p s) := by
            rw [mul_comm]
            rw [← pow_succ]
            congr 1
            omega
          calc
            p * (p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s)
                = p * p ^ (r - vFact p r + (s - vFact p s)) * Bfree p r s := by ring
            _ = p ^ (r + s + 1 - vFact p r - vFact p s) * Bfree p r s := by rw [hpow]
    _ = (Nat.choose (r + s + 2) (r + 1) * p ^ (r + s + 1 - vFact p (r + s + 1)) : ℕ) •
          ↑((unitW p hZ (r + s + 1))⁻¹) := by
          congr 1
          exact coeff_mul_nat p r s
    _ = (Nat.choose (r + s + 2) (r + 1) : WittVector p A) * cW p hZ (r + s + 1) := by
          unfold cW
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- The exponent identity behind the `comp` PD axiom. -/
theorem coeff_comp_nat (n m : ℕ) :
    p ^ (n - vFact p n + (n + 1) * (m - vFact p m)) * Cfree p n m =
      Nat.uniformBell (n + 1) (m + 1) *
        p ^ (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1)) := by
  let pv := padicValNat p (Nat.uniformBell (n + 1) (m + 1))
  have hvf := vFact_pow p n m
  have hub := uniformBell_eq_pow_mul_Cfree p n m
  have hle : vFact p n + (n + 1) * vFact p m + pv ≤ (m + 1) * (n + 1) - 1 := by
    rw [← hvf]
    exact vFact_le p ((m + 1) * (n + 1) - 1)
  calc
    p ^ (n - vFact p n + (n + 1) * (m - vFact p m)) * Cfree p n m
        = p ^ ((m + 1) * (n + 1) - 1 - vFact p n - (n + 1) * vFact p m) * Cfree p n m := by
          have hexp : n - vFact p n + (n + 1) * (m - vFact p m) =
              (m + 1) * (n + 1) - 1 - vFact p n - (n + 1) * vFact p m := by
            rw [Nat.mul_sub_left_distrib]
            have hmul : (m + 1) * (n + 1) = (n + 1) * m + n + 1 := by
              rw [Nat.mul_comm, Nat.mul_succ]
              set X := (n + 1) * m
              omega
            rw [hmul]
            set X := (n + 1) * m
            set Y := (n + 1) * vFact p m
            have hY : Y ≤ X := by
              dsimp [X, Y]
              exact Nat.mul_le_mul_left (n + 1) (vFact_le p m)
            have hvn : vFact p n ≤ n := vFact_le p n
            omega
          rw [hexp]
    _ = p ^ (pv + (((m + 1) * (n + 1) - 1) - (vFact p n + (n + 1) * vFact p m + pv))) * Cfree p n m := by
          have hexp : (m + 1) * (n + 1) - 1 - vFact p n - (n + 1) * vFact p m =
              pv + (((m + 1) * (n + 1) - 1) - (vFact p n + (n + 1) * vFact p m + pv)) := by
            set D := (m + 1) * (n + 1) - 1
            set Y := (n + 1) * vFact p m
            have hD : vFact p n + Y + pv ≤ D := by
              simpa [D, Y] using hle
            omega
          rw [hexp]
    _ = p ^ (pv + (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1))) * Cfree p n m := by
          rw [hvf]
    _ = (p ^ pv * Cfree p n m) * p ^ (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1)) := by
          rw [pow_add]
          ring
    _ = Nat.uniformBell (n + 1) (m + 1) * p ^ (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1)) := by
          rw [hub]

/-- The coefficient identity behind the `comp` PD axiom:
`cW n · cW m^(n+1) = uniformBell · cW ((m+1)(n+1)-1)`. -/
theorem coeff_comp_identity (n m : ℕ) :
    cW p hZ n * (cW p hZ m) ^ (n + 1) =
      (Nat.uniformBell (n + 1) (m + 1) : WittVector p A) * cW p hZ ((m + 1) * (n + 1) - 1) := by
  have hpowu : (unitW p hZ m) ^ (n + 1) = unitOf p hZ ((mfree p m) ^ (n + 1))
      (Nat.Coprime.pow_right (n + 1) (mfree_coprime p m)) := by
    apply Units.ext
    rw [show (↑(unitW p hZ m ^ (n + 1)) : WittVector p A) = (↑(unitW p hZ m)) ^ (n + 1) from rfl]
    rw [unitW_val p hZ m]
    norm_cast
  have hu : ↑((unitW p hZ n)⁻¹) * ↑(((unitW p hZ m) ^ (n + 1))⁻¹) =
      (Cfree p n m : WittVector p A) * ↑((unitW p hZ ((m + 1) * (n + 1) - 1))⁻¹) := by
    rw [hpowu]
    have h := unit_inv_mul_unit_inv (p := p) (hZ := hZ)
      (a := mfree p n) (b := (mfree p m) ^ (n + 1)) (c := Cfree p n m)
      (d := mfree p ((m + 1) * (n + 1) - 1))
      (mfree_pow p n m) (mfree_coprime p n)
      (Nat.Coprime.pow_right (n + 1) (mfree_coprime p m)) (Cfree_coprime p n m)
      (mfree_coprime p ((m + 1) * (n + 1) - 1))
    simpa [unitW, unitOf] using h
  have hpow2 : ((cW p hZ m) ^ (n + 1)) = (p ^ ((n + 1) * (m - vFact p m)) : ℕ) •
      (↑(((unitW p hZ m) ^ (n + 1))⁻¹) : WittVector p A) := by
    calc
      (cW p hZ m) ^ (n + 1)
          = ((p ^ (m - vFact p m) : ℕ) • (↑((unitW p hZ m)⁻¹) : WittVector p A)) ^ (n + 1) := by
            rfl
      _ = (p ^ ((n + 1) * (m - vFact p m)) : ℕ) •
            (↑(((unitW p hZ m) ^ (n + 1))⁻¹) : WittVector p A) := by
            simp [pow_mul, mul_comm, mul_pow]
  calc
    cW p hZ n * (cW p hZ m) ^ (n + 1)
        = ((p ^ (n - vFact p n) : ℕ) • ↑((unitW p hZ n)⁻¹)) *
            (p ^ ((n + 1) * (m - vFact p m)) : ℕ) • ↑(((unitW p hZ m) ^ (n + 1))⁻¹) := by
          rw [hpow2]
          rfl
    _ = (p ^ (n - vFact p n) * p ^ ((n + 1) * (m - vFact p m)) : ℕ) •
          (↑((unitW p hZ n)⁻¹) * ↑(((unitW p hZ m) ^ (n + 1))⁻¹)) := by
          rw [nsmul_mul_eq, mul_nsmul_eq, nsmul_nsmul']
    _ = (p ^ (n - vFact p n) * p ^ ((n + 1) * (m - vFact p m)) : ℕ) •
          ((Cfree p n m : WittVector p A) * ↑((unitW p hZ ((m + 1) * (n + 1) - 1))⁻¹)) := by
          rw [hu]
    _ = (p ^ (n - vFact p n) * p ^ ((n + 1) * (m - vFact p m)) * Cfree p n m : ℕ) •
          ↑((unitW p hZ ((m + 1) * (n + 1) - 1))⁻¹) := by
          simp [nsmul_eq_mul, Nat.cast_mul]
          ring
    _ = (p ^ (n - vFact p n + (n + 1) * (m - vFact p m)) * Cfree p n m : ℕ) •
          ↑((unitW p hZ ((m + 1) * (n + 1) - 1))⁻¹) := by
          have hexp : p ^ (n - vFact p n) * p ^ ((n + 1) * (m - vFact p m)) * Cfree p n m =
              p ^ (n - vFact p n + (n + 1) * (m - vFact p m)) * Cfree p n m := by
            rw [← Nat.pow_add]
          rw [hexp]
    _ = (Nat.uniformBell (n + 1) (m + 1) * p ^ (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1)) : ℕ) •
          ↑((unitW p hZ ((m + 1) * (n + 1) - 1))⁻¹) := by
          have hexp : p ^ (n - vFact p n + (n + 1) * (m - vFact p m)) * Cfree p n m =
              Nat.uniformBell (n + 1) (m + 1) * p ^ (((m + 1) * (n + 1) - 1) - vFact p ((m + 1) * (n + 1) - 1)) := by
            exact coeff_comp_nat p n m
          rw [hexp]
    _ = (Nat.uniformBell (n + 1) (m + 1) : WittVector p A) * cW p hZ ((m + 1) * (n + 1) - 1) := by
          unfold cW
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end CoeffW

section PDVerschiebung

variable {A : Type*} [CommRing A]
  (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : A))

/-- `rep` of an ideal element determined by its verschiebung value. -/
lemma rep_eq_of_verschiebung {A : Type*} [CommRing A] (x : verschiebungIdeal p A)
    (a : WittVector p A) (h : WittVector.verschiebung a = x.val) : rep p x = a := by
  apply verschiebung_injective p
  rw [verschiebung_rep]
  exact h.symm

/-- `γ_r(Va) = p^(r-1)/r! · V(a^r)` on the verschiebung ideal (Lemma 3.9). -/
noncomputable def gammaVerschiebung (r : ℕ) (x : verschiebungIdeal p A) : WittVector p A :=
  if _hr : r = 0 then 1
  else cW p hZ (r - 1) * WittVector.verschiebung ((rep p x) ^ r)

lemma gammaVerschiebung_zero (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ 0 x = 1 := by
  simp [gammaVerschiebung]

lemma gammaVerschiebung_one (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ 1 x = x.val := by
  unfold gammaVerschiebung
  have h10 : (1 : ℕ) ≠ 0 := by omega
  rw [dite_eq_right h10]
  rw [cW_zero p hZ]
  rw [show (rep p x) ^ 1 = rep p x by simp]
  rw [one_mul]
  exact verschiebung_rep p x

lemma gammaVerschiebung_mem {r : ℕ} (_hr : 0 < r) (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ r x ∈ verschiebungIdeal p A := by
  have hr0 : r ≠ 0 := by omega
  rw [gammaVerschiebung, dite_eq_right hr0]
  have hx : WittVector.verschiebung ((rep p x) ^ r) ∈ verschiebungIdeal p A := by
    exact ⟨(rep p x) ^ r, rfl⟩
  simpa using (verschiebungIdeal p A).smul_mem (cW p hZ (r - 1)) hx

lemma gammaVerschiebung_homog (n : ℕ) (a : WittVector p A) (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ (n + 1) (a • x) =
      a ^ (n + 1) * gammaVerschiebung p hZ (n + 1) x := by
  have hn0 : n + 1 ≠ 0 := by omega
  rw [gammaVerschiebung, gammaVerschiebung]
  simp only [dite_eq_right hn0]
  have hrep : rep p (a • x) = rep p x * WittVector.frobenius a := rep_smul p a x
  rw [hrep]
  rw [mul_pow]
  rw [← map_pow (WittVector.frobenius (p := p) (R := A)) a (n + 1)]
  rw [WittVector.verschiebung_mul_frobenius]
  ring

lemma gammaVerschiebung_mul (m n : ℕ) (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ (m + 1) x * gammaVerschiebung p hZ (n + 1) x =
      (Nat.choose (m + n + 2) (m + 1) : WittVector p A) *
        gammaVerschiebung p hZ (m + n + 2) x := by
  have hm0 : m + 1 ≠ 0 := by omega
  have hn0 : n + 1 ≠ 0 := by omega
  have hk0 : m + n + 2 ≠ 0 := by omega
  rw [gammaVerschiebung, gammaVerschiebung, gammaVerschiebung]
  simp only [dite_eq_right hm0, dite_eq_right hn0, dite_eq_right hk0]
  set V : WittVector p A →+ WittVector p A := WittVector.verschiebung (p := p) (R := A)
  calc
    cW p hZ (m + 1 - 1) * V ((rep p x) ^ (m + 1)) *
        (cW p hZ (n + 1 - 1) * V ((rep p x) ^ (n + 1)))
        = cW p hZ m * V ((rep p x) ^ (m + 1)) * cW p hZ n * V ((rep p x) ^ (n + 1)) := by
          rw [show m + 1 - 1 = m by omega, show n + 1 - 1 = n by omega]
          ring
    _ = (cW p hZ m * cW p hZ n) * (V ((rep p x) ^ (m + 1)) * V ((rep p x) ^ (n + 1))) := by ring
    _ = (cW p hZ m * cW p hZ n) * (p • V ((rep p x) ^ (m + 1) * (rep p x) ^ (n + 1))) := by
          rw [verschiebung_mul_verschiebung]
    _ = (cW p hZ m * cW p hZ n) * (p • V ((rep p x) ^ (m + n + 2))) := by
          have hpow : (rep p x) ^ (m + 1) * (rep p x) ^ (n + 1) = (rep p x) ^ (m + n + 2) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
    _ = ((p : WittVector p A) * cW p hZ m * cW p hZ n) * V ((rep p x) ^ (m + n + 2)) := by
          rw [nsmul_eq_mul]
          ring
    _ = (Nat.choose (m + n + 2) (m + 1) : WittVector p A) * cW p hZ (m + n + 1) *
          V ((rep p x) ^ (m + n + 2)) := by
          rw [← coeff_mul_identity p hZ m n]
    _ = (Nat.choose (m + n + 2) (m + 1) : WittVector p A) *
          (cW p hZ (m + n + 2 - 1) * V ((rep p x) ^ (m + n + 2))) := by
          rw [show m + n + 2 - 1 = m + n + 1 by omega]
          ring

lemma gammaVerschiebung_add (n : ℕ) (x y : verschiebungIdeal p A) :
    gammaVerschiebung p hZ (n + 1) (x + y) =
      ∑ i ∈ Finset.range (n + 2),
        gammaVerschiebung p hZ i x * gammaVerschiebung p hZ (n + 1 - i) y := by
  let a : WittVector p A := rep p x
  let b : WittVector p A := rep p y
  have hrep_add : rep p (x + y) = a + b := by
    dsimp [a, b]
    exact rep_add p x y
  have hn0 : n + 1 ≠ 0 := by omega
  rw [gammaVerschiebung]
  simp only [dite_eq_right hn0]
  rw [hrep_add]
  rw [show n + 1 - 1 = n by omega]
  set V : WittVector p A →+ WittVector p A := WittVector.verschiebung (p := p) (R := A)
  have hL : cW p hZ n * V ((a + b) ^ (n + 1)) =
      ∑ i ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) i : ℕ) • (cW p hZ n * V (a ^ i * b ^ (n + 1 - i))) := by
    rw [add_pow]
    rw [map_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show a ^ i * b ^ (n + 1 - i) * (Nat.choose (n + 1) i : WittVector p A) =
        (Nat.choose (n + 1) i : ℕ) • (a ^ i * b ^ (n + 1 - i)) by
      rw [mul_comm, ← nsmul_eq_mul]]
    rw [map_nsmul]
    rw [mul_nsmul_eq]
  have hterm : ∀ i : ℕ, i ∈ Finset.range (n + 2) →
      gammaVerschiebung p hZ i x * gammaVerschiebung p hZ (n + 1 - i) y =
        (Nat.choose (n + 1) i : ℕ) • (cW p hZ n * V (a ^ i * b ^ (n + 1 - i))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      rw [gammaVerschiebung, gammaVerschiebung]
      simp only [dite_eq_right (by omega : n + 1 - 0 ≠ 0)]
      rw [show (n + 1 - 0) - 1 = n by omega]
      rw [show Nat.choose (n + 1) 0 = 1 by simp]
      simp [V, a, b]
    · by_cases hin : i = n + 1
      · subst i
        rw [gammaVerschiebung, gammaVerschiebung]
        simp only [dite_eq_right (by omega : n + 1 ≠ 0)]
        rw [show n + 1 - 1 = n by omega]
        rw [show Nat.choose (n + 1) (n + 1) = 1 by simp]
        simp [V, a, b]
      · have hi1 : 1 ≤ i := by omega
        have hi_lt : i < n + 2 := Finset.mem_range.mp hi
        have hinle : i ≤ n := by omega
        have hin0 : n + 1 - i ≠ 0 := by omega
        rw [gammaVerschiebung, gammaVerschiebung]
        simp only [dite_eq_right (by omega : i ≠ 0), dite_eq_right hin0]
        calc
          cW p hZ (i - 1) * V (a ^ i) *
              (cW p hZ (n + 1 - i - 1) * V (b ^ (n + 1 - i)))
              = cW p hZ (i - 1) * V (a ^ i) * cW p hZ (n - i) * V (b ^ (n + 1 - i)) := by
                rw [show n + 1 - i - 1 = n - i by omega]
                ring
          _ = (cW p hZ (i - 1) * cW p hZ (n - i)) *
                (V (a ^ i) * V (b ^ (n + 1 - i))) := by ring
          _ = (cW p hZ (i - 1) * cW p hZ (n - i)) *
                (p • V (a ^ i * b ^ (n + 1 - i))) := by
                rw [verschiebung_mul_verschiebung]
          _ = ((p : WittVector p A) * cW p hZ (i - 1) * cW p hZ (n - i)) *
                V (a ^ i * b ^ (n + 1 - i)) := by
                rw [nsmul_eq_mul]
                ring
          _ = (Nat.choose ((i - 1) + (n - i) + 2) ((i - 1) + 1) : WittVector p A) *
                cW p hZ ((i - 1) + (n - i) + 1) * V (a ^ i * b ^ (n + 1 - i)) := by
                rw [coeff_mul_identity p hZ (i - 1) (n - i)]
          _ = (Nat.choose (n + 1) i : WittVector p A) * cW p hZ n *
                V (a ^ i * b ^ (n + 1 - i)) := by
                have h1 : (i - 1) + (n - i) + 2 = n + 1 := by omega
                have h2 : (i - 1) + (n - i) + 1 = n := by omega
                have h3 : (i - 1) + 1 = i := by omega
                rw [h1, h2, h3]
          _ = (Nat.choose (n + 1) i : ℕ) • (cW p hZ n * V (a ^ i * b ^ (n + 1 - i))) := by
                simp [nsmul_eq_mul]
                ring
  have hR : ∑ i ∈ Finset.range (n + 2),
        gammaVerschiebung p hZ i x * gammaVerschiebung p hZ (n + 1 - i) y =
      ∑ i ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) i : ℕ) • (cW p hZ n * V (a ^ i * b ^ (n + 1 - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm i hi
  rw [hL, hR]

lemma gammaVerschiebung_comp (m n : ℕ) (hm : 0 < m + 1) (x : verschiebungIdeal p A) :
    gammaVerschiebung p hZ (n + 1) ⟨gammaVerschiebung p hZ (m + 1) x,
        gammaVerschiebung_mem p hZ hm x⟩ =
      ((Nat.factorial ((m + 1) * (n + 1)) /
        (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) : ℕ) : WittVector p A) *
        gammaVerschiebung p hZ ((m + 1) * (n + 1)) x := by
  let a : WittVector p A := rep p x
  have hinner : rep p ⟨gammaVerschiebung p hZ (m + 1) x,
      gammaVerschiebung_mem p hZ hm x⟩ =
      a ^ (m + 1) * WittVector.frobenius (cW p hZ m) := by
    have hV : WittVector.verschiebung (a ^ (m + 1) * WittVector.frobenius (cW p hZ m)) =
        gammaVerschiebung p hZ (m + 1) x := by
      dsimp [a]
      rw [gammaVerschiebung]
      simp only [dite_eq_right (by omega : m + 1 ≠ 0)]
      rw [WittVector.verschiebung_mul_frobenius]
      rw [mul_comm]
      rw [show m + 1 - 1 = m by omega]
    exact rep_eq_of_verschiebung p
      ⟨gammaVerschiebung p hZ (m + 1) x, gammaVerschiebung_mem p hZ hm x⟩
      (a ^ (m + 1) * WittVector.frobenius (cW p hZ m)) hV
  have hdiv : Nat.factorial ((m + 1) * (n + 1)) /
      (Nat.factorial (n + 1) * Nat.factorial (m + 1) ^ (n + 1)) =
      Nat.uniformBell (n + 1) (m + 1) := by
    rw [factorial_pow n m]
    exact Nat.mul_div_right (Nat.uniformBell (n + 1) (m + 1))
      (mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) _))
  have hpow1 : (a ^ (m + 1)) ^ (n + 1) = a ^ ((m + 1) * (n + 1)) := by
    rw [pow_mul]
  conv_lhs =>
    rw [gammaVerschiebung]
  simp only [dite_eq_right (by omega : n + 1 ≠ 0)]
  conv_rhs =>
    rw [gammaVerschiebung]
  simp only [dite_eq_right (by exact Nat.mul_ne_zero (by omega : m + 1 ≠ 0) (by omega : n + 1 ≠ 0))]
  set V : WittVector p A →+ WittVector p A := WittVector.verschiebung (p := p) (R := A)
  rw [hinner]
  rw [mul_pow]
  rw [hpow1]
  rw [← map_pow (WittVector.frobenius (p := p) (R := A)) (cW p hZ m) (n + 1)]
  rw [WittVector.verschiebung_mul_frobenius]
  rw [show cW p hZ (n + 1 - 1) * (V (a ^ ((m + 1) * (n + 1))) * (cW p hZ m) ^ (n + 1)) =
      (cW p hZ (n + 1 - 1) * (cW p hZ m) ^ (n + 1)) * V (a ^ ((m + 1) * (n + 1))) by ring]
  rw [show n + 1 - 1 = n by omega]
  rw [coeff_comp_identity p hZ n m]
  rw [← hdiv]
  rw [mul_assoc]

/-- The canonical PD-structure on the verschiebung ideal (Lemma 3.9). -/
noncomputable def verschiebungIdealPD (A : Type*) [CommRing A]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : A)) :
    PDStructure (verschiebungIdeal p A) :=
  { gamma := gammaVerschiebung p hZ
    gamma_one := gammaVerschiebung_one p hZ
    gamma_zero := gammaVerschiebung_zero p hZ
    gamma_mem := gammaVerschiebung_mem p hZ
    homog := gammaVerschiebung_homog p hZ
    add := gammaVerschiebung_add p hZ
    mul := gammaVerschiebung_mul p hZ
    comp := gammaVerschiebung_comp p hZ }

end PDVerschiebung

/-- The function `αₚ(b) = (p-1)!·γₚ(b)`. -/
def alphaP {A : Type*} [CommRing A] {I : Ideal A} (γ : PDStructure I) (b : I) : A :=
  (Nat.factorial (p - 1) : A) * γ.gamma p b

/-- Corollary 3.10: `αₚ(Vξ) = p^{p-2}·V(ξᵖ)`. -/
theorem alphaP_verschiebung (A : Type*) [CommRing A]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : A))
    (ξ : WittVector p A) :
    alphaP p (verschiebungIdealPD p A hZ) ⟨WittVector.verschiebung ξ, by
        exact ⟨ξ, rfl⟩⟩ =
      (p ^ (p - 2) : ℕ) • WittVector.verschiebung (ξ ^ p) := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
  have hp1 : p ≠ 0 := Nat.Prime.ne_zero hp.out
  have hv1 : padicValNat p (Nat.factorial p) = 1 := by
    have hp1v : padicValNat p 1 = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.Prime.not_dvd_one hp.out)
    have h := padicValNat_factorial_mul (p := p) 1
    simpa [hp1v] using h
  have hv : vFact p (p - 1) = 1 := by
    unfold vFact
    rw [show (p - 1) + 1 = p by omega]
    exact hv1
  have hm : mfree p (p - 1) = Nat.factorial (p - 1) := by
    unfold mfree
    rw [hv]
    rw [show (p - 1) + 1 = p by omega]
    rw [show Nat.factorial p = p * Nat.factorial (p - 1) by
      rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]
      rw [show (p - 1 + 1) - 1 = p - 1 by omega]]
    rw [pow_one]
    exact Nat.mul_div_right (Nat.factorial (p - 1)) (Nat.Prime.pos hp.out)
  have hcoeff : (Nat.factorial (p - 1) : WittVector p A) * cW p hZ (p - 1) =
      (p ^ (p - 2) : ℕ) • (1 : WittVector p A) := by
    rw [cW]
    have hpow : p - 1 - vFact p (p - 1) = p - 2 := by
      rw [hv]
      omega
    rw [hpow]
    rw [mul_nsmul_eq]
    have hval : ↑(unitW p hZ (p - 1)) = (Nat.factorial (p - 1) : WittVector p A) := by
      rw [unitW_val, hm]
    have hcancel : (Nat.factorial (p - 1) : WittVector p A) *
        ↑((unitW p hZ (p - 1))⁻¹) = 1 := by
      rw [← hval]
      exact Units.mul_inv (unitW p hZ (p - 1))
    rw [hcancel]
  have hrep : rep p ⟨WittVector.verschiebung ξ, by exact ⟨ξ, rfl⟩⟩ = ξ := by
    exact rep_eq_of_verschiebung p ⟨WittVector.verschiebung ξ, by exact ⟨ξ, rfl⟩⟩ ξ (by rfl)
  unfold alphaP
  change (Nat.factorial (p - 1) : WittVector p A) *
      gammaVerschiebung p hZ p ⟨WittVector.verschiebung ξ, by exact ⟨ξ, rfl⟩⟩ =
    (p ^ (p - 2) : ℕ) • WittVector.verschiebung (ξ ^ p)
  rw [gammaVerschiebung]
  simp only [dite_eq_right hp1]
  rw [hrep]
  rw [← mul_assoc]
  rw [hcoeff]
  rw [nsmul_mul_eq]
  simp

end Verschiebung

/-! ## PD structure on the Verschiebung ideal of truncated Witt vectors

The image of `truncVerschiebung (n-1) : W_{n-1}(S) -> W_n(S)` is an ideal
of `W_n(S)`. We equip it with the same `cW`-coefficient PD structure as
`verschiebungIdealPD` on the full Witt vectors. -/

section TruncatedVerschiebungPD

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

/-- The Verschiebung ideal of `TruncatedWittVector p n S`: the image of
`verschiebungIdeal p S` under `WittVector.truncate n`. -/
noncomputable def truncVerschiebungIdeal (n : ℕ) (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) : Ideal (TruncatedWittVector p n S) :=
  Ideal.map (WittVector.truncate n) (verschiebungIdeal p S)

private lemma ideal_map_surjective_mem {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
    (x : S) (hx : x ∈ I.map f) :
    ∃ a ∈ I, f a = x := by
  refine Submodule.span_induction (p := fun z _ => ∃ a ∈ I, f a = z) ?_ ?_ ?_ ?_ hx
  · intro y ⟨a, ha, hfa⟩; exact ⟨a, ha, hfa⟩
  · exact ⟨0, I.zero_mem, map_zero f⟩
  · intro y z _ _ ⟨a, ha, hfa⟩ ⟨b, hb, hfb⟩
    exact ⟨a + b, I.add_mem ha hb, by simp [hfa, hfb, map_add]⟩
  · intro c y _ ⟨a, ha, hfa⟩
    obtain ⟨r, rfl⟩ := hf c
    exact ⟨r * a, I.smul_mem r ha, by simp [hfa, map_mul]⟩

/-- Every element of the truncated Verschiebung ideal comes from the full one. -/
lemma truncVerschiebungIdeal_mem {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    {x : TruncatedWittVector p n S} :
    x ∈ truncVerschiebungIdeal n hZ ↔
      ∃ a ∈ verschiebungIdeal p S, WittVector.truncate n a = x := by
  constructor
  · intro hx
    exact ideal_map_surjective_mem (WittVector.truncate n)
      (fun x => ⟨x.out, TruncatedWittVector.truncateFun_out x⟩)
      (verschiebungIdeal p S) x hx
  · intro ⟨a, ha, htx⟩
    subst htx
    exact Ideal.mem_map_of_mem (WittVector.truncate n) ha

/-- Representative: extract a Witt-vector pre-image from the full Verschiebung ideal. -/
noncomputable def truncRepWitt {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (x : truncVerschiebungIdeal n hZ) : WittVector p S :=
  (truncVerschiebungIdeal_mem.mp x.property).choose

lemma truncRepWitt_mem {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (x : truncVerschiebungIdeal n hZ) : truncRepWitt x ∈ verschiebungIdeal p S :=
  (truncVerschiebungIdeal_mem.mp x.property).choose_spec.1

lemma truncRepWitt_spec {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (x : truncVerschiebungIdeal n hZ) : WittVector.truncate n (truncRepWitt x) = x.val :=
  (truncVerschiebungIdeal_mem.mp x.property).choose_spec.2

/-- Representative lifted to verschiebungIdeal p S. -/
noncomputable def truncRep {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (x : truncVerschiebungIdeal n hZ) : verschiebungIdeal p S :=
  ⟨truncRepWitt x, truncRepWitt_mem x⟩

lemma truncRep_spec' {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (x : truncVerschiebungIdeal n hZ) : WittVector.truncate n (truncRep x).val = x.val :=
  truncRepWitt_spec x

/-- gamma_r(Va) = cW(r-1) * V(a^r) on the truncated Verschiebung ideal.
This is the truncation of the full `gammaVerschiebung`. -/
noncomputable def truncGammaVerschiebung {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}
    (r : ℕ) (x : truncVerschiebungIdeal n hZ) : TruncatedWittVector p n S :=
  WittVector.truncate n (gammaVerschiebung p hZ r (truncRep x))

end TruncatedVerschiebungPD

section TruncatedVerschiebungPDStructure

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
  {n : ℕ} {hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)}

/-- `(V x).coeff (k+1) = x.coeff k` determines `truncate n (V x)` from `truncate (n-1) x`. -/
private lemma verschiebung_truncate_eq_of_truncate_eq
    {x y : WittVector p S}
    (h : WittVector.truncate (n - 1) x = WittVector.truncate (n - 1) y) :
    WittVector.truncate n (WittVector.verschiebung x) =
    WittVector.truncate n (WittVector.verschiebung y) := by
  ext ⟨k, hk⟩
  simp only [WittVector.coeff_truncate]
  cases k with
  | zero => simp [WittVector.verschiebung_coeff_zero]
  | succ k =>
    simp only [WittVector.verschiebung_coeff_succ]
    have hk' : k < n - 1 := by omega
    have := congr_arg (fun z => TruncatedWittVector.coeff ⟨k, hk'⟩ z) h
    simp only [WittVector.coeff_truncate] at this
    exact this

/-- `truncate n (V a) = truncate n (V b)` determines `truncate (n-1) a = truncate (n-1) b`. -/
private lemma verschiebung_truncate_determines
    {a b : WittVector p S}
    (h : WittVector.truncate n (WittVector.verschiebung a) =
         WittVector.truncate n (WittVector.verschiebung b)) :
    WittVector.truncate (n - 1) a = WittVector.truncate (n - 1) b := by
  ext ⟨k, hk⟩
  simp only [WittVector.coeff_truncate]
  have hk1 : k + 1 < n := by omega
  have h' := TruncatedWittVector.ext_iff.mp h ⟨k + 1, hk1⟩
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at h'
  simp only [WittVector.verschiebung_coeff_succ] at h'
  exact h'

/-- `verschiebung_truncate_determines` for elements of `verschiebungIdeal`. -/
private lemma verschiebung_ideal_truncate_determines
    {a b : verschiebungIdeal p S}
    (h : WittVector.truncate n (a.val) = WittVector.truncate n (b.val)) :
    WittVector.truncate (n - 1) (rep p a) = WittVector.truncate (n - 1) (rep p b) := by
  apply verschiebung_truncate_determines
  show WittVector.truncate n (WittVector.verschiebung (rep p a)) =
       WittVector.truncate n (WittVector.verschiebung (rep p b))
  rw [verschiebung_rep, verschiebung_rep]
  exact h

/-- Truncated `gammaVerschiebung` is well-defined: independent of representative. -/
lemma gammaVerschiebung_truncate_eq
    {r : ℕ} {a b : verschiebungIdeal p S}
    (h : WittVector.truncate n (a.val) = WittVector.truncate n (b.val)) :
    WittVector.truncate n (gammaVerschiebung p hZ r a) =
    WittVector.truncate n (gammaVerschiebung p hZ r b) := by
  by_cases hr : r = 0
  · simp [gammaVerschiebung, hr]
  · unfold gammaVerschiebung
    simp only [dite_eq_right (by omega : r ≠ 0)]
    rw [map_mul, map_mul]
    congr 1
    apply verschiebung_truncate_eq_of_truncate_eq
    rw [map_pow, map_pow]
    congr 1
    exact verschiebung_ideal_truncate_determines h

/-- A verschiebung element mapping to `a • x` under truncate. -/
private lemma smul_preimage (a : TruncatedWittVector p n S) (x : truncVerschiebungIdeal n hZ) :
    a.out * (truncRep x).val ∈ verschiebungIdeal p S :=
  (verschiebungIdeal p S).smul_mem a.out (truncRepWitt_mem x)

/-- A sum preimage for `x + y`. -/
private lemma add_preimage (x y : truncVerschiebungIdeal n hZ) :
    (truncRep x).val + (truncRep y).val ∈ verschiebungIdeal p S :=
  (verschiebungIdeal p S).add_mem (truncRepWitt_mem x) (truncRepWitt_mem y)

/-- gamma_0 = 1 on the truncated Verschiebung ideal. -/
lemma truncGammaVerschiebung_zero (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung 0 x = 1 := by
  unfold truncGammaVerschiebung
  rw [gammaVerschiebung_zero]
  exact map_one (WittVector.truncate n)

/-- gamma_1 = identity on the truncated Verschiebung ideal. -/
lemma truncGammaVerschiebung_one (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung 1 x = ↑x := by
  unfold truncGammaVerschiebung
  rw [gammaVerschiebung_one]
  exact truncRep_spec' x

/-- gamma_n lives in the ideal. -/
lemma truncGammaVerschiebung_mem {r : ℕ} (hr : 0 < r)
    (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung r x ∈ truncVerschiebungIdeal n hZ := by
  unfold truncGammaVerschiebung
  exact Ideal.mem_map_of_mem (WittVector.truncate n)
    (gammaVerschiebung_mem p hZ hr (truncRep x))

/-- Homogeneity of gamma. -/
lemma truncGammaVerschiebung_homog (m : ℕ)
    (a : TruncatedWittVector p n S) (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung (m + 1) (a • x) =
      a ^ (m + 1) * truncGammaVerschiebung (m + 1) x := by
  unfold truncGammaVerschiebung
  have hax : WittVector.truncate n (truncRep (a • x) : verschiebungIdeal p S).val =
             WittVector.truncate n ((a.out • truncRep x : verschiebungIdeal p S).val) := by
    transitivity (a • x : truncVerschiebungIdeal n hZ).val
    · exact truncRep_spec' (a • x)
    · show (a • x).val = WittVector.truncate n (a.out * (truncRep x).val)
      rw [map_mul]
      show (a • x).val = WittVector.truncate n a.out * WittVector.truncate n (truncRep x).val
      rw [truncRep_spec']
      show (a • x).val = WittVector.truncate n a.out * x.val
      show a * x.val = WittVector.truncate n a.out * x.val
      congr 1
      exact (show WittVector.truncate n a.out = a from TruncatedWittVector.truncateFun_out a).symm
  rw [gammaVerschiebung_truncate_eq hax, gammaVerschiebung_homog, map_mul, map_pow]
  show (WittVector.truncate n a.out) ^ (m + 1) * _ = a ^ (m + 1) * _
  congr 1
  show (WittVector.truncate n a.out) ^ (m + 1) = a ^ (m + 1)
  congr 1
  exact show (WittVector.truncate n) a.out = a from TruncatedWittVector.truncateFun_out a

/-- Additivity of gamma. -/
lemma truncGammaVerschiebung_add (m : ℕ)
    (x y : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung (m + 1) (x + y) =
      ∑ i ∈ Finset.range (m + 2),
        truncGammaVerschiebung i x * truncGammaVerschiebung (m + 1 - i) y := by
  unfold truncGammaVerschiebung
  have hxy : WittVector.truncate n (truncRep (x + y) : verschiebungIdeal p S).val =
             WittVector.truncate n ((truncRep x + truncRep y : verschiebungIdeal p S).val) := by
    simp [truncRep_spec', map_add]
  rw [gammaVerschiebung_truncate_eq hxy, gammaVerschiebung_add, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]

/-- Multiplicativity of gamma. -/
lemma truncGammaVerschiebung_mul (m k : ℕ)
    (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung (m + 1) x * truncGammaVerschiebung (k + 1) x =
      (↑(Nat.choose (m + k + 2) (m + 1)) : TruncatedWittVector p n S) *
        truncGammaVerschiebung (m + k + 2) x := by
  unfold truncGammaVerschiebung
  rw [← map_mul, gammaVerschiebung_mul, map_mul]
  simp [map_natCast]

/-- Composition property of gamma. -/
lemma truncGammaVerschiebung_comp (m k : ℕ) (hm : 0 < m + 1)
    (x : truncVerschiebungIdeal n hZ) :
    truncGammaVerschiebung (k + 1)
      ⟨truncGammaVerschiebung (m + 1) x, truncGammaVerschiebung_mem hm x⟩ =
      (↑((Nat.factorial ((m + 1) * (k + 1)) /
        (Nat.factorial (k + 1) * Nat.factorial (m + 1) ^ (k + 1))) : ℕ) :
        TruncatedWittVector p n S) *
      truncGammaVerschiebung ((m + 1) * (k + 1)) x := by
  show WittVector.truncate n (gammaVerschiebung p hZ (k + 1)
      (truncRep ⟨truncGammaVerschiebung (m + 1) x, truncGammaVerschiebung_mem hm x⟩)) = _
  have hgamma_mem : gammaVerschiebung p hZ (m + 1) (truncRep x) ∈ verschiebungIdeal p S :=
    gammaVerschiebung_mem p hZ hm (truncRep x)
  -- Both sides are verschiebungIdeal p S elements with the same truncation.
  -- The RHS verschiebungIdeal wraps gammaVerschiebung of truncRep x.
  have hswap : WittVector.truncate n
      (truncRep ⟨truncGammaVerschiebung (m + 1) x,
        truncGammaVerschiebung_mem hm x⟩ : verschiebungIdeal p S).val =
      WittVector.truncate n
        (⟨gammaVerschiebung p hZ (m + 1) (truncRep x),
          hgamma_mem⟩ : verschiebungIdeal p S).val :=
    truncRep_spec' ⟨truncGammaVerschiebung (m + 1) x, truncGammaVerschiebung_mem hm x⟩
  rw [gammaVerschiebung_truncate_eq hswap, gammaVerschiebung_comp p hZ m k hm (truncRep x),
    map_mul, map_natCast]
  rfl

/-- The canonical PD-structure on the truncated Verschiebung ideal (Lemma 3.9
for truncated Witt vectors). -/
noncomputable def truncVerschiebungIdealPD (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    PDStructure (truncVerschiebungIdeal n hZ) where
  gamma := truncGammaVerschiebung
  gamma_zero := truncGammaVerschiebung_zero
  gamma_one := truncGammaVerschiebung_one
  gamma_mem := truncGammaVerschiebung_mem
  homog := truncGammaVerschiebung_homog
  add := truncGammaVerschiebung_add
  mul := truncGammaVerschiebung_mul
  comp := truncGammaVerschiebung_comp

end TruncatedVerschiebungPDStructure
