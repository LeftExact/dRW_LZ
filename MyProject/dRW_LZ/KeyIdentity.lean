import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FinCases
import MyProject.dRW_LZ.WittTail
import MyProject.dRW_LZ.WittTorsion

noncomputable section

open scoped BigOperators

namespace DRW

namespace FrobeniusPD

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector

/-! ## The key Witt-ring identity (4.4) — Step 1 of Proposition 4.11

The additivity of the Frobenius map `Fν` (Proposition 4.11) rests on the
key identity (4.4) of the notes:

`Σ_{i+j+k=p, i,j,k<p} (p-1)!/(i!j!k!)·[x]^i[y]^j(Vτ)^k + αₚ(Vτ) = τ`

where `τ` is defined by `[x+y] = [x]+[y]+Vτ`.  This section develops the
multinomial machinery (over three variables), proves the *multiplied*
identity (4.4p) — which holds in `𝕎 S` for every ring `S` — and then (4.4)
itself for `p`-torsion-free `S` by cancelling `p`
(`WittTorsion.eq_zero_of_p_nsmul_eq_zero`).  The general case (arbitrary
`ℤ_(p)`-algebra `S`) follows by functoriality from the universal ring
`ℤ_(p)[X,Y]` (see the notes' proof of (4.4)); see the status notes below.
-/

/-- The index set of the key identity: triples `(k₀,k₁,k₂)` with
`k₀+k₁+k₂ = p` and `k₀,k₁,k₂ < p`, packaged as functions `Fin 3 → ℕ`. -/
def keyTriples (p : ℕ) : Finset (Fin 3 → ℕ) :=
  (Finset.univ.piAntidiag p).filter (fun k => k 0 < p ∧ k 1 < p ∧ k 2 < p)

/-- The multinomial expansion of `(a+b+c)^n` over three variables. -/
lemma sum_pow_three {R : Type*} [CommSemiring R] (a b c : R) (n : ℕ) :
    (a + b + c) ^ n =
      ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag n,
        Nat.multinomial Finset.univ k * a ^ k 0 * b ^ k 1 * c ^ k 2 := by
  let f : Fin 3 → R := fun i => if i = 0 then a else if i = 1 then b else c
  have hsum : (∑ i : Fin 3, f i) = a + b + c := by
    simp [f, Fin.sum_univ_three]
  have h := Finset.sum_pow_eq_sum_piAntidiag (s := Finset.univ) (f := f) n
  calc
    (a + b + c) ^ n = (∑ i : Fin 3, f i) ^ n := by rw [hsum]
    _ = ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag n,
          Nat.multinomial Finset.univ k * ∏ i : Fin 3, f i ^ k i := h
    _ = ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag n,
          Nat.multinomial Finset.univ k * a ^ k 0 * b ^ k 1 * c ^ k 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [f, Fin.prod_univ_three]
        ring

/-- The multinomial coefficient on triples: `n!/(k₀!·k₁!·k₂!)`. -/
lemma multinomial_coeff (k : Fin 3 → ℕ) (n : ℕ) (hk : k 0 + k 1 + k 2 = n) :
    Nat.multinomial Finset.univ k =
      n.factorial / ((k 0).factorial * (k 1).factorial * (k 2).factorial) := by
  rw [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, hk]

/-- The multinomial coefficient as a product of binomial coefficients:
`n!/(k₀!k₁!k₂!) = C(n,k₀)·C(k₁+k₂,k₁)`. -/
lemma multinomial_choose (k : Fin 3 → ℕ) (n : ℕ) (hk : k 0 + k 1 + k 2 = n) :
    Nat.multinomial Finset.univ k = n.choose (k 0) * (k 1 + k 2).choose (k 1) := by
  rw [← show insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = Finset.univ from by decide]
  rw [Nat.multinomial_insert (a := (0 : Fin 3)) (s := ({1, 2} : Finset (Fin 3))) (by simp)]
  rw [Nat.multinomial_insert (a := (1 : Fin 3)) (s := ({2} : Finset (Fin 3))) (by simp)]
  rw [show ∑ i ∈ ({1, 2} : Finset (Fin 3)), k i = k 1 + k 2 from by simp]
  rw [show ∑ i ∈ ({2} : Finset (Fin 3)), k i = k 2 from by simp]
  rw [Nat.multinomial_singleton (2 : Fin 3) k]
  rw [show k 0 + (k 1 + k 2) = n from by omega]
  simp

/-- For `p` prime and `k₀,k₁,k₂ < p`, the multinomial coefficient
`p!/(k₀!k₁!k₂!)` is divisible by `p`; hence `(p-1)!/(k₀!k₁!k₂!)` is an
integer (the coefficient of (4.4)). -/
lemma prime_dvd_multinomial (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = p)
    (hk0 : k 0 < p) (hk1 : k 1 < p) (hk2 : k 2 < p) :
    p ∣ Nat.multinomial Finset.univ k := by
  have hrec := multinomial_choose k p hk
  by_cases h0 : k 0 = 0
  · have hk1ne : k 1 ≠ 0 := by
      intro h1
      have : k 2 = p := by omega
      omega
    rw [hrec]
    have hdvd : p ∣ p.choose (k 1) := Nat.Prime.dvd_choose_self hp.out hk1ne hk1
    have h01 : k 1 + k 2 = p := by omega
    rw [h01]
    rw [show p.choose (k 0) = 1 from by rw [h0]; simp]
    simpa using hdvd
  · have hdvd : p ∣ p.choose (k 0) := Nat.Prime.dvd_choose_self hp.out h0 hk0
    rw [hrec]
    exact dvd_mul_of_dvd_left hdvd _

/-- The coefficient `(p-1)!/(k₀!k₁!k₂!)` of the key identity (4.4), computed
as `multinomial/p` (exact by `prime_dvd_multinomial`). -/
def keyCoeff (p : ℕ) (k : Fin 3 → ℕ) : ℕ := Nat.multinomial Finset.univ k / p

/-- The boundary elements `(n,0,0)`, `(0,n,0)`, `(0,0,n)` of the antidiagonal. -/
def e0 (n : ℕ) : Fin 3 → ℕ := fun i => if i = 0 then n else 0
def e1 (n : ℕ) : Fin 3 → ℕ := fun i => if i = 1 then n else 0
def e2 (n : ℕ) : Fin 3 → ℕ := fun i => if i = 2 then n else 0

lemma multinomial_e0 (n : ℕ) : Nat.multinomial Finset.univ (e0 n) = 1 := by
  rw [multinomial_coeff (e0 n) n]
  · rw [show (e0 n) 0 = n by simp [e0]]
    rw [show (e0 n) 1 = 0 by simp [e0]]
    rw [show (e0 n) 2 = 0 by simp [e0]]
    simp only [Nat.factorial_zero, one_mul, mul_one]
    exact Nat.div_self (Nat.factorial_pos n)
  · simp [e0]

lemma multinomial_e1 (n : ℕ) : Nat.multinomial Finset.univ (e1 n) = 1 := by
  rw [multinomial_coeff (e1 n) n]
  · rw [show (e1 n) 0 = 0 by simp [e1]]
    rw [show (e1 n) 1 = n by simp [e1]]
    rw [show (e1 n) 2 = 0 by simp [e1]]
    simp only [Nat.factorial_zero, Nat.factorial_one, one_mul, mul_one]
    exact Nat.div_self (Nat.factorial_pos n)
  · simp [e1]

lemma multinomial_e2 (n : ℕ) : Nat.multinomial Finset.univ (e2 n) = 1 := by
  rw [multinomial_coeff (e2 n) n]
  · rw [show (e2 n) 0 = 0 by simp [e2]]
    rw [show (e2 n) 1 = 0 by simp [e2]]
    rw [show (e2 n) 2 = n by simp [e2]]
    simp only [Nat.factorial_zero, one_mul, mul_one]
    exact Nat.div_self (Nat.factorial_pos n)
  · simp [e2]

lemma e0_ne_e1 {n : ℕ} (hn : 0 < n) : e0 n ≠ e1 n := by
  intro h
  have h0 : n = 0 := by simpa [e0, e1] using congr_fun h (0 : Fin 3)
  exact (ne_of_gt hn) h0

lemma e0_ne_e2 {n : ℕ} (hn : 0 < n) : e0 n ≠ e2 n := by
  intro h
  have h0 : n = 0 := by simpa [e0, e2] using congr_fun h (0 : Fin 3)
  exact (ne_of_gt hn) h0

lemma e1_ne_e2 {n : ℕ} (hn : 0 < n) : e1 n ≠ e2 n := by
  intro h
  have h0 : n = 0 := by simpa [e1, e2] using congr_fun h (1 : Fin 3)
  exact (ne_of_gt hn) h0

/-- The antidiagonal splits into the `k₀,k₁,k₂ < n` part and the three
boundary elements. -/
lemma piAntidiag_eq_union (n : ℕ) :
    (Finset.univ : Finset (Fin 3)).piAntidiag n =
      keyTriples n ∪ ({e0 n, e1 n, e2 n} : Finset (Fin 3 → ℕ)) := by
  ext k
  rw [Finset.mem_union]
  constructor
  · intro hk
    rw [Finset.mem_piAntidiag] at hk
    have hsum : k 0 + k 1 + k 2 = n := by
      simpa [Fin.sum_univ_three] using hk.1
    by_cases hlt : k 0 < n ∧ k 1 < n ∧ k 2 < n
    · left
      simp [keyTriples, hlt, hsum, Fin.sum_univ_three]
    · right
      by_cases h0 : k 0 < n
      · by_cases h1 : k 1 < n
        · have h2not : ¬ k 2 < n := by
            intro h2
            exact hlt ⟨h0, h1, h2⟩
          have hk2eq : k 2 = n := by omega
          have hk00 : k 0 = 0 := by omega
          have hk10 : k 1 = 0 := by omega
          have hke : k = e2 n := by
            funext i
            fin_cases i
            · simp [e2, hk00]
            · simp [e2, hk10]
            · simp [e2, hk2eq]
          simp [hke]
        · have h1ge : n ≤ k 1 := le_of_not_gt h1
          have hk1eq : k 1 = n := by omega
          have hk00 : k 0 = 0 := by omega
          have hk20 : k 2 = 0 := by omega
          have hke : k = e1 n := by
            funext i
            fin_cases i
            · simp [e1, hk00]
            · simp [e1, hk1eq]
            · simp [e1, hk20]
          simp [hke]
      · have h0ge : n ≤ k 0 := le_of_not_gt h0
        have hk0eq : k 0 = n := by omega
        have hk10 : k 1 = 0 := by omega
        have hk20 : k 2 = 0 := by omega
        have hke : k = e0 n := by
          funext i
          fin_cases i
          · simp [e0, hk0eq]
          · simp [e0, hk10]
          · simp [e0, hk20]
        simp [hke]
  · intro hk
    rw [Finset.mem_piAntidiag]
    rcases hk with hk | hk
    · have hmem : k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag n :=
        (Finset.mem_filter.mp hk).1
      exact (Finset.mem_piAntidiag.mp hmem)
    · simp at hk
      rcases hk with hk | hk | hk
      · subst k
        simp [e0, Fin.sum_univ_three]
      · subst k
        simp [e1, Fin.sum_univ_three]
      · subst k
        simp [e2, Fin.sum_univ_three]

/-- The multinomial expansion with the boundary terms separated off
(`n ≥ 1`): `(a+b+c)^n = Σ_{k₀,k₁,k₂<n} (...) + a^n + b^n + c^n`. -/
lemma sum_pow_three_split {R : Type*} [CommSemiring R] (a b c : R) (n : ℕ) (hn : 0 < n) :
    (a + b + c) ^ n =
      (∑ k ∈ keyTriples n,
          Nat.multinomial Finset.univ k * a ^ k 0 * b ^ k 1 * c ^ k 2) +
        a ^ n + b ^ n + c ^ n := by
  have h := sum_pow_three a b c n
  rw [piAntidiag_eq_union n] at h
  have hdisj : Disjoint (keyTriples n)
      ({e0 n, e1 n, e2 n} : Finset (Fin 3 → ℕ)) := by
    rw [Finset.disjoint_left]
    intro k hk hkb
    have hk0lt : k 0 < n := (Finset.mem_filter.mp hk).2.1
    simp at hkb
    rcases hkb with hke0 | hke1 | hke2
    · have : k 0 = n := by rw [hke0]; simp [e0]
      omega
    · have : k 1 = n := by rw [hke1]; simp [e1]
      have hk1lt : k 1 < n := (Finset.mem_filter.mp hk).2.2.1
      omega
    · have : k 2 = n := by rw [hke2]; simp [e2]
      have hk2lt : k 2 < n := (Finset.mem_filter.mp hk).2.2.2
      omega
  rw [Finset.sum_union hdisj] at h
  have hbound :
      (∑ k ∈ ({e0 n, e1 n, e2 n} : Finset (Fin 3 → ℕ)),
          Nat.multinomial Finset.univ k * a ^ k 0 * b ^ k 1 * c ^ k 2) =
        a ^ n + b ^ n + c ^ n := by
    rw [show ({e0 n, e1 n, e2 n} : Finset (Fin 3 → ℕ)) =
        insert (e0 n) (insert (e1 n) ({e2 n} : Finset (Fin 3 → ℕ))) from rfl]
    rw [Finset.sum_insert (by simp [e0_ne_e1 hn, e0_ne_e2 hn])]
    rw [Finset.sum_insert (by simp [e1_ne_e2 hn])]
    rw [Finset.sum_singleton]
    rw [multinomial_e0 n, multinomial_e1 n, multinomial_e2 n]
    simp [e0, e1, e2, pow_zero, add_assoc]
  rw [hbound] at h
  simpa [add_assoc] using h

/-- **The multiplied key identity (4.4p)** — for every ring `S`, with
`[x+y] = [x]+[y]+Vτ`:

`Σ_{i+j+k=p, i,j,k<p} (p!/(i!j!k!))·[x]^i[y]^j(Vτ)^k + (Vτ)^p = p·τ`.

This is the identity obtained from the multinomial theorem and the
Frobenius computation (`F[z] = [z]^p`, `FV = p`); it holds without any
torsion hypothesis. -/
theorem keyIdentity_mul {S : Type*} [CommRing S]
    (x y : S) (τ : WittVector p S)
    (hxy : teichmuller p (x + y) = teichmuller p x + teichmuller p y + verschiebung τ) :
    (∑ k ∈ keyTriples p,
        (Nat.multinomial Finset.univ k : WittVector p S) *
          (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2) +
        (verschiebung τ) ^ p = p • τ := by
  let tx := teichmuller p x
  let ty := teichmuller p y
  let vt := verschiebung τ
  let txy := teichmuller p (x + y)
  have hxy' : txy = tx + ty + vt := by
    simp [txy, tx, ty, vt, hxy]
  have hF : frobenius txy = tx ^ p + ty ^ p + p • τ := by
    rw [hxy']
    rw [map_add, map_add]
    rw [frobenius_teichmuller p x, frobenius_teichmuller p y]
    rw [frobenius_verschiebung]
    simpa [tx, ty, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have htp : txy ^ p = frobenius txy := by
    rw [show txy = teichmuller p (x + y) by rfl]
    rw [frobenius_teichmuller p (x + y)]
  calc
    (∑ k ∈ keyTriples p,
        (Nat.multinomial Finset.univ k : WittVector p S) *
          tx ^ k 0 * ty ^ k 1 * vt ^ k 2) + vt ^ p
        = (tx + ty + vt) ^ p - tx ^ p - ty ^ p := by
            rw [sum_pow_three_split tx ty vt p (Nat.Prime.pos hp.out)]
            abel
    _ = txy ^ p - tx ^ p - ty ^ p := by rw [hxy']
    _ = p • τ := by
            rw [htp, hF]
            abel

/-- The `p`-torsion-free case of the key identity: if multiplication by `p`
is injective on `S`, then (4.4) holds in `𝕎 S`. -/
theorem keyIdentity_of_torsionFree {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (hfree : ∀ x : S, p • x = 0 → x = 0)
    (x y : S) (τ : WittVector p S)
    (hxy : teichmuller p (x + y) = teichmuller p x + teichmuller p y + verschiebung τ) :
    (∑ k ∈ keyTriples p,
        (keyCoeff p k : WittVector p S) *
          (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2) +
      alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ = τ := by
  have hpinj : ∀ w : WittVector p S, p • w = 0 → w = 0 :=
    WittTorsion.eq_zero_of_p_nsmul_eq_zero (p := p) (R := S) hfree
  rw [← sub_eq_zero]
  apply hpinj
  rw [nsmul_sub]
  have hpL :
      p • ((∑ k ∈ keyTriples p,
              (keyCoeff p k : WittVector p S) *
                (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2) +
          alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩) = p • τ := by
    have hmul := keyIdentity_mul p x y τ hxy
    have hscalar : ∀ k ∈ keyTriples p,
        p • ((keyCoeff p k : WittVector p S) *
              (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2) =
          (Nat.multinomial Finset.univ k : WittVector p S) *
            (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2 := by
      intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hsum' : (∑ i : Fin 3, k i) = p := (Finset.mem_piAntidiag.mp hkf.1).1
      have hsum : k 0 + k 1 + k 2 = p := by
        simpa [Fin.sum_univ_three] using hsum'
      have hdvd : p ∣ Nat.multinomial Finset.univ k :=
        prime_dvd_multinomial p k hsum hkf.2.1 hkf.2.2.1 hkf.2.2.2
      rw [keyCoeff, nsmul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      rw [← Nat.cast_mul]
      rw [Nat.mul_div_cancel' hdvd]
    have hpa : p • alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ =
        (verschiebung τ) ^ p := by
      have hp1 : 0 < p := Nat.Prime.pos hp.out
      unfold alphaP
      rw [nsmul_eq_mul]
      rw [← mul_assoc]
      rw [← Nat.cast_mul]
      have hfac : p * Nat.factorial (p - 1) = Nat.factorial p := by
        have h := Nat.factorial_succ (p - 1)
        rw [show p - 1 + 1 = p by omega] at h
        rw [h]
      rw [hfac]
      simpa [show p - 1 + 1 = p by omega] using
        PDStructure.factorial_mul_gamma (verschiebungIdealPD p S hZ) (p - 1)
          ⟨verschiebung τ, ⟨τ, rfl⟩⟩
    rw [nsmul_add, ← Finset.sum_nsmul]
    rw [Finset.sum_congr rfl (by intro k hk; exact hscalar k hk)]
    rw [hpa]
    exact hmul
  rw [hpL]
  simp

/-! ## The functoriality reduction: (4.4) for arbitrary ℤ_(p)-algebras

The notes prove (4.4) for an arbitrary ℤ_(p)-algebra `S` by replacing `S`
with the universal ring `S₀ = ℤ_(p)[X,Y]` (mapping `X ↦ x`, `Y ↦ y`): in
`𝕎 S₀` the factor `p` can be cancelled (`S₀` is `p`-torsion-free), and the
evaluation hom `φ : S₀ → S` transports the identity back to `S` via
`WittVector.map φ`.  This is necessary because `S` itself may have
`p`-torsion (e.g. `S = 𝔽_p` is a ℤ_(p)-algebra).

We take `ℤ_(p) = Localization.AtPrime (span {p})`, `S₀ = MvPolynomial (Fin 2) ℤ_(p)`,
and build the ℤ_(p)-algebra structure on `S` from `hZ` by the localization
universal property (`IsLocalization.lift`).  The `αₚ` term is transported
using Corollary 3.10 (`alphaP_verschiebung`), which gives the closed form
`αₚ(Va) = p^{p-2}·V(a^p)` and so avoids commuting the map with the
canonical PD-structure. -/

/-- `(p)` is a prime ideal of ℤ for `p` prime. -/
instance spanPPrime {p : ℕ} [Fact p.Prime] :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime := by
  have hp : p.Prime := Fact.out
  rw [Ideal.span_singleton_prime (show (p : ℤ) ≠ 0 from by exact_mod_cast hp.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hp

/-- ℤ_(p): the localization of ℤ at the prime ideal `(p)`. -/
abbrev ZLoc (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))

/-- The localization map ℤ → ℤ_(p) is injective: every element of the
`primeCompl` of `(p)` is a non-zero-divisor of ℤ. -/
lemma zloc_algebraMap_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ (ZLoc p)) := by
  rw [IsLocalization.injective_iff_isRegular (R := ℤ)
    (M := (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl) (S := ZLoc p)]
  intro c
  have hc : (c : ℤ) ≠ 0 := by
    intro hz
    exact c.2 (by
      simpa [hz] using (Ideal.zero_mem (Ideal.span ({(p : ℤ)} : Set ℤ)) :
        (0 : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ)))
  exact IsRegular.of_ne_zero' hc

/-- `(p : ℤ_(p)) ≠ 0`. -/
lemma zloc_p_ne_zero (p : ℕ) [Fact p.Prime] : (p : ZLoc p) ≠ 0 := by
  have hinj := zloc_algebraMap_injective p
  intro h
  have hz : (p : ℤ) = 0 := by
    apply hinj
    simpa using h
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hz)

/-- Every integer coprime to `p` is a unit of ℤ_(p) — the ℤ_(p)-algebra
condition for the localization. -/
lemma zloc_coprime_isUnit (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : Nat.Coprime p n) :
    IsUnit (n : ZLoc p) := by
  have hnotin : (n : ℤ) ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl := by
    change (n : ℤ) ∉ Ideal.span ({(p : ℤ)} : Set ℤ)
    rw [Ideal.mem_span_singleton]
    intro hdiv
    have hnn : p ∣ n := by exact_mod_cast (hdiv : (p : ℤ) ∣ (n : ℤ))
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hn hnn
  simpa using (IsLocalization.map_units (R := ℤ)
    (M := (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl) (S := ZLoc p) ⟨(n : ℤ), hnotin⟩)

/-- The universal ring ℤ_(p)[X,Y] of the functoriality reduction. -/
abbrev ZLocPoly (p : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial (Fin 2) (ZLoc p)

/-- ℤ_(p)[X,Y] is `p`-torsion-free. -/
lemma zlocPoly_p_nsmul_eq_zero (p : ℕ) [Fact p.Prime] (z : ZLocPoly p)
    (hz : p • z = 0) : z = 0 := by
  have hz' : (p : ZLocPoly p) * z = 0 := by simpa [nsmul_eq_mul] using hz
  have hpz : (p : ZLocPoly p) ≠ 0 := by
    intro h
    have h0 : (p : ZLoc p) = 0 := by
      simpa using (congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (0 : ZLoc p))) h)
    exact zloc_p_ne_zero p h0
  exact (mul_eq_zero.mp hz').resolve_left hpz

/-- The ℤ_(p)-algebra condition for ℤ_(p)[X,Y]. -/
lemma zlocPoly_coprime_isUnit (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : Nat.Coprime p n) :
    IsUnit (n : ZLocPoly p) := by
  have hu : IsUnit (n : ZLoc p) := zloc_coprime_isUnit p n hn
  simpa using (IsUnit.map (algebraMap (ZLoc p) (ZLocPoly p)) hu)

/-- The ℤ_(p)-algebra structure on `S` induced by `hZ` (the localization
universal property). -/
noncomputable def zlocAlg (S : Type*) [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) : ZLoc p →+* S :=
  IsLocalization.lift (R := ℤ) (M := (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl)
    (S := ZLoc p) (P := S) (g := Int.castRingHom S) (by
      intro x
      rcases x with ⟨a, ha⟩
      have hnd : ¬ (p : ℤ) ∣ a := by
        intro hd
        exact ha (Ideal.mem_span_singleton.mpr hd)
      cases a with
      | ofNat n =>
          have hn : Nat.Coprime p n :=
            (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr (by
              intro hdn
              exact hnd (Int.natCast_dvd_natCast.mpr hdn))
          simpa using hZ n hn
      | negSucc m =>
          have hnd' : ¬ (p : ℤ) ∣ (m + 1 : ℤ) := by
            intro hd
            exact hnd (by simpa [Int.negSucc_eq] using (Int.dvd_neg.mpr hd))
          have hn : Nat.Coprime p (m + 1) :=
            (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr (by
              intro hdn
              exact hnd' (Int.natCast_dvd_natCast.mpr hdn))
          have hu : IsUnit ((m + 1 : ℕ) : S) := hZ (m + 1) hn
          have hneg : IsUnit (-((m + 1 : ℕ) : S)) := IsUnit.neg hu
          simpa [Int.cast_negSucc] using hneg)

/-- The universal `τ₀ ∈ 𝕎(ℤ_(p)[X,Y])` with
`[X+Y] = [X] + [Y] + Vτ₀`. -/
noncomputable def univTau (p : ℕ) [Fact p.Prime] : WittVector p (ZLocPoly p) :=
  wittTail p (teichmuller p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) -
    teichmuller p (MvPolynomial.X (0 : Fin 2)) - teichmuller p (MvPolynomial.X 1))

/-- The defining equation of `τ₀`: `[X+Y] = [X]+[Y]+Vτ₀` in
`𝕎(ℤ_(p)[X,Y])`. -/
lemma univTau_spec (p : ℕ) [Fact p.Prime] :
    teichmuller p (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) =
      teichmuller p (MvPolynomial.X (0 : Fin 2)) +
        teichmuller p (MvPolynomial.X 1) + verschiebung (univTau p) := by
  let X : ZLocPoly p := MvPolynomial.X (0 : Fin 2)
  let Y : ZLocPoly p := MvPolynomial.X 1
  let ξ : WittVector p (ZLocPoly p) :=
    teichmuller p (X + Y) - teichmuller p X - teichmuller p Y
  have hdec := witt_decomposition p ξ
  have hc0 : ξ.coeff 0 = 0 := by
    unfold ξ
    rw [← DRW.WittTorsion.ghostComponent_zero (p := p) (R := ZLocPoly p)]
    rw [map_sub, map_sub]
    simp [teichmuller_coeff_zero]
  have hmain : ξ = verschiebung (wittTail p ξ) := by
    rw [hdec, hc0]
    simp
  have hvt : verschiebung (univTau p) = ξ := by
    simpa [univTau, ξ] using hmain.symm
  rw [hvt]
  dsimp [ξ]
  abel

/-- The universal key identity (4.4) in `𝕎(ℤ_(p)[X,Y])` — the torsion-free
case, applied to the universal pair `(X, Y, τ₀)`. -/
lemma univKeyIdentity (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ keyTriples p,
        (keyCoeff p k : WittVector p (ZLocPoly p)) *
          (teichmuller p (MvPolynomial.X (0 : Fin 2))) ^ k 0 *
          (teichmuller p (MvPolynomial.X 1)) ^ k 1 * (verschiebung (univTau p)) ^ k 2) +
      alphaP p (verschiebungIdealPD p (ZLocPoly p) (zlocPoly_coprime_isUnit p))
        ⟨verschiebung (univTau p), ⟨univTau p, rfl⟩⟩ = univTau p := by
  exact keyIdentity_of_torsionFree p (zlocPoly_coprime_isUnit p) (zlocPoly_p_nsmul_eq_zero p)
    (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) (univTau p) (univTau_spec p)

/-- **The key identity (4.4)** for an arbitrary ℤ_(p)-algebra `S`, with
`[x+y] = [x]+[y]+Vτ`:

`Σ_{i+j+k=p, i,j,k<p} (p-1)!/(i!j!k!)·[x]^i[y]^j(Vτ)^k + αₚ(Vτ) = τ`.

The coefficients `(p-1)!/(i!j!k!)` are `keyCoeff p k` (integers by
`prime_dvd_multinomial`).  Proved by functoriality from the universal ring
`ℤ_(p)[X,Y]` (see the section notes). -/
theorem keyIdentity {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (x y : S) (τ : WittVector p S)
    (hxy : teichmuller p (x + y) = teichmuller p x + teichmuller p y + verschiebung τ) :
    (∑ k ∈ keyTriples p,
        (keyCoeff p k : WittVector p S) *
          (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2) +
      alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ = τ := by
  let φ : ZLocPoly p →+* S := MvPolynomial.eval₂Hom (zlocAlg p S hZ) ![x, y]
  let X : ZLocPoly p := MvPolynomial.X (0 : Fin 2)
  let Y : ZLocPoly p := MvPolynomial.X 1
  let τ₀ : WittVector p (ZLocPoly p) := univTau p
  have hφX : φ X = x := by simp [φ, X]
  have hφY : φ Y = y := by simp [φ, Y]
  have hmapτ : WittVector.map φ τ₀ = τ := by
    apply WittVector.verschiebung_injective p S
    rw [← WittVector.map_verschiebung]
    have hv : WittVector.map φ (verschiebung τ₀) = verschiebung τ := by
      have hu := univTau_spec p
      have hξ : verschiebung τ₀ = teichmuller p (X + Y) - teichmuller p X - teichmuller p Y := by
        dsimp [τ₀]
        rw [hu]
        dsimp [X, Y]
        abel
      rw [hξ]
      rw [map_sub, map_sub]
      rw [WittVector.map_teichmuller, WittVector.map_teichmuller, WittVector.map_teichmuller]
      rw [map_add]
      rw [hφX, hφY]
      -- goal: [x+y] - [x] - [y] = Vτ  — from hxy by abel
      rw [hxy]
      abel
    exact hv
  have hmap := congrArg (WittVector.map φ) (univKeyIdentity p)
  -- hmap : map φ (∑ ... + alphaP) = map φ τ₀
  rw [map_add] at hmap
  rw [map_sum] at hmap
  -- simplify each summand
  have hterm : ∀ k ∈ keyTriples p,
      WittVector.map φ ((keyCoeff p k : WittVector p (ZLocPoly p)) *
          (teichmuller p X) ^ k 0 * (teichmuller p Y) ^ k 1 * (verschiebung τ₀) ^ k 2) =
        (keyCoeff p k : WittVector p S) *
          (teichmuller p x) ^ k 0 * (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2 := by
    intro k hk
    rw [map_mul, map_mul, map_mul]
    rw [map_natCast]
    rw [map_pow, map_pow, map_pow]
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller]
    rw [hφX, hφY]
    rw [WittVector.map_verschiebung]
    rw [hmapτ]
  -- the alpha_p term
  have halpha :
      WittVector.map φ (alphaP p (verschiebungIdealPD p (ZLocPoly p) (zlocPoly_coprime_isUnit p))
          ⟨verschiebung τ₀, ⟨τ₀, rfl⟩⟩) =
        alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ := by
    -- both sides via alphaP_verschiebung (Cor 3.10)
    rw [alphaP_verschiebung p (ZLocPoly p) (zlocPoly_coprime_isUnit p) τ₀]
    rw [alphaP_verschiebung p S hZ τ]
    rw [map_nsmul]
    rw [WittVector.map_verschiebung]
    rw [map_pow]
    rw [hmapτ]
  -- assemble
  rw [Finset.sum_congr rfl hterm] at hmap
  rw [halpha] at hmap
  -- hmap : (∑ k, (keyCoeff : W S)·...) + alphaP_S = map φ τ₀
  rw [hmapτ] at hmap
  exact hmap

end FrobeniusPD

end DRW
