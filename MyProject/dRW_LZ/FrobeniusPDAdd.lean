import MyProject.dRW_LZ.KeyIdentity
import MyProject.dRW_LZ.WittTail

noncomputable section

open scoped BigOperators

namespace DRW

namespace FrobeniusPD

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector MvPolynomial

/-! # Step 2 of Proposition 4.11: additivity of `Fν`

This file completes Proposition 4.11 of the notes: applying the
PD-derivation `ν` to the key Witt-ring identity (4.4) (proved in
`KeyIdentity.lean`) and reindexing the multinomial sums proves (4.3),
which is exactly additivity of `Fν`.  It also records the statements of
Proposition 4.11 (the full PD-derivation structure) and Corollary 4.12
(the Frobenius on PD-differentials) with their precise status.
-/

/-! ## Index reindexing on the triple `(i, j, k)` -/

/-- `shift i k` increments the `i`-th coordinate of the triple `k`. -/
def shift (i : Fin 3) (k : Fin 3 → ℕ) : Fin 3 → ℕ := fun j => if j = i then k j + 1 else k j

/-- `unshift i k` decrements the `i`-th coordinate of the triple `k`. -/
def unshift (i : Fin 3) (k : Fin 3 → ℕ) : Fin 3 → ℕ := fun j => if j = i then k j - 1 else k j

/-- The substitution `i - 1 ↦ i` converts the constraint `i + j + k = p`
(with `1 ≤ i < p`) into `i + j + k = p - 1`: the multinomial coefficient
`p!/(i!j!k!)` satisfies `i · p!/(i!j!k!) = p · (p-1)!/((i-1)!j!k!)`. -/
lemma mult_unshift_mul (k : Fin 3 → ℕ) (hk : k ∈ keyTriples p) (hki : 1 ≤ k i) :
    Nat.multinomial Finset.univ k * k i = p * Nat.multinomial Finset.univ (unshift i k) := by
  have hsum : k 0 + k 1 + k 2 = p := by
    have h := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hk).1).1
    simpa [Fin.sum_univ_three] using h
  fin_cases i
  · change 1 ≤ k (0 : Fin 3) at hki
    change Nat.multinomial Finset.univ k * k (0 : Fin 3) =
        p * Nat.multinomial Finset.univ (unshift (0 : Fin 3) k)
    have hsumu : (unshift (0 : Fin 3) k) 0 + (unshift (0 : Fin 3) k) 1 +
        (unshift (0 : Fin 3) k) 2 = p - 1 := by
      simp [unshift]
      omega
    rw [multinomial_choose k p hsum, multinomial_choose (unshift (0 : Fin 3) k) (p - 1) hsumu]
    simp [unshift]
    have hbase : (p : ℕ).choose (k 0) * k 0 = p * (p - 1).choose (k 0 - 1) := by
      have hk0n : 1 ≤ k (0 : Fin 3) := hki
      have hp1 : 1 ≤ p := by omega
      simpa [Nat.sub_add_cancel hk0n, Nat.sub_add_cancel hp1, Nat.mul_comm]
        using (Nat.add_one_mul_choose_eq (p - 1) (k 0 - 1)).symm
    nlinarith
  · change 1 ≤ k (1 : Fin 3) at hki
    change Nat.multinomial Finset.univ k * k (1 : Fin 3) =
        p * Nat.multinomial Finset.univ (unshift (1 : Fin 3) k)
    have hsumu : (unshift (1 : Fin 3) k) 0 + (unshift (1 : Fin 3) k) 1 +
        (unshift (1 : Fin 3) k) 2 = p - 1 := by
      simp [unshift]
      omega
    rw [multinomial_choose k p hsum, multinomial_choose (unshift (1 : Fin 3) k) (p - 1) hsumu]
    simp [unshift]
    have hsym1 : (k 1 + k 2).choose (k 1) * k 1 =
        (k 1 + k 2) * (k 1 + k 2 - 1).choose (k 1 - 1) := by
      have hk1n : 1 ≤ k 1 := hki
      have hsum1n : 1 ≤ k 1 + k 2 := by omega
      simpa [Nat.sub_add_cancel hk1n, Nat.sub_add_cancel hsum1n, Nat.mul_comm]
        using (Nat.add_one_mul_choose_eq (k 1 + k 2 - 1) (k 1 - 1)).symm
    have hbase : (p : ℕ).choose (k 0) * (k 1 + k 2) = p * (p - 1).choose (k 0) := by
      have hm := Nat.choose_mul (n := p) (k := k 1 + k 2) (s := 1) (by omega)
      have hk1k2 : k 1 + k 2 = p - k 0 := by omega
      rw [hk1k2] at hm
      have hs1 : (p : ℕ).choose (p - k 0) = (p : ℕ).choose (k 0) := by
        rw [Nat.choose_symm (by omega)]
      have hs2 : (p - 1).choose (p - k 0 - 1) = (p - 1).choose (k 0) := by
        rw [show p - k 0 - 1 = (p - 1) - k 0 by omega]
        rw [Nat.choose_symm (by omega : k 0 ≤ p - 1)]
      rw [hs1, hs2] at hm
      simpa [hk1k2, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
    have hsub : k 1 - 1 + k 2 = k 1 + k 2 - 1 := by omega
    rw [hsub]
    nlinarith [hsym1, hbase]
  · change 1 ≤ k (2 : Fin 3) at hki
    change Nat.multinomial Finset.univ k * k (2 : Fin 3) =
        p * Nat.multinomial Finset.univ (unshift (2 : Fin 3) k)
    have hsumu : (unshift (2 : Fin 3) k) 0 + (unshift (2 : Fin 3) k) 1 +
        (unshift (2 : Fin 3) k) 2 = p - 1 := by
      simp [unshift]
      omega
    rw [multinomial_choose k p hsum, multinomial_choose (unshift (2 : Fin 3) k) (p - 1) hsumu]
    simp [unshift]
    have hsym2 : (k 1 + k 2).choose (k 2) * k 2 =
        (k 1 + k 2) * (k 1 + k 2 - 1).choose (k 2 - 1) := by
      have hk2n : 1 ≤ k 2 := hki
      have hsum1n : 1 ≤ k 1 + k 2 := by omega
      simpa [Nat.sub_add_cancel hk2n, Nat.sub_add_cancel hsum1n, Nat.mul_comm]
        using (Nat.add_one_mul_choose_eq (k 1 + k 2 - 1) (k 2 - 1)).symm
    have hcsym : (k 1 + k 2).choose (k 1) = (k 1 + k 2).choose (k 2) := by
      exact Nat.choose_symm_of_eq_add (by omega : k 1 + k 2 = k 1 + k 2)
    have hbase : (p : ℕ).choose (k 0) * (k 1 + k 2) = p * (p - 1).choose (k 0) := by
      have hm := Nat.choose_mul (n := p) (k := k 1 + k 2) (s := 1) (by omega)
      have hk1k2 : k 1 + k 2 = p - k 0 := by omega
      rw [hk1k2] at hm
      have hs1 : (p : ℕ).choose (p - k 0) = (p : ℕ).choose (k 0) := by
        rw [Nat.choose_symm (by omega)]
      have hs2 : (p - 1).choose (p - k 0 - 1) = (p - 1).choose (k 0) := by
        rw [show p - k 0 - 1 = (p - 1) - k 0 by omega]
        rw [Nat.choose_symm (by omega : k 0 ≤ p - 1)]
      rw [hs1, hs2] at hm
      simpa [hk1k2, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
    have hcsym2 : (k 1 + k 2 - 1).choose (k 1) = (k 1 + k 2 - 1).choose (k 2 - 1) := by
      exact Nat.choose_symm_of_eq_add (by omega : k 1 + k 2 - 1 = k 1 + (k 2 - 1))
    calc
      p.choose (k 0) * (k 1 + k 2).choose (k 1) * k 2
          = p.choose (k 0) * ((k 1 + k 2).choose (k 2) * k 2) := by rw [hcsym]; ring
      _ = p.choose (k 0) * ((k 1 + k 2) * (k 1 + k 2 - 1).choose (k 2 - 1)) := by rw [hsym2]
      _ = (p.choose (k 0) * (k 1 + k 2)) * (k 1 + k 2 - 1).choose (k 2 - 1) := by ring
      _ = (p * (p - 1).choose (k 0)) * (k 1 + k 2 - 1).choose (k 2 - 1) := by rw [hbase]
      _ = p * ((p - 1).choose (k 0) * (k 1 + (k 2 - 1)).choose (k 1)) := by
        have hb : (k 1 + (k 2 - 1)).choose (k 2 - 1) = (k 1 + (k 2 - 1)).choose (k 1) := by
          exact Nat.choose_symm_of_eq_add (by omega : k 1 + (k 2 - 1) = (k 2 - 1) + k 1)
        rw [show k 1 + k 2 - 1 = k 1 + (k 2 - 1) by omega]
        rw [hb]
        ring

/-- `unshift i` is injective on triples with `1 ≤ k i`. -/
lemma unshift_injective (i : Fin 3) (a₁ a₂ : Fin 3 → ℕ)
    (ha₁ : 1 ≤ a₁ i) (ha₂ : 1 ≤ a₂ i)
    (h : unshift i a₁ = unshift i a₂) : a₁ = a₂ := by
  fin_cases i
  · change 1 ≤ a₁ (0 : Fin 3) at ha₁
    change 1 ≤ a₂ (0 : Fin 3) at ha₂
    funext j
    fin_cases j
    · have hj : a₁ 0 - 1 = a₂ 0 - 1 := by
        simpa [unshift] using congr_fun h (0 : Fin 3)
      change a₁ 0 = a₂ 0
      omega
    · have hj : a₁ 1 = a₂ 1 := by
        simpa [unshift] using congr_fun h (1 : Fin 3)
      change a₁ 1 = a₂ 1
      exact hj
    · have hj : a₁ 2 = a₂ 2 := by
        simpa [unshift] using congr_fun h (2 : Fin 3)
      change a₁ 2 = a₂ 2
      exact hj
  · change 1 ≤ a₁ (1 : Fin 3) at ha₁
    change 1 ≤ a₂ (1 : Fin 3) at ha₂
    funext j
    fin_cases j
    · have hj : a₁ 0 = a₂ 0 := by
        simpa [unshift] using congr_fun h (0 : Fin 3)
      change a₁ 0 = a₂ 0
      exact hj
    · have hj : a₁ 1 - 1 = a₂ 1 - 1 := by
        simpa [unshift] using congr_fun h (1 : Fin 3)
      change a₁ 1 = a₂ 1
      omega
    · have hj : a₁ 2 = a₂ 2 := by
        simpa [unshift] using congr_fun h (2 : Fin 3)
      change a₁ 2 = a₂ 2
      exact hj
  · change 1 ≤ a₁ (2 : Fin 3) at ha₁
    change 1 ≤ a₂ (2 : Fin 3) at ha₂
    funext j
    fin_cases j
    · have hj : a₁ 0 = a₂ 0 := by
        simpa [unshift] using congr_fun h (0 : Fin 3)
      change a₁ 0 = a₂ 0
      exact hj
    · have hj : a₁ 1 = a₂ 1 := by
        simpa [unshift] using congr_fun h (1 : Fin 3)
      change a₁ 1 = a₂ 1
      exact hj
    · have hj : a₁ 2 - 1 = a₂ 2 - 1 := by
        simpa [unshift] using congr_fun h (2 : Fin 3)
      change a₁ 2 = a₂ 2
      omega

/-- The coefficient of the key identity satisfies
`(p!/(i!j!k!))/p · i = (p-1)!/((i-1)!j!k!)`: the Leibniz coefficient of the
`i`-th summand after `ν` matches the multinomial coefficient of the
reindexed sum. -/
lemma keyCoeff_mul_unshift (k : Fin 3 → ℕ) (hk : k ∈ keyTriples p) (hki : 1 ≤ k i) :
    keyCoeff p k * k i = Nat.multinomial Finset.univ (unshift i k) := by
  have hdvd : p ∣ Nat.multinomial Finset.univ k := by
    have hkf := Finset.mem_filter.mp hk
    have hsum : k 0 + k 1 + k 2 = p := by
      have h := (Finset.mem_piAntidiag.mp hkf.1).1
      simpa [Fin.sum_univ_three] using h
    exact prime_dvd_multinomial p k hsum hkf.2.1 hkf.2.2.1 hkf.2.2.2
  unfold keyCoeff
  rw [Nat.mul_comm]
  rw [← Nat.mul_div_assoc (k i) hdvd]
  rw [Nat.mul_comm]
  rw [mult_unshift_mul p k hk hki]
  rw [Nat.mul_div_right (Nat.multinomial Finset.univ (unshift i k)) (Nat.Prime.pos hp.out)]

/-- `shift i b` lies in the source of the reindexing bijection. -/
lemma shift_mem_source (i : Fin 3) (b : Fin 3 → ℕ) (hbi : b i < p - 1)
    (hsumB : b 0 + b 1 + b 2 = p - 1) :
    shift i b ∈ (keyTriples p).filter (fun k => 1 ≤ k i) := by
  rw [Finset.mem_filter]
  constructor
  · simp [keyTriples]
    repeat' constructor
    · change (∑ j : Fin 3, (shift i b) j) = p
      rw [Fin.sum_univ_three]
      fin_cases i
      · change (shift (0 : Fin 3) b) 0 + (shift (0 : Fin 3) b) 1 +
            (shift (0 : Fin 3) b) 2 = p
        simp [shift]
        omega
      · change (shift (1 : Fin 3) b) 0 + (shift (1 : Fin 3) b) 1 +
            (shift (1 : Fin 3) b) 2 = p
        simp [shift]
        omega
      · change (shift (2 : Fin 3) b) 0 + (shift (2 : Fin 3) b) 1 +
            (shift (2 : Fin 3) b) 2 = p
        simp [shift]
        omega
    · fin_cases i
      · change b (0 : Fin 3) < p - 1 at hbi
        change (shift (0 : Fin 3) b) 0 < p
        simp [shift]
        omega
      · change b (1 : Fin 3) < p - 1 at hbi
        change (shift (1 : Fin 3) b) 0 < p
        simp [shift]
        omega
      · change b (2 : Fin 3) < p - 1 at hbi
        change (shift (2 : Fin 3) b) 0 < p
        simp [shift]
        omega
    · fin_cases i
      · change b (0 : Fin 3) < p - 1 at hbi
        change (shift (0 : Fin 3) b) 1 < p
        simp [shift]
        omega
      · change b (1 : Fin 3) < p - 1 at hbi
        change (shift (1 : Fin 3) b) 1 < p
        simp [shift]
        omega
      · change b (2 : Fin 3) < p - 1 at hbi
        change (shift (2 : Fin 3) b) 1 < p
        simp [shift]
        omega
    · fin_cases i
      · change b (0 : Fin 3) < p - 1 at hbi
        change (shift (0 : Fin 3) b) 2 < p
        simp [shift]
        omega
      · change b (1 : Fin 3) < p - 1 at hbi
        change (shift (1 : Fin 3) b) 2 < p
        simp [shift]
        omega
      · change b (2 : Fin 3) < p - 1 at hbi
        change (shift (2 : Fin 3) b) 2 < p
        simp [shift]
        omega
  · fin_cases i
    · change b (0 : Fin 3) < p - 1 at hbi
      change 1 ≤ (shift (0 : Fin 3) b) 0
      simp [shift]
    · change b (1 : Fin 3) < p - 1 at hbi
      change 1 ≤ (shift (1 : Fin 3) b) 1
      simp [shift]
    · change b (2 : Fin 3) < p - 1 at hbi
      change 1 ≤ (shift (2 : Fin 3) b) 2
      simp [shift]

/-- `unshift i k` lies in the target of the reindexing bijection. -/
lemma unshift_mem_target (i : Fin 3) (k : Fin 3 → ℕ) (hki : 1 ≤ k i) (hkilt : k i < p)
    (hsum : k 0 + k 1 + k 2 = p) :
    unshift i k ∈ ((Finset.univ : Finset (Fin 3)).piAntidiag (p - 1)).filter (fun k => k i < p - 1) := by
  rw [Finset.mem_filter]
  constructor
  · rw [Finset.mem_piAntidiag]
    constructor
    · change (∑ j : Fin 3, (unshift i k) j) = p - 1
      rw [Fin.sum_univ_three]
      fin_cases i
      · change 1 ≤ k (0 : Fin 3) at hki
        change (unshift (0 : Fin 3) k) 0 + (unshift (0 : Fin 3) k) 1 +
            (unshift (0 : Fin 3) k) 2 = p - 1
        simp [unshift]
        omega
      · change 1 ≤ k (1 : Fin 3) at hki
        change (unshift (1 : Fin 3) k) 0 + (unshift (1 : Fin 3) k) 1 +
            (unshift (1 : Fin 3) k) 2 = p - 1
        simp [unshift]
        omega
      · change 1 ≤ k (2 : Fin 3) at hki
        change (unshift (2 : Fin 3) k) 0 + (unshift (2 : Fin 3) k) 1 +
            (unshift (2 : Fin 3) k) 2 = p - 1
        simp [unshift]
        omega
    · intro j hj
      simp
  · fin_cases i
    · change 1 ≤ k (0 : Fin 3) at hki
      change k (0 : Fin 3) < p at hkilt
      change (unshift (0 : Fin 3) k) 0 < p - 1
      simp [unshift]
      omega
    · change 1 ≤ k (1 : Fin 3) at hki
      change k (1 : Fin 3) < p at hkilt
      change (unshift (1 : Fin 3) k) 1 < p - 1
      simp [unshift]
      omega
    · change 1 ≤ k (2 : Fin 3) at hki
      change k (2 : Fin 3) < p at hkilt
      change (unshift (2 : Fin 3) k) 2 < p - 1
      simp [unshift]
      omega

/-- `unshift i` is a right inverse of `shift i`. -/
lemma shift_unshift (i : Fin 3) (b : Fin 3 → ℕ) : unshift i (shift i b) = b := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [unshift, shift] <;> omega

/-- **Reindexing lemma**: the sum over `keyTriples p` of a function `g`
vanishing unless `1 ≤ k i` equals the sum over the `(p-1)`-antidiagonal
(with `k i < p - 1`) of `f`, provided `g k = f (unshift i k)`.  This is
the substitution `i - 1 ↦ i` of the notes' Step 2. -/
lemma sum_shift {S : Type*} [AddCommMonoid S] (i : Fin 3)
    (f g : (Fin 3 → ℕ) → S)
    (hcoeff : ∀ k : Fin 3 → ℕ, k ∈ (keyTriples p).filter (fun k => 1 ≤ k i) →
      g k = f (unshift i k)) :
    Finset.sum ((keyTriples p).filter (fun k => 1 ≤ k i)) g =
      Finset.sum (((Finset.univ : Finset (Fin 3)).piAntidiag (p - 1)).filter (fun k => k i < p - 1)) f := by
  refine Finset.sum_bij (s := (keyTriples p).filter (fun k => 1 ≤ k i))
    (t := ((Finset.univ : Finset (Fin 3)).piAntidiag (p - 1)).filter (fun k => k i < p - 1))
    (f := g) (g := f)
    (i := fun k hk => unshift i k) ?hi ?inj ?surj ?h
  · intro k hk
    rw [Finset.mem_filter] at hk
    rcases hk with ⟨hkB, hki⟩
    have hkf := Finset.mem_filter.mp hkB
    have hsum : k 0 + k 1 + k 2 = p := by
      have h := (Finset.mem_piAntidiag.mp hkf.1).1
      simpa [Fin.sum_univ_three] using h
    have hkilt : k i < p := by
      fin_cases i
      · exact hkf.2.1
      · exact hkf.2.2.1
      · exact hkf.2.2.2
    exact unshift_mem_target p i k hki hkilt hsum
  · intro a₁ ha₁ a₂ ha₂ h
    have ha₁i : 1 ≤ a₁ i := (Finset.mem_filter.mp ha₁).2
    have ha₂i : 1 ≤ a₂ i := (Finset.mem_filter.mp ha₂).2
    exact unshift_injective i a₁ a₂ ha₁i ha₂i h
  · intro b hb
    rw [Finset.mem_filter] at hb
    rcases hb with ⟨hbA, hbi⟩
    have hsumB : b 0 + b 1 + b 2 = p - 1 := by
      have h := (Finset.mem_piAntidiag.mp hbA).1
      simpa [Fin.sum_univ_three] using h
    refine ⟨shift i b, shift_mem_source p i b hbi hsumB, ?_⟩
    exact shift_unshift i b
  · intro k hk
    simpa using hcoeff k hk

/-! ## The ν-side of Step 2: the multinomial expansion and `ν(αₚ)`

The three generators of the key identity (4.4), packaged as a family. -/

def prodAll {S : Type*} [CommRing S] (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) :
    WittVector p S :=
  (base 0) ^ k 0 * (base 1) ^ k 1 * (base 2) ^ k 2

def prodExcept {S : Type*} [CommRing S] (i : Fin 3) (base : Fin 3 → WittVector p S)
    (k : Fin 3 → ℕ) : WittVector p S :=
  Finset.prod ((Finset.univ : Finset (Fin 3)).erase i) (fun j => (base j) ^ k j)

@[simp]
lemma prodExcept_0 {S : Type*} [CommRing S] (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) :
    prodExcept p (0 : Fin 3) base k = (base 1) ^ k 1 * (base 2) ^ k 2 := by
  unfold prodExcept
  have hset : (Finset.univ : Finset (Fin 3)).erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp
  rw [hset]
  simp [Finset.prod_insert]

@[simp]
lemma prodExcept_1 {S : Type*} [CommRing S] (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) :
    prodExcept p (1 : Fin 3) base k = (base 0) ^ k 0 * (base 2) ^ k 2 := by
  unfold prodExcept
  have hset : (Finset.univ : Finset (Fin 3)).erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp
  rw [hset]
  simp [Finset.prod_insert]

@[simp]
lemma prodExcept_2 {S : Type*} [CommRing S] (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) :
    prodExcept p (2 : Fin 3) base k = (base 0) ^ k 0 * (base 1) ^ k 1 := by
  unfold prodExcept
  have hset : (Finset.univ : Finset (Fin 3)).erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp
  rw [hset]
  simp [Finset.prod_insert]

lemma prodExcept_pow_eq {S : Type*} [CommRing S] (i : Fin 3)
    (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) :
    prodExcept p i base k * (base i) ^ (k i - 1) = prodAll p base (unshift i k) := by
  fin_cases i
  · change prodExcept p (0 : Fin 3) base k * base (0 : Fin 3) ^ (k (0 : Fin 3) - 1) =
        prodAll p base (unshift (0 : Fin 3) k)
    simp [prodExcept_0, prodAll, unshift]
    ring
  · change prodExcept p (1 : Fin 3) base k * base (1 : Fin 3) ^ (k (1 : Fin 3) - 1) =
        prodAll p base (unshift (1 : Fin 3) k)
    simp [prodExcept_1, prodAll, unshift]
    ring
  · change prodExcept p (2 : Fin 3) base k * base (2 : Fin 3) ^ (k (2 : Fin 3) - 1) =
        prodAll p base (unshift (2 : Fin 3) k)
    simp [prodExcept_2, prodAll, unshift]

def nuIPart {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M]
    (i : Fin 3) (base : Fin 3 → WittVector p S) (k : Fin 3 → ℕ) (m : M) : M :=
  (keyCoeff p k : ℕ) • (prodExcept p i base k • ((k i : ℕ) • ((base i) ^ (k i - 1) • m)))

def sumNu {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M]
    (i : Fin 3) (base : Fin 3 → WittVector p S) (m : M) : M :=
  ∑ k ∈ ((Finset.univ : Finset (Fin 3)).piAntidiag (p - 1)).filter (fun k => k i < p - 1),
    (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m)

lemma module_rearrange {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M] (n i : ℕ) (w v : WittVector p S) (m : M) :
    (n : ℕ) • (w • ((i : ℕ) • (v • m))) = ((n : WittVector p S) * w * (i : WittVector p S) * v) • m := by
  simp [Nat.cast_smul_eq_nsmul, mul_smul]

lemma D_keyCoeff {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M] (D : Derivation ℤ (WittVector p S) M)
    (n : ℕ) (a : WittVector p S) :
    D ((n : WittVector p S) * a) = n • D a := by
  rw [← nsmul_eq_mul]
  rw [map_nsmul]

/-- The Leibniz rule for a derivation applied to a three-factor product. -/
lemma leibniz_three {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M] (D : Derivation ℤ (WittVector p S) M)
    (a b c : WittVector p S) :
    D (a * b * c) = (a * b) • D c + (a * c) • D b + (b * c) • D a := by
  rw [Derivation.leibniz (D := D) (a := a * b) (b := c)]
  rw [Derivation.leibniz (D := D) (a := a) (b := b)]
  rw [smul_add]
  rw [← mul_smul, ← mul_smul]
  rw [mul_comm c a, mul_comm c b]
  abel

/-- The `i`-th Leibniz piece of `ν(keyCoeff·prodAll)` matches the
reindexed multinomial term (the substitution `i-1 ↦ i` of Step 2). -/
lemma nuIPart_eq {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M]
    (i : Fin 3) (base : Fin 3 → WittVector p S) (m : M) (k : Fin 3 → ℕ)
    (hk : k ∈ (keyTriples p).filter (fun k => 1 ≤ k i)) :
    nuIPart p i base k m =
      (Nat.multinomial Finset.univ (unshift i k) : WittVector p S) •
        (prodAll p base (unshift i k) • m) := by
  rw [Finset.mem_filter] at hk
  have hki : 1 ≤ k i := hk.2
  have hkt : k ∈ keyTriples p := hk.1
  unfold nuIPart
  rw [module_rearrange]
  rw [← mul_smul]
  congr 1
  calc
    (keyCoeff p k : WittVector p S) * prodExcept p i base k * (k i : WittVector p S) *
        (base i) ^ (k i - 1)
        = (keyCoeff p k : WittVector p S) * (k i : WittVector p S) *
            (prodExcept p i base k * (base i) ^ (k i - 1)) := by ring
    _ = (keyCoeff p k : WittVector p S) * (k i : WittVector p S) *
          prodAll p base (unshift i k) := by rw [prodExcept_pow_eq p i base k]
    _ = ((keyCoeff p k * k i : ℕ) : WittVector p S) * prodAll p base (unshift i k) := by
        rw [Nat.cast_mul]
    _ = (Nat.multinomial Finset.univ (unshift i k) : WittVector p S) *
          prodAll p base (unshift i k) := by rw [keyCoeff_mul_unshift p k hkt hki]

/-- Summing the Leibniz pieces of the `i`-th variable over the key triples
reindexes to `sumNu i`. -/
lemma sum_nuIPart {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M]
    (i : Fin 3) (base : Fin 3 → WittVector p S) (m : M) :
    (∑ k ∈ keyTriples p, nuIPart p i base k m) = sumNu p i base m := by
  have hs := sum_shift p i (fun k => (Nat.multinomial Finset.univ k : WittVector p S) •
      (prodAll p base k • m)) (fun k => nuIPart p i base k m) (fun k hk => nuIPart_eq p i base m k hk)
  unfold sumNu
  rw [← hs]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk
    exact (Finset.mem_filter.mp hk).1
  · intro k hk hknot
    have hki0 : k i = 0 := by
      by_contra hne
      apply hknot
      rw [Finset.mem_filter]
      exact ⟨hk, by omega⟩
    unfold nuIPart
    rw [hki0]
    simp

/-- Applying a derivation to the multinomial sum of the key identity:
the Leibniz rule turns it into the three `sumNu` sums. -/
lemma nu_keyIdentity {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M] (D : Derivation ℤ (WittVector p S) M)
    (base : Fin 3 → WittVector p S) :
    D (∑ k ∈ keyTriples p, (keyCoeff p k : WittVector p S) * prodAll p base k) =
      sumNu p 0 base (D (base 0)) + sumNu p 1 base (D (base 1)) +
        sumNu p 2 base (D (base 2)) := by
  rw [map_sum]
  have hterm : ∀ k : Fin 3 → ℕ, k ∈ keyTriples p →
      D ((keyCoeff p k : WittVector p S) * prodAll p base k) =
        nuIPart p 0 base k (D (base 0)) + nuIPart p 1 base k (D (base 1)) +
          nuIPart p 2 base k (D (base 2)) := by
    intro k hk
    rw [D_keyCoeff p]
    have hd := leibniz_three p D ((base 0) ^ (k 0)) ((base 1) ^ (k 1)) ((base 2) ^ (k 2))
    rw [Derivation.leibniz_pow, Derivation.leibniz_pow, Derivation.leibniz_pow] at hd
    change keyCoeff p k • D ((base 0) ^ (k 0) * (base 1) ^ (k 1) * (base 2) ^ (k 2)) =
        nuIPart p 0 base k (D (base 0)) + nuIPart p 1 base k (D (base 1)) +
          nuIPart p 2 base k (D (base 2))
    rw [hd]
    rw [nsmul_add, nsmul_add]
    simp [nuIPart]
    abel
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_add_distrib, sum_nuIPart]

/-! ## The (4.3)-side: boundary extraction -/

/-- The boundary triple `(0,…,n,…,0)` (a Kronecker delta at `i`). -/
def e (i : Fin 3) (n : ℕ) : Fin 3 → ℕ := fun j => if j = i then n else 0

@[simp]
lemma e_0 (n : ℕ) : e (0 : Fin 3) n = e0 n := by
  ext j
  fin_cases j <;> simp [e, e0]

@[simp]
lemma e_1 (n : ℕ) : e (1 : Fin 3) n = e1 n := by
  ext j
  fin_cases j <;> simp [e, e1]

@[simp]
lemma e_2 (n : ℕ) : e (2 : Fin 3) n = e2 n := by
  ext j
  fin_cases j <;> simp [e, e2]

lemma multinomial_ei (i : Fin 3) (n : ℕ) : Nat.multinomial Finset.univ (e i n) = 1 := by
  fin_cases i <;> simp [multinomial_e0, multinomial_e1, multinomial_e2]

lemma prodAll_ei {S : Type*} [CommRing S] (i : Fin 3) (base : Fin 3 → WittVector p S) (n : ℕ) :
    prodAll p base (e i n) = (base i) ^ n := by
  fin_cases i
  · change prodAll p base (e (0 : Fin 3) n) = (base 0) ^ n
    simp [prodAll, e]
  · change prodAll p base (e (1 : Fin 3) n) = (base 1) ^ n
    simp [prodAll, e]
  · change prodAll p base (e (2 : Fin 3) n) = (base 2) ^ n
    simp [prodAll, e]

/-- In the `n`-antidiagonal, every coordinate is `≤ n`. -/
lemma piAntidiag_le (k : Fin 3 → ℕ) (n : ℕ)
    (hk : k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag n) (i : Fin 3) :
    k i ≤ n := by
  have hsum : k 0 + k 1 + k 2 = n := by
    simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.mp hk).1
  fin_cases i
  · change k (0 : Fin 3) ≤ n
    omega
  · change k (1 : Fin 3) ≤ n
    omega
  · change k (2 : Fin 3) ≤ n
    omega

/-- In the `n`-antidiagonal, the triples with `k i = n` are exactly `e i n`:
the complement of `k i < n` is the singleton `{e i n}`. -/
lemma piAntidiag_filter_eq_singleton (i : Fin 3) (n : ℕ) :
    ((Finset.univ : Finset (Fin 3)).piAntidiag n).filter (fun k => ¬ k i < n) =
      ({e i n} : Finset (Fin 3 → ℕ)) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hk
    have hsum : (∑ j : Fin 3, k j) = n := (Finset.mem_piAntidiag.mp hk.1).1
    have hle : k i ≤ n := piAntidiag_le k n hk.1 i
    have hki : k i = n := le_antisymm hle (le_of_not_gt hk.2)
    funext j
    by_cases hji : j = i
    · subst j
      simp [e, hki]
    · have hkj0 : k j = 0 := by
        have hsum3 : k 0 + k 1 + k 2 = n := by
          simpa [Fin.sum_univ_three] using hsum
        fin_cases i
        · change k (0 : Fin 3) = n at hki
          fin_cases j
          · simp at hji
          · change k (1 : Fin 3) = 0
            omega
          · change k (2 : Fin 3) = 0
            omega
        · change k (1 : Fin 3) = n at hki
          fin_cases j
          · change k (0 : Fin 3) = 0
            omega
          · simp at hji
          · change k (2 : Fin 3) = 0
            omega
        · change k (2 : Fin 3) = n at hki
          fin_cases j
          · change k (0 : Fin 3) = 0
            omega
          · change k (1 : Fin 3) = 0
            omega
          · simp at hji
      simpa [e, hji] using hkj0
  · intro h
    subst k
    rw [Finset.mem_piAntidiag]
    constructor
    · constructor
      · change (∑ j : Fin 3, (e i n) j) = n
        rw [Fin.sum_univ_three]
        fin_cases i <;> simp [e]
      · intro j hj
        simp
    · simp [e]

/-- The full `(p-1)`-antidiagonal sum splits into the `k i < p-1` part
(`sumNu i`) plus the single boundary term `(base i)^(p-1) • m`. -/
lemma sumNu_add_boundary {S : Type*} [CommRing S] {M : Type*} [AddCommGroup M]
    [Module (WittVector p S) M]
    (i : Fin 3) (base : Fin 3 → WittVector p S) (m : M) :
    (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
        (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m)) =
      sumNu p i base m + (base i) ^ (p - 1) • m := by
  have hs := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1))
    (p := fun k => k i < p - 1)
    (f := fun k => (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m))
  rw [← hs]
  have hsing := piAntidiag_filter_eq_singleton i (p - 1)
  unfold sumNu
  rw [hsing]
  rw [Finset.sum_singleton]
  rw [multinomial_ei i (p - 1)]
  rw [prodAll_ei p i base (p - 1)]
  simp

/-! ## `ν(αₚ(Vτ))` and the ν-side of (4.4) -/

/-- `ν(αₚ(Vτ)) = (Vτ)^{p-1}·ν(Vτ)`: the PD-condition for `ν` at the
`p`-th divided power, using Property 3.4 (`(p-1)!·γ_{p-1}(y) = y^{p-1}`). -/
lemma nu_alphaP {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (τ : WittVector p S) :
    ν.toDerivation (alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩) =
      (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  let γ : PDStructure (verschiebungIdeal p S) := verschiebungIdealPD p S hZ
  have hpd := ν.pd ⟨verschiebung τ, ⟨τ, rfl⟩⟩ (p - 1)
  have hfm := PDStructure.factorial_mul_gamma (verschiebungIdealPD p S hZ) (p - 2)
    ⟨verschiebung τ, ⟨τ, rfl⟩⟩
  rw [show p - 2 + 1 = p - 1 by omega] at hfm
  calc
    ν.toDerivation (alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩)
        = (Nat.factorial (p - 1)) • ν.toDerivation
            (γ.gamma p ⟨verschiebung τ, ⟨τ, rfl⟩⟩ : WittVector p S) := by
            unfold alphaP
            rw [D_keyCoeff p ν.toDerivation (Nat.factorial (p - 1))
              (γ.gamma p ⟨verschiebung τ, ⟨τ, rfl⟩⟩ : WittVector p S)]
    _ = (Nat.factorial (p - 1)) • ((γ.gamma (p - 1) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ : WittVector p S) •
          ν.toDerivation (verschiebung τ)) := by
            rw [show (p - 1) + 1 = p by omega] at hpd
            rw [hpd]
    _ = (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
            rw [← Nat.cast_smul_eq_nsmul (R := WittVector p S)]
            rw [← mul_smul]
            rw [hfm]

/-- Applying `ν` to the left hand side of the key identity (4.4): the
Leibniz rule for the multinomial sum (`nu_keyIdentity`) plus the
PD-condition on `αₚ(Vτ)`. -/
lemma nu_keyIdentity_full {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (base : Fin 3 → WittVector p S) (τ : WittVector p S) :
    ν.toDerivation ((∑ k ∈ keyTriples p,
        (keyCoeff p k : WittVector p S) * prodAll p base k) +
      alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩) =
      sumNu p 0 base (ν.toDerivation (base 0)) + sumNu p 1 base (ν.toDerivation (base 1)) +
        sumNu p 2 base (ν.toDerivation (base 2)) +
        (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
  rw [map_add]
  rw [nu_keyIdentity p ν.toDerivation base]
  rw [nu_alphaP p hZ ν τ]

/-! ## Step 2: the identity (4.3) -/

/-- The three Teichmüller/Verschiebung generators of the key identity. -/
def base3 {S : Type*} [CommRing S] (x y : S) (τ : WittVector p S) : Fin 3 → WittVector p S :=
  ![teichmuller p x, teichmuller p y, verschiebung τ]

@[simp]
lemma base3_0 {S : Type*} [CommRing S] (x y : S) (τ : WittVector p S) :
    base3 p x y τ (0 : Fin 3) = teichmuller p x := by
  simp [base3]

@[simp]
lemma base3_1 {S : Type*} [CommRing S] (x y : S) (τ : WittVector p S) :
    base3 p x y τ (1 : Fin 3) = teichmuller p y := by
  simp [base3]

@[simp]
lemma base3_2 {S : Type*} [CommRing S] (x y : S) (τ : WittVector p S) :
    base3 p x y τ (2 : Fin 3) = verschiebung τ := by
  simp [base3]

/-- **Step 2 of Proposition 4.11 — the identity (4.3)**: for `x, y ∈ S`
and `τ` with `[x+y] = [x]+[y]+Vτ`,

`[x+y]^{p-1}ν([x+y]) = [x]^{p-1}ν([x]) + [y]^{p-1}ν([y]) + ν(τ)`.

Proved by applying `ν` to the key identity (4.4) (Step 1, `keyIdentity`):
the multinomial expansion of `[x+y]^{p-1}ν([x+y])` via `sum_pow_three`
with the boundary terms separated by `sumNu_add_boundary`, the Leibniz
rule (`nu_keyIdentity`), and the PD-condition on `αₚ` (`nu_alphaP`). -/
theorem keyIdentity_nu {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (x y : S) (τ : WittVector p S)
    (hxy : teichmuller p (x + y) = teichmuller p x + teichmuller p y + verschiebung τ) :
    (teichmuller p (x + y)) ^ (p - 1) • ν.toDerivation (teichmuller p (x + y)) =
      (teichmuller p x) ^ (p - 1) • ν.toDerivation (teichmuller p x) +
      (teichmuller p y) ^ (p - 1) • ν.toDerivation (teichmuller p y) +
      ν.toDerivation τ := by
  let base : Fin 3 → WittVector p S := base3 p x y τ
  let m0 : M := ν.toDerivation (base 0)
  let m1 : M := ν.toDerivation (base 1)
  let m2 : M := ν.toDerivation (base 2)
  have hbase0 : base 0 = teichmuller p x := by simp [base]
  have hbase1 : base 1 = teichmuller p y := by simp [base]
  have hbase2 : base 2 = verschiebung τ := by simp [base]
  have hpow : (teichmuller p (x + y)) ^ (p - 1) =
      ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
        (Nat.multinomial Finset.univ k : WittVector p S) * prodAll p base k := by
    have hsp := sum_pow_three (teichmuller p x) (teichmuller p y) (verschiebung τ) (p - 1)
    calc
      (teichmuller p (x + y)) ^ (p - 1)
          = (teichmuller p x + teichmuller p y + verschiebung τ) ^ (p - 1) := by rw [hxy]
      _ = ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
            Nat.multinomial Finset.univ k * (teichmuller p x) ^ k 0 *
              (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2 := hsp
      _ = ∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
            (Nat.multinomial Finset.univ k : WittVector p S) * prodAll p base k := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [base, prodAll]
          ring
  have hterm : ∀ k : Fin 3 → ℕ, k ∈ keyTriples p →
      (keyCoeff p k : WittVector p S) * prodAll p base k =
        (keyCoeff p k : WittVector p S) * (teichmuller p x) ^ k 0 *
          (teichmuller p y) ^ k 1 * (verschiebung τ) ^ k 2 := by
    intro k hk
    simp [base, prodAll]
    ring
  have hkey' : (∑ k ∈ keyTriples p,
        (keyCoeff p k : WittVector p S) * prodAll p base k) +
      alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩ = τ := by
    rw [Finset.sum_congr rfl hterm]
    exact keyIdentity p hZ x y τ hxy
  have hmain : ν.toDerivation τ =
      sumNu p 0 base m0 + sumNu p 1 base m1 + sumNu p 2 base m2 +
        (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
    calc
      ν.toDerivation τ = ν.toDerivation ((∑ k ∈ keyTriples p,
            (keyCoeff p k : WittVector p S) * prodAll p base k) +
          alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung τ, ⟨τ, rfl⟩⟩) := by
            exact congrArg ν.toDerivation hkey'.symm
      _ = sumNu p 0 base m0 + sumNu p 1 base m1 + sumNu p 2 base m2 +
            (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
            rw [nu_keyIdentity_full p hZ ν base τ]
  calc
    (teichmuller p (x + y)) ^ (p - 1) • ν.toDerivation (teichmuller p (x + y))
        = (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
            (Nat.multinomial Finset.univ k : WittVector p S) * prodAll p base k) •
            (m0 + m1 + m2) := by
            rw [hpow]
            have hnuadd : ν.toDerivation (teichmuller p (x + y)) = m0 + m1 + m2 := by
              rw [hxy]
              rw [map_add, map_add]
              simp [m0, m1, m2, base]
            rw [hnuadd]
    _ = (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
          (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • (m0 + m1 + m2))) := by
            rw [Finset.sum_smul]
            simp [mul_smul]
    _ = (sumNu p 0 base m0 + sumNu p 1 base m1 + sumNu p 2 base m2 +
            (base 2) ^ (p - 1) • m2) +
          (base 0) ^ (p - 1) • m0 + (base 1) ^ (p - 1) • m1 := by
            have hdist : (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
                  (Nat.multinomial Finset.univ k : WittVector p S) •
                    (prodAll p base k • (m0 + m1 + m2))) =
                (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
                  (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m0)) +
                (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
                  (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m1)) +
                (∑ k ∈ (Finset.univ : Finset (Fin 3)).piAntidiag (p - 1),
                  (Nat.multinomial Finset.univ k : WittVector p S) • (prodAll p base k • m2)) := by
                simp [Finset.sum_add_distrib, smul_add, add_assoc, add_left_comm, add_comm]
            rw [hdist]
            rw [sumNu_add_boundary p (0 : Fin 3) base m0]
            rw [sumNu_add_boundary p (1 : Fin 3) base m1]
            rw [sumNu_add_boundary p (2 : Fin 3) base m2]
            abel
    _ = ν.toDerivation τ + (base 0) ^ (p - 1) • m0 + (base 1) ^ (p - 1) • m1 := by
            have hmain' : ν.toDerivation τ =
                sumNu p 0 base m0 + sumNu p 1 base m1 + sumNu p 2 base (ν.toDerivation (verschiebung τ)) +
                  (verschiebung τ) ^ (p - 1) • ν.toDerivation (verschiebung τ) := by
              simpa [m2, hbase2] using hmain
            simp [m2, hbase2]
            rw [← hmain']
    _ = (teichmuller p x) ^ (p - 1) • ν.toDerivation (teichmuller p x) +
          (teichmuller p y) ^ (p - 1) • ν.toDerivation (teichmuller p y) +
          ν.toDerivation τ := by
            simp [m0, m1, hbase0, hbase1]
            abel

/-! ## Additivity of `Fν` — Proposition 4.11, additivity part -/

/-- **Additivity of `Fν`** (the additivity part of Proposition 4.11):
for `ξ = [x] + Vρ`, `η = [y] + Vσ` and `τ` with
`[x+y] = [x]+[y]+Vτ`, the Teichmüller decomposition of the sum is
`ξ + η = [x+y] + V(ρ + σ - τ)`, so by the identity (4.3)
(`keyIdentity_nu`),

`Fν(ξ+η) = [x+y]^{p-1}ν([x+y]) + ν(ρ+σ-τ) = Fν(ξ) + Fν(η)`. -/
theorem fnui_add {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ η : WittVector p S) :
    fnui p hZ ν (ξ + η) = fnui p hZ ν ξ + fnui p hZ ν η := by
  let x : S := ξ.coeff 0
  let y : S := η.coeff 0
  let ρ : WittVector p S := wittTail p ξ
  let σ : WittVector p S := wittTail p η
  let τ : WittVector p S := -wittTail p (teichmuller p x + teichmuller p y)
  have hdecξ : ξ = teichmuller p x + verschiebung ρ := by
    simpa [x, ρ] using (witt_decomposition p ξ)
  have hdecη : η = teichmuller p y + verschiebung σ := by
    simpa [y, σ] using (witt_decomposition p η)
  have hc0 : (ξ + η).coeff 0 = x + y := by
    change WittVector.constantCoeff (p := p) (R := S) (ξ + η) = x + y
    rw [map_add]
    simp [x, y]
  have hxy : teichmuller p (x + y) = teichmuller p x + teichmuller p y + verschiebung τ := by
    let w : WittVector p S := wittTail p (teichmuller p x + teichmuller p y)
    have hdec := witt_decomposition p (teichmuller p x + teichmuller p y)
    have hc : ((teichmuller p x + teichmuller p y).coeff 0) = x + y := by
      change WittVector.constantCoeff (p := p) (R := S) (teichmuller p x + teichmuller p y) = x + y
      rw [map_add]
      simp [teichmuller_coeff_zero]
    rw [hc] at hdec
    change (teichmuller p x + teichmuller p y = teichmuller p (x + y) + verschiebung w) at hdec
    calc
      teichmuller p (x + y)
          = teichmuller p x + teichmuller p y - verschiebung w := by
            rw [hdec]
            abel
      _ = teichmuller p x + teichmuller p y + verschiebung (-w) := by
            rw [sub_eq_add_neg]
            rw [← map_neg]
      _ = teichmuller p x + teichmuller p y + verschiebung τ := by rfl
  have htail : wittTail p (ξ + η) = ρ + σ - τ := by
    have h1 : ξ + η = teichmuller p x + teichmuller p y + verschiebung (ρ + σ) := by
      rw [hdecξ, hdecη]
      rw [(verschiebung (p := p) (R := S)).map_add]
      abel
    have h2 : ξ + η = teichmuller p (x + y) + verschiebung (ρ + σ - τ) := by
      rw [h1]
      calc
        teichmuller p x + teichmuller p y + verschiebung (ρ + σ)
            = (teichmuller p (x + y) - verschiebung τ) + verschiebung (ρ + σ) := by
                rw [hxy]
                abel
        _ = teichmuller p (x + y) + (verschiebung (ρ + σ) - verschiebung τ) := by abel
        _ = teichmuller p (x + y) + verschiebung (ρ + σ - τ) := by
                rw [← (verschiebung (p := p) (R := S)).map_sub]
    apply WittVector.verschiebung_injective p S
    have hdec := witt_decomposition p (ξ + η)
    rw [hc0] at hdec
    rw [hdec] at h2
    exact add_left_cancel h2
  calc
    fnui p hZ ν (ξ + η)
        = (teichmuller p (x + y)) ^ (p - 1) • ν.toDerivation (teichmuller p (x + y)) +
            ν.toDerivation (ρ + σ - τ) := by
            unfold fnui
            rw [hc0, htail]
    _ = ((teichmuller p x) ^ (p - 1) • ν.toDerivation (teichmuller p x) +
          (teichmuller p y) ^ (p - 1) • ν.toDerivation (teichmuller p y) +
          ν.toDerivation τ) + ν.toDerivation (ρ + σ - τ) := by
            rw [keyIdentity_nu p hZ ν x y τ hxy]
    _ = (teichmuller p x) ^ (p - 1) • ν.toDerivation (teichmuller p x) +
          (teichmuller p y) ^ (p - 1) • ν.toDerivation (teichmuller p y) +
          ν.toDerivation ρ + ν.toDerivation σ := by
            have hmap : ν.toDerivation (ρ + σ - τ) =
                ν.toDerivation ρ + ν.toDerivation σ - ν.toDerivation τ := by
              rw [map_sub, map_add]
            rw [hmap]
            abel
    _ = fnui p hZ ν ξ + fnui p hZ ν η := by
            unfold fnui
            simp [x, y, ρ, σ]
            abel

end FrobeniusPD

end DRW
