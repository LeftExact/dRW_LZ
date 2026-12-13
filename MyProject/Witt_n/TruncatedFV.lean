/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Frobenius and Verschiebung on truncated Witt vectors
-/

import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller

open WittVector TruncatedWittVector MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace DRWWittVector

def truncVerschiebung {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    TruncatedWittVector p (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung (x.out))

def truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector p n R :=
  WittVector.truncate n (WittVector.frobenius (x.out))

omit [Fact (Nat.Prime p)] in
private theorem frobeniusPolyAux_degreeOf_zero (m j : ℕ) (hj : m + 1 < j) :
    (frobeniusPolyAux p m).degreeOf j = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    apply le_antisymm
    · rw [frobeniusPolyAux_eq]
      apply le_trans (degreeOf_sub_le j _ _)
      apply max_le
      · have : (j : ℕ) ≠ m + 1 := by omega
        rw [degreeOf_X_of_ne this]
      · apply le_trans (degreeOf_sum_le j _ _)
        apply Finset.sup_le; intro i hi; rw [Finset.mem_range] at hi
        apply le_trans (degreeOf_sum_le j _ _)
        apply Finset.sup_le; intro k hk; rw [Finset.mem_range] at hk
        have hne : (j : ℕ) ≠ i := by omega
        have hiaux := ih i hi (by omega)
        apply le_trans (degreeOf_mul_le j _ _)
        apply add_nonpos
        · apply le_trans (degreeOf_mul_le j _ _)
          apply add_nonpos
          · exact le_trans (degreeOf_pow_le j _ _) (by rw [degreeOf_X_pow_of_ne p hne]; simp)
          · exact le_trans (degreeOf_pow_le j _ _) (by rw [hiaux]; simp)
        · exact (degreeOf_C ..).le
    · exact zero_le

omit [Fact (Nat.Prime p)] in
private theorem frobeniusPoly_degreeOf_zero (m j : ℕ) (hj : m + 1 < j) :
    (frobeniusPoly p m).degreeOf j = 0 := by
  unfold frobeniusPoly
  apply le_antisymm
  · apply le_trans (degreeOf_add_le j _ _)
    apply max_le
    · have : (j : ℕ) ≠ m := by omega
      rw [degreeOf_X_pow_of_ne p this]
    · apply le_trans (degreeOf_mul_le j _ _)
      apply add_nonpos
      · exact (degreeOf_C ..).le
      · exact (frobeniusPolyAux_degreeOf_zero m j hj).le
  · exact zero_le

theorem frobenius_init_truncate {R : Type*} [CommRing R]
    (n : ℕ) (y : WittVector p R) :
    WittVector.truncate n (WittVector.frobenius (WittVector.init (n + 1) y)) =
    WittVector.truncate n (WittVector.frobenius y) := by
  ext i
  simp only [WittVector.coeff_truncate, WittVector.coeff_frobenius]
  apply MvPolynomial.eval₂_congr
  intro j c hj hc
  have hjlt : j < n + 1 := by
    by_contra hle; push Not at hle
    have hji : j > i.val + 1 := by omega
    have hd := frobeniusPoly_degreeOf_zero (p := p) i.val j hji
    have hdle := hd.le
    have := (degreeOf_le_iff).mp hdle c (Finsupp.mem_support_iff.mpr hc)
    have hjne : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
    omega
  simp only [WittVector.init, WittVector.select]
  simp [WittVector.mk]; omega

theorem truncFV {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    truncFrobenius n (truncVerschiebung n x) = p • x := by
  show WittVector.truncate n
        (WittVector.frobenius
          (WittVector.truncateFun (n + 1) (WittVector.verschiebung x.out)).out)
        = p • x
  rw [WittVector.out_truncateFun, frobenius_init_truncate,
    WittVector.frobenius_verschiebung, map_mul,
    show (WittVector.truncate n : _ →+* _) x.out = x from TruncatedWittVector.truncateFun_out x,
    mul_comm, nsmul_eq_mul]
  exact congr_arg (· * x) rfl

/-! ## Projection formula: V(a · F(b)) = V(a) · b -/

omit [Fact (Nat.Prime p)] in
theorem init_n_out {R : Type*} [CommRing R]
    {n : ℕ} {a : TruncatedWittVector p n R} :
    WittVector.init n a.out = a.out := by
  ext i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, TruncatedWittVector.out]
  split_ifs with hi
  · rfl
  · rfl

theorem truncV_init {R : Type*} [CommRing R]
    {n : ℕ} (a : TruncatedWittVector p n R) (y : WittVector p R) :
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (a.out * WittVector.init n y)) =
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (a.out * y)) := by
  have hprod : WittVector.init n (a.out * y) =
               WittVector.init n (a.out * WittVector.init n y) := by
    rw [WittVector.init_mul, init_n_out]
  ext ⟨i, hi⟩
  simp only [WittVector.coeff_truncate]
  cases i with
  | zero => simp [WittVector.verschiebung_coeff_zero]
  | succ k =>
    simp only [WittVector.verschiebung_coeff_succ]
    have hk : k < n := by omega
    have h := WittVector.ext_iff.mp hprod k
    simp only [WittVector.init, WittVector.select, WittVector.coeff_mk] at h
    simp only [hk, ite_true] at h
    exact h.symm

theorem truncV_init_arg {R : Type*} [CommRing R]
    {n : ℕ} (x : WittVector p R) :
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (WittVector.init n x)) =
    WittVector.truncate (n + 1)
      (WittVector.verschiebung x) := by
  ext ⟨i, hi⟩
  simp only [WittVector.coeff_truncate]
  cases i with
  | zero => simp [WittVector.verschiebung_coeff_zero]
  | succ k =>
    simp only [WittVector.verschiebung_coeff_succ]
    have hk : k < n := by omega
    simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, hk, ite_true]

omit [Fact (Nat.Prime p)] in
private theorem init_b_out {R : Type*} [CommRing R]
    {n : ℕ} {b : TruncatedWittVector p (n + 1) R} :
    WittVector.init (n + 1) b.out = b.out := by
  ext i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, TruncatedWittVector.out]
  split_ifs with hi
  · rfl
  · rfl

theorem truncVerschiebung_mul_truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (a : TruncatedWittVector p n R)
    (b : TruncatedWittVector p (n + 1) R) :
    truncVerschiebung n (a * truncFrobenius n b) =
    truncVerschiebung n a * b := by
  -- Both sides equal truncate (n+1) (V a.out * b.out) when fully expanded.
  --
  -- LHS chain:
  --   truncVerschiebung n (a * truncFrobenius n b)
  -- = truncate (n+1) (V ((a * truncate n (F b.out)).out))
  -- = truncate (n+1) (V (init n (a.out * F b.out)))       [hkey: out of truncated product]
  -- = truncate (n+1) (V (a.out * F b.out))                 [truncV_init_arg: V∘init]
  -- = truncate (n+1) (V a.out * b.out)                     [verschiebung_mul_frobenius]
  --
  -- RHS chain:
  --   truncVerschiebung n a * b
  -- = truncateFun (n+1) ((truncate (n+1) (V a.out)).out * b.out)
  -- = truncateFun (n+1) (init (n+1) (V a.out) * b.out)     [out_truncateFun]
  -- = truncate (n+1) (V a.out * b.out)                     [init_mul + init_n_out + init (n+1) b.out = b.out]
  --
  -- Key lemma: (a * truncate n (F b.out)).out = init n (a.out * F b.out)
  have hkey : (a * WittVector.truncate n (WittVector.frobenius b.out)).out =
              WittVector.init n (a.out * WittVector.frobenius b.out) := by
    -- Unfold Mul on TruncatedWittVector to truncateFun
    show (WittVector.truncateFun n
            (a.out * (WittVector.truncate n (WittVector.frobenius b.out)).out)).out = _
    rw [WittVector.out_truncateFun]
    -- Now inner: (truncate n (F b.out)).out = init n (F b.out)
    -- Need to unfold truncate to truncateFun first
    show init n (a.out * (WittVector.truncateFun n (WittVector.frobenius b.out)).out) = _
    rw [WittVector.out_truncateFun]
    -- Goal: init n (a.out * init n (F b.out)) = init n (a.out * F b.out)
    -- From init_mul: init n (a.out * F b.out) = init n (init n a.out * init n (F b.out))
    -- and init_n_out: init n a.out = a.out
    have h1 := WittVector.init_mul a.out (WittVector.frobenius b.out) n
    rw [h1, init_n_out]
  -- Now chain the equalities
  unfold truncVerschiebung truncFrobenius
  -- Goal: truncate (n+1) (V ((a * truncate n (F b.out)).out)) = truncate (n+1) (V a.out) * b
  rw [hkey, truncV_init_arg, WittVector.verschiebung_mul_frobenius]
  -- Goal: truncate (n+1) (V a.out * b.out) = truncate (n+1) (V a.out) * b
  -- Use map_mul and truncateFun_out to close
  -- Note: b = truncate (n+1) b.out by truncateFun_out, and
  -- truncate (n+1) (V a.out * b.out) = truncate (n+1) (V a.out) * truncate (n+1) b.out by map_mul
  have hmul := map_mul (WittVector.truncate (n + 1)) (WittVector.verschiebung a.out) b.out
  have hb := TruncatedWittVector.truncateFun_out b
  rw [hmul]
  exact congr_arg (WittVector.truncate (n + 1) (WittVector.verschiebung a.out) * ·) hb

/-- `WittVector.verschiebung` is additive (ghost-component proof). -/
theorem verschiebung_add {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x y : WittVector p R) : verschiebung (x + y) = verschiebung x + verschiebung y := by
  ext n
  simp

/-- `WittVector.verschiebung` commutes with ℤ-scalar multiplication (ℕ case). -/
theorem verschiebung_zsmul_nat {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (c : ℕ) (x : WittVector p R) : verschiebung ((c : ℤ) • x) = (c : ℤ) • verschiebung x := by
  induction c with
  | zero => simp
  | succ c ih => simp only [Nat.cast_succ, add_zsmul, map_add, ih, one_zsmul]

/-- `WittVector.verschiebung` commutes with ℤ-scalar multiplication. -/
theorem verschiebung_zsmul {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (c : ℤ) (x : WittVector p R) : verschiebung (c • x) = c • verschiebung x := by
  cases c with
  | ofNat n => exact verschiebung_zsmul_nat n x
  | negSucc n =>
    have hco : Int.negSucc n = -(((n+1 : ℕ) : ℤ)) := by omega
    have key : verschiebung ((-((n+1 : ℕ) : ℤ)) • x)
        = (-((n+1 : ℕ) : ℤ)) • verschiebung x := by
      rw [neg_smul, map_neg, verschiebung_zsmul_nat (n+1), neg_smul]
    rw [hco]
    exact key


/-! ## Standard Witt-vector identities

The following are the key arithmetic identities from Proposition 3.5 of `Short.tex`
needed for the PD-structure on the Verschiebung ideal (Lemma 3.9). -/

namespace DRWVectorIdentities

private theorem nsmul_right_comm' {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    k • a * b = k • (a * b) := by simp only [nsmul_eq_mul]; ring_nf

private theorem nsmul_mul_nsmul' {R : Type*} [CommRing R] (k l : ℕ) (a : R) :
    k • (l • a) = (k * l) • a := by simp only [nsmul_eq_mul]; ring_nf; simp [mul_comm]

theorem verschiebung_mul_verschiebung {R : Type*} [CommRing R]
    (x y : WittVector p R) :
    WittVector.verschiebung x * WittVector.verschiebung y =
      p • WittVector.verschiebung (x * y) := by
  rw [← WittVector.verschiebung_mul_frobenius x (WittVector.verschiebung y)]
  rw [WittVector.frobenius_verschiebung]
  rw [show x * (y * ↑p) = p • (x * y) from by ring]
  rw [map_nsmul WittVector.verschiebung p (x * y)]

/-- Proposition 3.5(v) of `Short.tex`: `(Vξ)ʳ = p^{r-1} · V(ξʳ)` for `r ≥ 1`.

Proved by induction on `r` using `verschiebung_mul_verschiebung` for the step. -/
theorem verschiebung_pow {R : Type*} [CommRing R]
    (x : WittVector p R) (r : ℕ) (hr : r ≥ 1) :
    WittVector.verschiebung x ^ r =
      (p ^ (r - 1) : ℕ) • WittVector.verschiebung (x ^ r) := by
  suffices h : ∀ m, m ≥ 1 → m ≤ r →
      WittVector.verschiebung x ^ m =
        (p ^ (m - 1) : ℕ) • WittVector.verschiebung (x ^ m) from h r hr le_rfl
  clear hr
  intro m hm hle
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [pow_zero, one_smul, pow_one]
    | succ m =>
      rw [pow_succ (WittVector.verschiebung x) (m + 1)]
      have ih_val := ih (by omega) (by omega)
      rw [ih_val, nsmul_right_comm', verschiebung_mul_verschiebung, nsmul_mul_nsmul']
      simp [pow_succ, mul_comm]

end DRWVectorIdentities

end DRWWittVector


-- Aliases in the TruncatedWittVector namespace for use by FVProComplex
namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime]

noncomputable def truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector p n R :=
  WittVector.truncate n (WittVector.frobenius (x.out))

noncomputable def truncVerschiebung {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    TruncatedWittVector p (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung (x.out))

/-- Finite-level form of Proposition 3.5(v): a positive power of a
Verschiebung is the corresponding Verschiebung power multiplied by
`p^(r-1)`. -/
theorem truncVerschiebung_pow {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) (r : ℕ) (hr : 1 ≤ r) :
    truncVerschiebung n x ^ r =
      (p ^ (r - 1) : ℕ) • truncVerschiebung n (x ^ r) := by
  have hpow := DRWWittVector.DRWVectorIdentities.verschiebung_pow
    (p := p) x.out r hr
  have hout : (x ^ r).out = WittVector.init n (x.out ^ r) := by
    change (WittVector.truncateFun n (x.out ^ r)).out = _
    exact WittVector.out_truncateFun _
  unfold truncVerschiebung
  rw [← map_pow (WittVector.truncate (n + 1))
    (WittVector.verschiebung x.out) r, hpow, map_nsmul, hout,
    DRWWittVector.truncV_init_arg]

theorem truncFV_alias {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    truncFrobenius n (truncVerschiebung n x) = p • x := by
  change WittVector.truncate n
      (WittVector.frobenius
        (WittVector.truncateFun (n + 1)
          (WittVector.verschiebung x.out)).out) = p • x
  rw [WittVector.out_truncateFun,
    DRWWittVector.frobenius_init_truncate,
    WittVector.frobenius_verschiebung, map_mul,
    show (WittVector.truncate n : _ →+* _) x.out = x from
      TruncatedWittVector.truncateFun_out x,
    mul_comm, nsmul_eq_mul]
  exact congr_arg (· * x) rfl

theorem truncFrobenius_add {R : Type*} [CommRing R]
    (n : ℕ) (x y : TruncatedWittVector p (n + 1) R) :
    truncFrobenius n (x + y) = truncFrobenius n x + truncFrobenius n y := by
  unfold truncFrobenius
  have hxy : (x + y).out = WittVector.init (n + 1) (x.out + y.out) := by
    have h : (x + y) = (x.out + y.out).truncateFun (n + 1) := rfl
    rw [h, WittVector.out_truncateFun]
  rw [hxy]
  rw [DRWWittVector.frobenius_init_truncate]
  rw [map_add (WittVector.frobenius (p := p) (R := R))]
  rw [map_add (WittVector.truncate (p := p) (n := n) (R := R))]

/-- Truncated Verschiebung is additive. -/
theorem truncVerschiebung_add {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (n : ℕ) (x y : TruncatedWittVector p n R) :
    truncVerschiebung n (x + y) = truncVerschiebung n x + truncVerschiebung n y := by
  have hxy : (x + y).out = WittVector.init n (x.out + y.out) := by
    have h : (x + y) = (x.out + y.out).truncateFun n := rfl
    rw [h, out_truncateFun]
  have hV : WittVector.verschiebung (x.out + y.out)
      = WittVector.verschiebung x.out + WittVector.verschiebung y.out := by
    ext m
    simp
  show WittVector.truncate (n + 1) (WittVector.verschiebung ((x + y).out)) = _
  rw [hxy, DRWWittVector.truncV_init_arg, hV]
  exact map_add (WittVector.truncate (n + 1))
    (WittVector.verschiebung x.out) (WittVector.verschiebung y.out)

/-- Truncated Verschiebung is ℤ-linear. -/
theorem truncVerschiebung_zsmul {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (n : ℕ) (c : ℤ) (x : TruncatedWittVector p n R) :
    truncVerschiebung n (c • x) = c • truncVerschiebung n x := by
  have hcx : (c • x).out = WittVector.init n (c • x.out) := by
    have h : (c • x) = (HSMul.hSMul c x.out : WittVector p R).truncateFun n := rfl
    rw [h, out_truncateFun]
  have hV : WittVector.verschiebung (c • x.out) = c • WittVector.verschiebung x.out :=
    DRWWittVector.verschiebung_zsmul c x.out
  show WittVector.truncate (n + 1) (WittVector.verschiebung ((c • x).out)) = _
  rw [hcx, DRWWittVector.truncV_init_arg, hV]
  exact map_zsmul (WittVector.truncate (n + 1)) c
    (WittVector.verschiebung x.out)

/-- Truncated Verschiebung preserves natural multiples. -/
theorem truncVerschiebung_nsmul {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (n k : ℕ) (x : TruncatedWittVector p n R) :
    truncVerschiebung n (k • x) = k • truncVerschiebung n x := by
  induction k with
  | zero =>
      have h := truncVerschiebung_add n
        (0 : TruncatedWittVector p n R) 0
      let v0 : TruncatedWittVector p (n + 1) R :=
        truncVerschiebung n (0 : TruncatedWittVector p n R)
      have h' : v0 = v0 + v0 := by simpa [v0] using h
      have hcancel : v0 + (0 : TruncatedWittVector p (n + 1) R) = v0 + v0 := by
        simpa using h'
      simp only [zero_nsmul]
      exact (add_left_cancel hcancel).symm
  | succ k ih =>
      rw [show (k + 1 : ℕ) • x = k • x + x by rw [succ_nsmul],
        truncVerschiebung_add, ih,
        show (k + 1 : ℕ) • truncVerschiebung n x =
          k • truncVerschiebung n x + truncVerschiebung n x by rw [succ_nsmul]]

/-- Applying Verschiebung once more preserves the coefficient in the
positive-power formula. This is the ring-level two-step identity used in the
`ξ ↦ V ξ` part of Lemma 1.5. -/
theorem truncVerschiebung_twice_pow {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (n : ℕ)
    (x : TruncatedWittVector p n R) (r : ℕ) (hr : 1 ≤ r) :
    truncVerschiebung (n + 1) (truncVerschiebung n x ^ r) =
      (p ^ (r - 1) : ℕ) •
        truncVerschiebung (n + 1) (truncVerschiebung n (x ^ r)) := by
  have h := truncVerschiebung_pow n x r hr
  have h' := congrArg (truncVerschiebung (n + 1)) h
  rw [truncVerschiebung_nsmul] at h'
  exact h'

/-- Restriction commutes with Verschiebung on truncated Witt vectors. -/
theorem truncate_truncVerschiebung {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2) (Nat.le_succ (n + 1))
        (TruncatedWittVector.truncVerschiebung (n + 1) x) =
      TruncatedWittVector.truncVerschiebung n
        (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n) x) := by
  unfold TruncatedWittVector.truncVerschiebung
  rw [TruncatedWittVector.truncate_wittVector_truncate]
  have hout : (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
      (Nat.le_succ n) x).out = WittVector.init n x.out := by
    have h1 : TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n) x =
        WittVector.truncate n x.out := by
      conv_lhs => rw [← TruncatedWittVector.truncateFun_out (p := p) (R := R) (n := n + 1) x]
      exact TruncatedWittVector.truncate_wittVector_truncate (p := p) (R := R)
        (Nat.le_succ n) x.out
    rw [h1]
    change (WittVector.truncateFun n x.out).out = _
    exact WittVector.out_truncateFun (n := n) x.out
  rw [hout, DRWWittVector.truncV_init_arg]

end TruncatedWittVector

/-! ### Teichmüller–Verschiebung decomposition -/

namespace DRWWittVector

/-- The shift of a Witt vector: drop the first coefficient. -/
noncomputable def wittShift {p : ℕ} {R : Type*} (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun n => x.coeff (n + 1)

theorem wittShift_coeff {p : ℕ} {R : Type*} (x : WittVector p R) (n : ℕ) :
    (wittShift x).coeff n = x.coeff (n + 1) := by
  simp [wittShift, WittVector.coeff_mk]

theorem verschiebung_wittShift_coeff {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p R) :
    ∀ i, (WittVector.verschiebung (wittShift x)).coeff i = if i = 0 then 0 else x.coeff i := by
  intro i
  rcases i with _ | k
  · exact WittVector.verschiebung_coeff_zero _
  · rw [WittVector.verschiebung_coeff_succ, wittShift_coeff]
    simp

/-- Every Witt vector decomposes as Teichmüller of its first coefficient plus
the Verschiebung of its shift.  This is the backbone of the truncated
Frobenius formulas (Langer–Zink Prop. 4.11). -/
theorem teich_vers_decomp {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (wittShift x) := by
  ext i
  have hdisj : ∀ n, (WittVector.teichmuller p (x.coeff 0)).coeff n = 0 ∨
      (WittVector.verschiebung (wittShift x)).coeff n = 0 := by
    intro n
    rcases n with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos k))
  have hcoef := WittVector.coeff_add_of_disjoint (x := WittVector.teichmuller p (x.coeff 0))
      (y := WittVector.verschiebung (wittShift x)) (n := i) hdisj
  rw [hcoef]
  rcases i with _ | k
  · simp [WittVector.teichmuller_coeff_zero, verschiebung_wittShift_coeff]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos k), verschiebung_wittShift_coeff]
    simp

end DRWWittVector

namespace DRWWittVector

/-- The Teichmüller--Verschiebung decomposition at a finite Witt level.
This is the finite-stage form used when proving identities on all truncated
Witt vectors by induction on the level. -/
theorem truncated_teich_vers_decomp {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (n : ℕ)
    (x : TruncatedWittVector p (n + 1) R) :
    x = WittVector.truncate (n + 1)
        (WittVector.teichmuller p (x.out.coeff 0)) +
      TruncatedWittVector.truncVerschiebung n
        (WittVector.truncate n (wittShift x.out)) := by
  calc
    x = WittVector.truncate (n + 1) x.out :=
      (TruncatedWittVector.truncateFun_out x).symm
    _ = WittVector.truncate (n + 1)
          (WittVector.teichmuller p (x.out.coeff 0)) +
        WittVector.truncate (n + 1)
          (WittVector.verschiebung (wittShift x.out)) := by
      have hdec := teich_vers_decomp x.out
      calc
        WittVector.truncate (n + 1) x.out =
            WittVector.truncate (n + 1)
              (WittVector.teichmuller p (x.out.coeff 0) +
                WittVector.verschiebung (wittShift x.out)) :=
          congrArg (WittVector.truncate (n + 1)) hdec
        _ = WittVector.truncate (n + 1)
              (WittVector.teichmuller p (x.out.coeff 0)) +
            WittVector.truncate (n + 1)
              (WittVector.verschiebung (wittShift x.out)) := by
          simp only [map_add]
    _ = WittVector.truncate (n + 1)
          (WittVector.teichmuller p (x.out.coeff 0)) +
        TruncatedWittVector.truncVerschiebung n
          (WittVector.truncate n (wittShift x.out)) := by
      congr 1
      unfold TruncatedWittVector.truncVerschiebung
      have hout : (WittVector.truncate n (wittShift x.out)).out =
          WittVector.init n (wittShift x.out) := by
        change (WittVector.truncateFun n (wittShift x.out)).out = _
        exact WittVector.out_truncateFun _
      rw [hout, truncV_init_arg]

end DRWWittVector

/-! ### Truncated Frobenius on Teichmüller elements -/

namespace DRWWittVector

/-- Truncated Teichmüller `p`-th power: `[a]_n^p = [a^p]_n`. -/
theorem truncate_teich_pow {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    WittVector.truncate n (WittVector.teichmuller p a ^ p)
      = WittVector.truncate n (WittVector.teichmuller p a) ^ p := by
  show WittVector.truncateFun n (WittVector.teichmuller p a ^ p)
      = WittVector.truncateFun n (WittVector.teichmuller p a) ^ p
  rw [← WittVector.truncateFun_pow n (WittVector.teichmuller p a) p]

/-- The `out` of a truncation is the init: `out(truncate_{n+1} x) = init_{n+1} x`. -/
theorem out_truncate_eq {R : Type*} [CommRing R] (n : ℕ) (x : WittVector p R) :
    (WittVector.truncate (p := p) (n + 1) x).out = WittVector.init (n + 1) x := by
  ext i
  simp [WittVector.init, WittVector.select, TruncatedWittVector.out, WittVector.coeff_mk,
    WittVector.truncateFun, WittVector.coeff_truncate]

/-- `x ↦ [x₀]` is a polynomial function of the Witt vector `x`. -/
instance teichmullerIsPolyFV (p : ℕ) [Fact p.Prime] : WittVector.IsPoly p (fun {T : Type*} [CommRing T]
    (x : WittVector p T) => WittVector.teichmuller p (x.coeff 0)) :=
  ⟨⟨fun n => if n = 0 then MvPolynomial.X 0 else 0, by
    intro T _Tcr x
    funext n
    by_cases hn : n = 0
    · subst n
      simp [WittVector.teichmuller_coeff_zero]
    · simp [hn]
      rw [WittVector.teichmuller_coeff_pos p (x.coeff 0) n (Nat.pos_of_ne_zero hn)]⟩⟩

/-- `x ↦ [(x₀)^m]` is a polynomial function of the Witt vector `x`. -/
instance teichmullerPowIsPolyFV (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WittVector.IsPoly p (fun {T : Type*} [CommRing T]
    (x : WittVector p T) => WittVector.teichmuller p ((x.coeff 0) ^ m)) :=
  ⟨⟨fun n => if n = 0 then MvPolynomial.X 0 ^ m else 0, by
    intro T _Tcr x
    funext n
    by_cases hn : n = 0
    · subst n
      rw [WittVector.teichmuller_coeff_zero p ((x.coeff 0) ^ m)]
      simp
    · rw [WittVector.teichmuller_coeff_pos p ((x.coeff 0) ^ m) n (Nat.pos_of_ne_zero hn)]
      simp [hn]⟩⟩

theorem frobenius_teichmuller_pow {R : Type*} [CommRing R] (a : R) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) := by
  have hgo : ∀ (T : Type u_1) [CommRing T] (x : WittVector p T) (n : ℕ),
      WittVector.ghostComponent n
          (WittVector.frobenius (WittVector.teichmuller p (x.coeff 0)))
        = WittVector.ghostComponent n (WittVector.teichmuller p ((x.coeff 0) ^ p)) := by
    intro T _Tcr x n
    by_cases h0 : n = 0
    · subst h0
      simp [WittVector.ghostComponent_frobenius, RingHom.comp_apply,
        WittVector.ghostComponent_teichmuller, pow_succ']
    · have hn : 0 < n := Nat.pos_of_ne_zero h0
      simp [WittVector.ghostComponent_frobenius, RingHom.comp_apply,
        WittVector.ghostComponent_teichmuller, hn, pow_succ', pow_zero]
      ring
  have key : WittVector.frobenius (WittVector.teichmuller p a)
      = WittVector.teichmuller p (a ^ p) :=
    WittVector.IsPoly.ext (p := p)
      (f := fun {T : Type u_1} [CommRing T] (x : WittVector p T) =>
        WittVector.frobenius (WittVector.teichmuller p (x.coeff 0)))
      (g := fun {T : Type u_1} [CommRing T] (x : WittVector p T) =>
        WittVector.teichmuller p ((x.coeff 0) ^ p))
      (WittVector.IsPoly.comp (hg := WittVector.frobenius_isPoly p)
        (hf := teichmullerIsPolyFV p))
      (teichmullerPowIsPolyFV p p) hgo R (WittVector.teichmuller p a)
  exact key

theorem truncF_teich {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    truncFrobenius n (WittVector.truncate (p := p) (n + 1) (WittVector.teichmuller p a))
      = (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ p := by
  have hkey : WittVector.teichmuller p (a ^ p) = WittVector.teichmuller p a ^ p :=
    map_pow (WittVector.teichmuller p) a p
  have htrunc := congrArg (WittVector.truncate (p := p) n) hkey
  have hpow := truncate_teich_pow (p := p) n a
  unfold truncFrobenius
  rw [out_truncate_eq, frobenius_init_truncate, frobenius_teichmuller_pow a]
  exact htrunc.trans hpow

end DRWWittVector


theorem frobTruncKey {R : Type*} [CommRing R] (n : ℕ) (y : WittVector p R) :
    WittVector.truncate n (WittVector.frobenius (p := p) (R := R)
        (WittVector.truncateFun (n+1) y).out)
      = WittVector.truncate n (WittVector.frobenius (p := p) (R := R) y) := by
  rw [WittVector.out_truncateFun, DRWWittVector.frobenius_init_truncate]

theorem truncFrobenius_truncate {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 2) R) :
    WittVector.truncate (p := p) n
        (TruncatedWittVector.truncFrobenius (n + 1) x).out =
      TruncatedWittVector.truncFrobenius n
        (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
          (Nat.le_succ (n + 1)) x) := by
  unfold TruncatedWittVector.truncFrobenius
  rw [DRWWittVector.out_truncate_eq]
  have htruncate :
      (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
          (Nat.le_succ (n + 1)) x).out =
        (WittVector.truncateFun (n + 1) x.out).out := by
    rfl
  rw [htruncate]
  have hleft :
      WittVector.truncate (p := p) n
          (WittVector.init (n + 1) (WittVector.frobenius x.out)) =
        WittVector.truncate (p := p) n (WittVector.frobenius x.out) := by
    ext i
    simp [WittVector.truncate, WittVector.init, WittVector.select]
  rw [hleft]
  exact (frobTruncKey n x.out).symm
