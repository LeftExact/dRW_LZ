import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.IsPoly
import dRW_LZ.PDDerivation

universe u

/-!
# Witt-vector lemmas for the Frobenius construction (Section 4)

Witt-vector lemmas shared by

* `KeyIdentity.lean`, the key Witt-ring identity (4.4), used to prove
  additivity of `Fν`;
* `FrobeniusPD.lean`, the Frobenius on PD-differentials
  (Lemma 4.10, Proposition 4.11 and Corollary 4.12);
* `FrobeniusPDAdd.lean`, additivity of `Fν`.

## Main declarations

* `DRW.FrobeniusPD.wittTail`: the `ρ` in the Teichmüller decomposition
  `ξ = [ξ₀] + Vρ`;
* `DRW.FrobeniusPD.witt_decomposition`: that decomposition;
* `DRW.FrobeniusPD.frobenius_teichmuller`: `F([r]) = [r]^p` (via
  ghost components);
* `DRW.FrobeniusPD.fnui`: the map `Fν : W(S) → M` defined by
  `Fν(ξ) = [ξ₀]^{p-1}·ν([ξ₀]) + ν(ρ)`.
-/

noncomputable section

open scoped BigOperators

namespace DRW

namespace FrobeniusPD

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector MvPolynomial

/-! ## The Teichmüller decomposition -/

/-- The tail of a Witt vector: the unique `ρ` with
`ξ = [ξ.coeff 0] + V(ρ)`. -/
noncomputable def wittTail {S : Type*} [CommRing S] (ξ : WittVector p S) : WittVector p S :=
  WittVector.mk p (fun i => ξ.coeff (i + 1))

omit hp in
@[simp]
lemma wittTail_coeff {S : Type*} [CommRing S] (ξ : WittVector p S) (i : ℕ) :
    (wittTail p ξ).coeff i = ξ.coeff (i + 1) :=
  rfl

/-- The Teichmüller decomposition: `ξ = [ξ₀] + V(tail ξ)`.  Proved via
`coeff_add_of_disjoint`: `[ξ₀]` is supported only in degree `0` and
`V(tail ξ)` has zero constant coefficient, so the Witt addition is
coefficientwise here. -/
lemma witt_decomposition {S : Type*} [CommRing S] (ξ : WittVector p S) :
    ξ = teichmuller p (ξ.coeff 0) + verschiebung (wittTail p ξ) := by
  ext n
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => simp [teichmuller_coeff_zero, verschiebung_coeff_zero]
    | succ k =>
        simp [wittTail_coeff, verschiebung_coeff_succ,
          teichmuller_coeff_pos p (ξ.coeff 0) (k + 1) (Nat.succ_pos k)]
  · intro n
    by_cases hn : n = 0
    · right
      rw [hn]
      simp [verschiebung_coeff_zero]
    · left
      exact teichmuller_coeff_pos p (ξ.coeff 0) n (Nat.pos_of_ne_zero hn)

@[simp]
lemma wittTail_verschiebung {S : Type*} [CommRing S] (η : WittVector p S) :
    wittTail p (verschiebung η) = η := by
  ext i
  simp [wittTail_coeff, verschiebung_coeff_succ]

/-- The tail of a Teichmüller element vanishes: `tail [a] = 0`. -/
lemma wittTail_teichmuller {S : Type*} [CommRing S] (a : S) :
    wittTail p (teichmuller p a) = 0 := by
  ext i
  rw [wittTail_coeff]
  rw [teichmuller_coeff_pos p a (i + 1) (Nat.succ_pos i)]
  simp

/-! ## Polynomial-function instances for `teichmuller` (needed for
`frobenius_teichmuller` via the ghost-component framework) -/

/-- `x ↦ [x₀]` is a polynomial function of the Witt vector `x`. -/
instance teichmullerIsPoly : IsPoly p (fun {R} [CommRing R] (x : WittVector p R) =>
    teichmuller p (x.coeff 0)) :=
  ⟨⟨fun n => if n = 0 then X 0 else 0, by
    intro R _Rcr x
    funext n
    by_cases hn : n = 0
    · subst n
      simp [teichmuller_coeff_zero, aeval_X]
    · simp [hn]
      rw [teichmuller_coeff_pos p (x.coeff 0) n (Nat.pos_of_ne_zero hn)]⟩⟩

/-- `x ↦ [(x₀)^m]` is a polynomial function of the Witt vector `x`. -/
instance teichmullerPowIsPoly (m : ℕ) :
    IsPoly p (fun {R} [CommRing R] (x : WittVector p R) =>
      teichmuller p ((x.coeff 0) ^ m)) :=
  ⟨⟨fun n => if n = 0 then X 0 ^ m else 0, by
    intro R _Rcr x
    funext n
    by_cases hn : n = 0
    · subst n
      rw [teichmuller_coeff_zero p ((x.coeff 0) ^ m)]
      simp
    · rw [teichmuller_coeff_pos p ((x.coeff 0) ^ m) n (Nat.pos_of_ne_zero hn)]
      simp [hn]⟩⟩

/-- Frobenius of the Teichmüller lift is the `p`-th power: `F([r]) = [r]^p`. -/
lemma frobenius_teichmuller {S : Type u} [CommRing S] (r : S) :
    frobenius (teichmuller p r) = (teichmuller p r) ^ p := by
  have hL : IsPoly p (fun {R} [CommRing R] (x : WittVector p R) =>
      frobenius (teichmuller p (x.coeff 0))) :=
    IsPoly.comp (hg := frobenius_isPoly p) (hf := teichmullerIsPoly p)
  have hR : IsPoly p (fun {R} [CommRing R] (x : WittVector p R) =>
      teichmuller p ((x.coeff 0) ^ p)) :=
    teichmullerPowIsPoly p p
  have hpoly : ∀ (R : Type u) [CommRing R] (x : WittVector p R),
      frobenius (teichmuller p (x.coeff 0)) = teichmuller p ((x.coeff 0) ^ p) := by
    intro R _Rcr x
    ghost_calc x
    ghost_simp [ghostComponent_teichmuller, pow_mul, pow_succ', mul_comm]
  have hmain : frobenius (teichmuller p r) = teichmuller p (r ^ p) := by
    simpa using (hpoly S (teichmuller p r))
  calc
    frobenius (teichmuller p r) = teichmuller p (r ^ p) := hmain
    _ = (teichmuller p r) ^ p := by rw [map_pow]

/-! ## Lemma 4.10: the map `Fν` -/

/-- The map `Fν : W(S) → M` of Lemma 4.10 (LZ 1.1):
`Fν(ξ) = [ξ₀]^{p-1}·ν([ξ₀]) + ν(ρ)`, where `ξ = [ξ₀] + Vρ`. -/
noncomputable def fnui {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ : WittVector p S) : M :=
  (teichmuller p (ξ.coeff 0)) ^ (p - 1) • ν.toDerivation (teichmuller p (ξ.coeff 0)) +
    ν.toDerivation (wittTail p ξ)

end FrobeniusPD

end DRW
