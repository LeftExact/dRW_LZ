import MyProject.dRW_LZ.PDDerivation
import MyProject.dRW_LZ.PDDeRham
import MyProject.dRW_LZ.DividedPowers
import MyProject.dRW_LZ.WittTail
import MyProject.dRW_LZ.FrobeniusPDAdd

universe u

/-!
# Frobenius on PD-differentials (Section 4 of `dRW_following_LZ.pdf`)

This file formalizes the Frobenius construction on PD-differentials
following Langer–Zink §1.1: Lemma 4.10, Proposition 4.11, and Corollary
4.12 of the notes (`fnui_nuF`, `fnui_isPDDerivation`,
`F_on_PD_differentials`).

The *key Witt-ring identity (4.4)* of Step 1 of Proposition 4.11 is
proved in `MyProject/dRW_LZ/KeyIdentity.lean` (multinomial theorem over
three variables, `p | p!/(i!j!k!)` for `p` prime, the multiplied identity
`keyIdentity_mul`, and the identity `keyIdentity_of_torsionFree` for
`p`-torsion-free base rings).

The *pure Witt-vector basics* — the Teichmüller decomposition
(`wittTail`, `witt_decomposition`), `F([r]) = [r]^p`
(`frobenius_teichmuller`), and the definition of `Fν` (`fnui`) — live in
`MyProject/dRW_LZ/WittTail.lean` (shared with `KeyIdentity.lean` and
`FrobeniusPDAdd.lean`).

## Main declarations

* `DRW.FrobeniusPD.fnui_V`, `fnui_teichmuller`, `fnui_nsmul_V` — the
  defining behavior of `Fν` on Verschiebung- and Teichmüller-elements,
  proved;
* `DRW.FrobeniusPD.fnui_nuF` — **Lemma 4.10** (`ν(Fξ) = p·Fν(ξ)`), proved;
* `DRW.FrobeniusPD.fnui_alphaP_pd` — the `p`-th divided-power condition
  for `Fν` (eq. (4.5) of the notes, the core of Proposition 4.11), proved
  using `alphaP_verschiebung`;
* `DRW.FrobeniusPD.fnui_add` — additivity of `Fν` (the additivity part
  of Proposition 4.11), **proved** in
  `MyProject/dRW_LZ/FrobeniusPDAdd.lean` via the key Witt-ring identity
  (4.4) and Step 2 of the notes' proof;
* `DRW.FrobeniusPD.fnui_mul` — the **Leibniz rule** for `Fν` (the
  Leibniz part of Proposition 4.11): with the `M[F]`-module structure,
  `Fν(ξη) = F(ξ)·Fν(η) + F(η)·Fν(ξ)`, proved from the Witt
  multiplication formulas `[x]·Vσ = V([x]^p·σ)`, `Vρ·Vσ = p·V(ρσ)`
  (Prop 3.7(iv) of the notes);
* `DRW.FrobeniusPD.fnui_gamma` — the **PD-condition** for `Fν` at every
  level: `Fν(γ_{n+1}(Vξ)) = F(γ_n(Vξ))·ν(ξ)`;
* `DRW.FrobeniusPD.fnui_isPDDerivation` — **Proposition 4.11** (LZ
  Prop 1.3): `Fν` is again a `W(R)`-linear PD-derivation, into `M[F]`
  (restriction of scalars along `F`);
* `F_on_PD_differentials` — **Corollary 4.12, proved**: the twisted
  PD-derivation `Fν` of Proposition 4.11 descends through the universal
  property of `Ω¹_{W(S)/ℤ,γ}` to a map
  `F : PDDifferential ℤ (verschiebungIdealPD p S hZ) → …` satisfying
  `F(dVη) = dη` and `F(d[a]) = [a]^{p-1}·d[a]`.

## Base ring

The LZ setup fixes a morphism `R → S` of `ℤ_(p)`-algebras and considers
`W(R)`-linear PD-derivations `ν : W(S) → M`.  The identities below are
*purely algebraic*: linearity over the base ring is never used in the
proofs (only additivity, the Leibniz rule, and the PD-condition of `ν`),
and continuity/discreteness of `M` are framework conditions not needed
either.  We therefore state the results for a `ℤ`-linear PD-derivation
`ν : PDDerivation ℤ (𝕎 S) M γ` with respect to the canonical PD-structure
`verschiebungIdealPD p S hZ` of Lemma 3.9 on the Verschiebung ideal
`V·𝕎(S)` — a strictly weaker hypothesis, so every LZ derivation is covered.

The `hZ` hypothesis (`∀ n, Nat.Coprime p n → IsUnit (n : S)`) is exactly
the `ℤ_(p)`-algebra condition needed for `verschiebungIdealPD`.
-/

noncomputable section

set_option maxHeartbeats 400000

open scoped BigOperators

namespace DRW

namespace FrobeniusPD

variable (p : ℕ) [hp : Fact p.Prime]

open WittVector MvPolynomial

/-! ## Lemma 4.10: the map Fν and `ν(Fξ) = p·Fν(ξ)` -/

/-- `Fν` on a Verschiebung element: `Fν(Vη) = ν(η)`. -/
lemma fnui_V {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (η : WittVector p S) :
    fnui p hZ ν (verschiebung η) = ν.toDerivation η := by
  unfold fnui
  rw [wittTail_verschiebung]
  have hc0 : (verschiebung η).coeff 0 = 0 := by simp [verschiebung_coeff_zero]
  have hp1 : p - 1 ≠ 0 := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
    omega
  have hfirst : (teichmuller p ((verschiebung η).coeff 0)) ^ (p - 1) •
      ν.toDerivation (teichmuller p ((verschiebung η).coeff 0)) = 0 := by
    rw [hc0, teichmuller_zero, map_zero]
    simp [zero_pow hp1]
  rw [hfirst]
  simp

/-- `Fν` on a Teichmüller element: `Fν([a]) = [a]^{p-1}·ν([a])`. -/
lemma fnui_teichmuller {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (a : S) :
    fnui p hZ ν (teichmuller p a) =
      (teichmuller p a) ^ (p - 1) • ν.toDerivation (teichmuller p a) := by
  unfold fnui
  rw [wittTail_teichmuller]
  simp [map_zero]

/-- `Fν` of a scalar multiple of a Verschiebung element:
`Fν(n·Vη) = n·ν(η)`.  Used to evaluate `Fν` on `αₚ(Vξ) = p^{p-2}V(ξ^p)`. -/
lemma fnui_nsmul_V {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (n : ℕ) (η : WittVector p S) :
    fnui p hZ ν (n • verschiebung η) = n • ν.toDerivation η := by
  rw [← map_nsmul verschiebung n η]
  rw [fnui_V]
  rw [map_nsmul]

/-- **Lemma 4.10** (LZ 1.1): for a PD-derivation `ν`, the map `Fν` of
`fnui` satisfies `ν(Fξ) = p·Fν(ξ)` for all `ξ`.  (The notes state this for
a continuous `W(R)`-linear `ν` into a discrete module; continuity and
linearity over the base ring are not used in the proof.) -/
theorem fnui_nuF {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ : WittVector p S) :
    ν.toDerivation (frobenius ξ) = p • fnui p hZ ν ξ := by
  let x : S := ξ.coeff 0
  let ρ : WittVector p S := wittTail p ξ
  have hdec : ξ = teichmuller p x + verschiebung ρ := by
    simpa [x, ρ] using (witt_decomposition p ξ)
  have hF : frobenius ξ = (teichmuller p x) ^ p + p • ρ := by
    rw [hdec]
    rw [map_add]
    rw [frobenius_teichmuller p x]
    rw [frobenius_verschiebung]
    simpa [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  calc
    ν.toDerivation (frobenius ξ)
        = ν.toDerivation ((teichmuller p x) ^ p + p • ρ) := by rw [hF]
    _ = ν.toDerivation ((teichmuller p x) ^ p) + ν.toDerivation (p • ρ) := by rw [map_add]
    _ = p • ((teichmuller p x) ^ (p - 1) • ν.toDerivation (teichmuller p x)) +
          p • ν.toDerivation ρ := by
        rw [Derivation.leibniz_pow]
        rw [map_nsmul]
    _ = p • fnui p hZ ν ξ := by
        unfold fnui
        simp [x, ρ]

/- A linear map commuting with the underlying PD-derivations also commutes
   with the Lemma 4.10 construction. -/
theorem fnui_map_linear {S : Type*} [CommRing S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (WittVector p S) M] [Module (WittVector p S) N]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (f : M →ₗ[WittVector p S] N)
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (μ : PDDerivation ℤ (verschiebungIdealPD p S hZ) N)
    (hν : ∀ z : WittVector p S,
      f (ν.toDerivation z) = μ.toDerivation z)
    (ξ : WittVector p S) :
    f (fnui p hZ ν ξ) = fnui p hZ μ ξ := by
  unfold fnui
  rw [f.map_add, f.map_smul, hν, hν]

/-! ## Proposition 4.11: the `p`-th divided-power condition for `Fν` -/

/-- **The `p`-th divided-power condition for `Fν`** (eq. (4.5) of the
notes, the core of Proposition 4.11), in the `αₚ = (p-1)!·γₚ` form:

`Fν(αₚ(Vξ)) = p^{p-1}·ξ^{p-1}·ν(ξ)`.

Indeed `Fν(αₚ(Vξ)) = Fν(p^{p-2}V(ξ^p))` (Corollary 3.10,
`alphaP_verschiebung`) `= p^{p-2}ν(ξ^p)` (`fnui_nsmul_V`) and
`ν(ξ^p) = p·ξ^{p-1}ν(ξ)` (Leibniz rule). -/
theorem fnui_alphaP_pd {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ : WittVector p S) :
    fnui p hZ ν (alphaP p (verschiebungIdealPD p S hZ) ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) =
      (p ^ (p - 1) : ℕ) • (ξ ^ (p - 1) • ν.toDerivation ξ) := by
  rw [alphaP_verschiebung p S hZ ξ]
  rw [fnui_nsmul_V p hZ ν (p ^ (p - 2)) (ξ ^ p)]
  rw [Derivation.leibniz_pow]
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
  have hsub : p - 2 + 1 = p - 1 := by omega
  rw [← mul_nsmul']
  rw [← pow_succ]
  rw [hsub]

/-! ## The Leibniz rule for `Fν` (Proposition 4.11) -/

/-- `w·V(x) = V(x·F(w))`: moving a Witt vector past `V` applies Frobenius
(the projection formula `verschiebung_mul_frobenius` in commutated form). -/
lemma mul_verschiebung {S : Type*} [CommRing S] (w x : WittVector p S) :
    w * verschiebung x = verschiebung (x * frobenius w) := by
  rw [mul_comm]
  rw [← WittVector.verschiebung_mul_frobenius x w]

/-- The Witt multiplication formula `[a]·V(σ) = V([a]^p·σ)` (Prop 3.7(iv)
of the notes). -/
lemma teichmuller_mul_verschiebung {S : Type*} [CommRing S] (a : S)
    (σ : WittVector p S) :
    teichmuller p a * verschiebung σ = verschiebung ((teichmuller p a) ^ p * σ) := by
  rw [mul_verschiebung]
  rw [frobenius_teichmuller p a]
  rw [mul_comm]

/-- The tail of a product: for `ξ = [x] + Vρ`, `η = [y] + Vσ`,
`tail(ξη) = [x]^p·σ + [y]^p·ρ + p·(ρσ)`.  Proved from the Witt
multiplication formulas `[x]·Vσ = V([x]^p·σ)`, `Vρ·Vσ = p·V(ρσ)`. -/
lemma wittTail_mul {S : Type*} [CommRing S] (ξ η : WittVector p S) :
    wittTail p (ξ * η) =
      (teichmuller p (ξ.coeff 0)) ^ p * wittTail p η +
        (teichmuller p (η.coeff 0)) ^ p * wittTail p ξ +
          p • (wittTail p ξ * wittTail p η) := by
  let x : S := ξ.coeff 0
  let y : S := η.coeff 0
  let ρ : WittVector p S := wittTail p ξ
  let σ : WittVector p S := wittTail p η
  have hdecξ : ξ = teichmuller p x + verschiebung ρ := by
    simpa [x, ρ] using (witt_decomposition p ξ)
  have hdecη : η = teichmuller p y + verschiebung σ := by
    simpa [y, σ] using (witt_decomposition p η)
  have hc0 : (ξ * η).coeff 0 = x * y := by
    change WittVector.constantCoeff (p := p) (R := S) (ξ * η) = x * y
    rw [map_mul]
    simp [x, y]
  have hmul : ξ * η = teichmuller p (x * y) + verschiebung
      ((teichmuller p x) ^ p * σ + (teichmuller p y) ^ p * ρ + p • (ρ * σ)) := by
    rw [hdecξ, hdecη]
    calc
      (teichmuller p x + verschiebung ρ) * (teichmuller p y + verschiebung σ)
          = teichmuller p x * teichmuller p y + teichmuller p x * verschiebung σ +
              verschiebung ρ * teichmuller p y + verschiebung ρ * verschiebung σ := by ring
      _ = teichmuller p (x * y) + verschiebung ((teichmuller p x) ^ p * σ) +
            verschiebung ((teichmuller p y) ^ p * ρ) + p • verschiebung (ρ * σ) := by
            rw [← map_mul (teichmuller (p := p) (R := S))]
            rw [teichmuller_mul_verschiebung p x σ]
            rw [mul_comm (verschiebung ρ) (teichmuller p y)]
            rw [teichmuller_mul_verschiebung p y ρ]
            rw [LocalIdentities.verschiebung_mul_verschiebung ρ σ]
      _ = teichmuller p (x * y) + verschiebung
            ((teichmuller p x) ^ p * σ + (teichmuller p y) ^ p * ρ + p • (ρ * σ)) := by
            simp only [map_add, map_nsmul]
            abel
  apply WittVector.verschiebung_injective p S
  have hdec := witt_decomposition p (ξ * η)
  rw [hc0] at hdec
  rw [hdec] at hmul
  exact add_left_cancel hmul

/-- The Frobenius of a Witt vector in terms of the Teichmüller
decomposition: `F(ξ) = [ξ₀]^p + p·(tail ξ)`. -/
lemma frobenius_decomp {S : Type*} [CommRing S] (ξ : WittVector p S) :
    frobenius ξ = (teichmuller p (ξ.coeff 0)) ^ p + p • wittTail p ξ := by
  conv_lhs => rw [witt_decomposition p ξ]
  rw [map_add]
  rw [frobenius_teichmuller p (ξ.coeff 0)]
  rw [frobenius_verschiebung]
  simp [nsmul_eq_mul, mul_comm]

private lemma pow_mul_left_pow {S : Type*} [CommRing S] (a b : WittVector p S) :
    (a * b) ^ (p - 1) * a = a ^ p * b ^ (p - 1) := by
  rw [mul_pow]
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
  have hp : p - 1 + 1 = p := by omega
  have hpow : a ^ (p - 1) * a = a ^ p := by
    rw [← pow_succ]
    exact congrArg (fun n : ℕ => a ^ n) hp
  calc
    a ^ (p - 1) * b ^ (p - 1) * a = (a ^ (p - 1) * a) * b ^ (p - 1) := by ring
    _ = a ^ p * b ^ (p - 1) := by rw [hpow]

private lemma pow_mul_right_pow {S : Type*} [CommRing S] (a b : WittVector p S) :
    (a * b) ^ (p - 1) * b = a ^ (p - 1) * b ^ p := by
  rw [mul_pow]
  have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
  have hp : p - 1 + 1 = p := by omega
  have hpow : b ^ (p - 1) * b = b ^ p := by
    rw [← pow_succ]
    exact congrArg (fun n : ℕ => b ^ n) hp
  calc
    a ^ (p - 1) * b ^ (p - 1) * b = a ^ (p - 1) * (b ^ (p - 1) * b) := by ring
    _ = a ^ (p - 1) * b ^ p := by rw [hpow]

/-- `Fν(1) = 0`: a derivation kills the identity. -/
lemma fnui_one {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M) :
    fnui p hZ ν 1 = 0 := by
  unfold fnui
  have hc0 : (1 : WittVector p S).coeff 0 = 1 := by simp
  have htail : wittTail p (1 : WittVector p S) = 0 := by
    ext i
    simp [wittTail_coeff]
  rw [hc0, htail]
  simp [map_one_eq_zero]

/-- **The Leibniz rule for `Fν`** (the Leibniz part of Proposition 4.11):
with the `M[F]`-module structure, `Fν(ξη) = F(ξ)·Fν(η) + F(η)·Fν(ξ)`.

Proved by expanding `ξη` via the Witt multiplication formulas
`[x]·Vσ = V([x]^p·σ)`, `Vρ·Vσ = p·V(ρσ)` (Prop 3.7(iv) of the notes) and
matching the four `ν([x])`, `ν([y])`, `ν(ρ)`, `ν(σ)` coefficients. -/
theorem fnui_mul {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ η : WittVector p S) :
    fnui p hZ ν (ξ * η) =
      frobenius ξ • fnui p hZ ν η + frobenius η • fnui p hZ ν ξ := by
  let x : S := ξ.coeff 0
  let y : S := η.coeff 0
  let ρ : WittVector p S := wittTail p ξ
  let σ : WittVector p S := wittTail p η
  let mξx : M := ν.toDerivation (teichmuller p x)
  let mηy : M := ν.toDerivation (teichmuller p y)
  let mρ : M := ν.toDerivation ρ
  let mσ : M := ν.toDerivation σ
  have hc0 : (ξ * η).coeff 0 = x * y := by
    change WittVector.constantCoeff (p := p) (R := S) (ξ * η) = x * y
    rw [map_mul]
    simp [x, y]
  have htail : wittTail p (ξ * η) =
      (teichmuller p x) ^ p * σ + (teichmuller p y) ^ p * ρ + p • (ρ * σ) := by
    simpa [x, y, ρ, σ] using (wittTail_mul p ξ η)
  have hFξ : frobenius ξ = (teichmuller p x) ^ p + p • ρ := by
    simpa [x, ρ] using (frobenius_decomp p ξ)
  have hFη : frobenius η = (teichmuller p y) ^ p + p • σ := by
    simpa [y, σ] using (frobenius_decomp p η)
  have hνxy : ν.toDerivation (teichmuller p (x * y)) =
      (teichmuller p x) • mηy + (teichmuller p y) • mξx := by
    rw [map_mul]
    rw [Derivation.leibniz]
  have hνT : ν.toDerivation
      ((teichmuller p x) ^ p * σ + (teichmuller p y) ^ p * ρ + p • (ρ * σ)) =
      (teichmuller p x) ^ p • mσ + ((p • σ) * (teichmuller p x) ^ (p - 1)) • mξx +
        (teichmuller p y) ^ p • mρ + ((p • ρ) * (teichmuller p y) ^ (p - 1)) • mηy +
          (p • ρ) • mσ + (p • σ) • mρ := by
    rw [map_add, map_add, map_nsmul]
    rw [Derivation.leibniz]
    rw [Derivation.leibniz_pow]
    simp [mξx, mηy, mρ, mσ]
    conv_lhs =>
      repeat rw [← Nat.cast_smul_eq_nsmul (R := WittVector p S)]
    repeat rw [← mul_smul]
    rw [mul_comm σ (p : WittVector p S)]
    rw [mul_comm ρ (p : WittVector p S)]
    repeat rw [← nsmul_eq_mul]
    abel
  have hfnui_prod : fnui p hZ ν (ξ * η) =
      (teichmuller p (x * y)) ^ (p - 1) • ν.toDerivation (teichmuller p (x * y)) +
        ν.toDerivation ((teichmuller p x) ^ p * σ + (teichmuller p y) ^ p * ρ + p • (ρ * σ)) := by
    unfold fnui
    rw [hc0, htail]
  let Can : M :=
    ((teichmuller p x) ^ p * (teichmuller p y) ^ (p - 1)) • mηy +
      ((p • ρ) * (teichmuller p y) ^ (p - 1)) • mηy +
        ((teichmuller p x) ^ (p - 1) * (teichmuller p y) ^ p) • mξx +
          ((p • σ) * (teichmuller p x) ^ (p - 1)) • mξx +
            (teichmuller p x) ^ p • mσ + (p • ρ) • mσ +
              (teichmuller p y) ^ p • mρ + (p • σ) • mρ
  have hLHS : fnui p hZ ν (ξ * η) = Can := by
    rw [hfnui_prod]
    rw [hνxy]
    rw [smul_add]
    repeat rw [← mul_smul]
    rw [map_mul]
    rw [pow_mul_left_pow p (teichmuller p x) (teichmuller p y)]
    rw [pow_mul_right_pow p (teichmuller p x) (teichmuller p y)]
    rw [hνT]
    unfold Can
    abel
  have hRHS : frobenius ξ • fnui p hZ ν η + frobenius η • fnui p hZ ν ξ = Can := by
    rw [hFξ, hFη]
    unfold fnui
    simp only [mξx, mηy, mρ, mσ, x, y, ρ, σ]
    repeat rw [smul_add]
    repeat rw [add_smul]
    repeat rw [← mul_smul]
    rw [mul_comm ((teichmuller p y) ^ p) ((teichmuller p x) ^ (p - 1))]
    unfold Can
    dsimp [mξx, mηy, mρ, mσ, x, y, ρ, σ] at *
    simp only [nsmul_eq_mul] at *
    abel_nf
  calc
    fnui p hZ ν (ξ * η) = Can := hLHS
    _ = frobenius ξ • fnui p hZ ν η + frobenius η • fnui p hZ ν ξ := hRHS.symm

/-! ## The PD-condition for `Fν` at every level -/

/-- A derivation kills the inverse of a unit whose value it kills:
if `ν(u) = 0` for a unit `u` then `ν(u⁻¹) = 0`. -/
lemma nu_unit_inv {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (u : (WittVector p S)ˣ)
    (hu : ν.toDerivation (u : WittVector p S) = 0) :
    ν.toDerivation (↑(u⁻¹ : (WittVector p S)ˣ) : WittVector p S) = 0 := by
  have h1 : ν.toDerivation ((u : WittVector p S) * (↑(u⁻¹) : WittVector p S)) = 0 := by
    rw [Units.mul_inv u]
    simp
  have hleib := (Derivation.leibniz (D := ν.toDerivation)
    (a := (u : WittVector p S)) (b := (↑(u⁻¹) : WittVector p S)))
  have huinv : (u : WittVector p S) • ν.toDerivation (↑(u⁻¹) : WittVector p S) = 0 := by
    rw [← h1]
    rw [hleib]
    rw [hu]
    simp
  calc
    ν.toDerivation (↑(u⁻¹) : WittVector p S)
        = 1 • ν.toDerivation (↑(u⁻¹) : WittVector p S) := by simp
    _ = ((↑(u⁻¹) : WittVector p S) * (u : WittVector p S)) •
          ν.toDerivation (↑(u⁻¹) : WittVector p S) := by
            simpa [Units.inv_mul]
    _ = (↑(u⁻¹) : WittVector p S) •
          ((u : WittVector p S) • ν.toDerivation (↑(u⁻¹) : WittVector p S)) := by
            rw [mul_smul]
    _ = (↑(u⁻¹) : WittVector p S) • 0 := by rw [huinv]
    _ = 0 := by simp

/-- The coefficient `cW r` is a constant: `ν(cW r) = 0`. -/
lemma nu_cW {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (r : ℕ) :
    ν.toDerivation (cW p hZ r) = 0 := by
  unfold cW
  rw [map_nsmul]
  have hu : ν.toDerivation (↑(unitW p hZ r : (WittVector p S)ˣ) : WittVector p S) = 0 := by
    rw [unitW_val]
    simp
  rw [nu_unit_inv p hZ ν (unitW p hZ r) hu]
  simp

/-- Frobenius fixes the unit `unitW r = (M r : 𝕎 S)`. -/
lemma frobenius_unitW {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) (r : ℕ) :
    frobenius (↑(unitW p hZ r : (WittVector p S)ˣ) : WittVector p S) = ↑(unitW p hZ r) := by
  rw [unitW_val]
  simp

/-- Frobenius fixes the coefficient `cW r` (it is built from integer
constants and their inverses). -/
lemma frobenius_cW {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) (r : ℕ) :
    frobenius (cW p hZ r) = cW p hZ r := by
  unfold cW
  rw [map_nsmul]
  have hmapu : Units.map (frobenius (p := p) (R := S)) (unitW p hZ r) = unitW p hZ r := by
    apply Units.ext
    change frobenius (↑(unitW p hZ r : (WittVector p S)ˣ) : WittVector p S) = ↑(unitW p hZ r)
    exact frobenius_unitW p hZ r
  have hmap : frobenius (↑((unitW p hZ r)⁻¹ : (WittVector p S)ˣ) : WittVector p S) =
      ↑((unitW p hZ r)⁻¹ : (WittVector p S)ˣ) := by
    let f : WittVector p S →* WittVector p S :=
      (WittVector.frobenius (p := p) (R := S) : WittVector p S →+* WittVector p S)
    change (↑(Units.map f ((unitW p hZ r)⁻¹) : (WittVector p S)ˣ) : WittVector p S) =
      ↑((unitW p hZ r)⁻¹ : (WittVector p S)ˣ)
    rw [map_inv (Units.map f) (unitW p hZ r)]
    rw [hmapu]
  rw [hmap]

/-- `(r+1)·cW(r) = p·cW(r-1)` for `r ≥ 1`: the coefficient identity
`p·cW(r-1)·cW(0) = (r+1)·cW(r)` (from `coeff_mul_identity` with `s = 0`). -/
lemma cW_succ {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) (r : ℕ) (hr : 1 ≤ r) :
    ((r + 1 : ℕ) : WittVector p S) * cW p hZ r = (p : WittVector p S) * cW p hZ (r - 1) := by
  have h := coeff_mul_identity p hZ (r - 1) 0
  have h1 : (r - 1) + 0 + 2 = r + 1 := by omega
  have h2 : (r - 1) + 1 = r := by omega
  rw [h1, h2] at h
  rw [cW_zero] at h
  have hch : (Nat.choose (r + 1) r : WittVector p S) = ((r + 1 : ℕ) : WittVector p S) := by
    rw [← Nat.choose_symm (by omega : r ≤ r + 1)]
    rw [show r + 1 - r = 1 by omega]
    rw [Nat.choose_one_right]
  rw [hch] at h
  rw [mul_one] at h
  exact h.symm

/-- **The PD-condition for `Fν` at every level**: for `ξ ∈ 𝕎 S` and all
`n`, `Fν(γ_{n+1}(Vξ)) = F(γ_n(Vξ))·ν(ξ)` (with the original `𝕎 S`-module
structure on `M`).  This is the `pd` condition of Proposition 4.11; it
follows from the closed form `γ_r(Vξ) = cW(r-1)·V(ξ^r)`, the identities
`F(cW r) = cW r` and `ν(cW r) = 0`, `F V = p`, and the coefficient
identity `(r+1)·cW(r) = p·cW(r-1)`. -/
lemma fnui_gamma {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M)
    (ξ : WittVector p S) (n : ℕ) :
    fnui p hZ ν (gammaVerschiebung p hZ (n + 1) ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) =
      frobenius (gammaVerschiebung p hZ n ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) • ν.toDerivation ξ := by
  by_cases hn : n = 0
  · subst n
    rw [gammaVerschiebung_one, gammaVerschiebung_zero]
    rw [fnui_V]
    simp
  · have hγp : gammaVerschiebung p hZ (n + 1) ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩ =
        cW p hZ n * verschiebung (ξ ^ (n + 1)) := by
      rw [gammaVerschiebung]
      simp only [dite_eq_right (by omega : n + 1 ≠ 0)]
      rw [rep_verschiebung]
      rw [show n + 1 - 1 = n by omega]
    have hγ : gammaVerschiebung p hZ n ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩ =
        cW p hZ (n - 1) * verschiebung (ξ ^ n) := by
      rw [gammaVerschiebung]
      simp only [dite_eq_right hn]
      rw [rep_verschiebung]
    have hL : fnui p hZ ν (gammaVerschiebung p hZ (n + 1) ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) =
        ((cW p hZ n * ((n + 1 : ℕ) : WittVector p S)) * ξ ^ n) • ν.toDerivation ξ := by
      rw [hγp]
      rw [mul_verschiebung]
      rw [frobenius_cW p hZ n]
      rw [fnui_V]
      rw [Derivation.leibniz]
      rw [nu_cW p hZ ν n]
      simp
      rw [← Nat.cast_smul_eq_nsmul (R := WittVector p S)]
      rw [← mul_smul]
      rw [← mul_smul]
      rw [Nat.cast_add]
      rw [Nat.cast_one]
    have hR : frobenius (gammaVerschiebung p hZ n ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) • ν.toDerivation ξ =
        (((p : WittVector p S) * cW p hZ (n - 1)) * ξ ^ n) • ν.toDerivation ξ := by
      rw [hγ]
      rw [map_mul]
      rw [frobenius_cW p hZ (n - 1)]
      rw [frobenius_verschiebung]
      apply congrArg (fun s : WittVector p S => s • ν.toDerivation ξ)
      ring
    rw [hL, hR]
    apply congrArg (fun s : WittVector p S => s • ν.toDerivation ξ)
    calc
      (cW p hZ n * ((n + 1 : ℕ) : WittVector p S)) * ξ ^ n
          = (((n + 1 : ℕ) : WittVector p S) * cW p hZ n) * ξ ^ n := by ring
      _ = ((p : WittVector p S) * cW p hZ (n - 1)) * ξ ^ n := by
          rw [cW_succ p hZ n (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))]

/-- `Fν(0) = 0`: a derivation kills zero. -/
lemma fnui_zero {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M) :
    fnui p hZ ν 0 = 0 := by
  unfold fnui
  have hp1 : p - 1 ≠ 0 := by
    have hp2 : 2 ≤ p := Nat.Prime.two_le hp.out
    omega
  have htail : wittTail p (0 : WittVector p S) = 0 := by
    rw [show (0 : WittVector p S) = teichmuller p (0 : S) by
      exact (teichmuller_zero (p := p)).symm]
    simpa using (wittTail_teichmuller p (0 : S))
  rw [htail]
  simp [zero_pow hp1, map_zero, teichmuller_zero]

/-! ## Proposition 4.11: `Fν` is a PD-derivation into `M[F]` -/

/-- The `M[F]`-module structure on `M` (restriction of scalars along
`F : W(S) → W(S)`), used in the statement of Proposition 4.11. -/
@[reducible] noncomputable def fnuiModule (S : Type*) [CommRing S]
    (M : Type*) [AddCommGroup M] [Module (WittVector p S) M] :
    Module (WittVector p S) M :=
  { Module.compHom M (WittVector.frobenius (p := p) (R := S)) with
    smul := fun r x => frobenius r • x }

/-- The `M[F]`-module structure on the PD-differentials (restriction of
scalars along `F`), used in the statement of Corollary 4.12. -/
noncomputable def fnuiOmegaModule (S : Type*) [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) :
    Module (WittVector p S) (PDDifferential ℤ (verschiebungIdealPD p S hZ)) :=
  Module.compHom (PDDifferential ℤ (verschiebungIdealPD p S hZ))
    (WittVector.frobenius (p := p) (R := S))

/-- **Proposition 4.11** (LZ Prop 1.3) — `Fν` is again a
`W(R)`-linear PD-derivation, into `M[F]` (restriction of scalars along
`F : W(S) → W(S)`).

The underlying map is `fnui` (Lemma 4.10); additivity is `fnui_add`
(Step 2 of the notes' proof, `FrobeniusPDAdd.lean`), the Leibniz rule is
`fnui_mul`, and the PD-condition at every level is `fnui_gamma`. -/
theorem fnui_isPDDerivation {S : Type*} [CommRing S]
    {M : Type*} [AddCommGroup M] [instMod : Module (WittVector p S) M]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S))
    (ν : PDDerivation ℤ (verschiebungIdealPD p S hZ) M) :
    ∃ D : @PDDerivation (WittVector p S) _ ℤ _ _
        (verschiebungIdeal p S) (verschiebungIdealPD p S hZ) M _ (fnuiModule p S M) _,
      ∀ ξ : WittVector p S,
        (@PDDerivation.toDerivation (WittVector p S) _ ℤ _ _
          (verschiebungIdeal p S) (verschiebungIdealPD p S hZ) M _ (fnuiModule p S M) _ D) ξ =
          @fnui p hp S _ M _ instMod hZ ν ξ := by
  -- Build D : the PD-derivation `Fν`, living in the Frobenius-twisted module
  -- `fnuiModule p S M` (restriction of scalars along `F`).  The `letI` must
  -- be *inside* the proof body so that the structure literal is elaborated
  -- with the twisted module as the ambient `Module B M` instance; the plain
  -- instance `instMod` is what every `fnui_*` lemma is stated under, so all
  -- of them are applied with `instMod` spelled out explicitly.
  letI : Module (WittVector p S) M := fnuiModule p S M
  refine ⟨?_, ?_⟩
  · refine {
      toDerivation := {
        toLinearMap := {
          toFun := @fnui p hp S _ M _ instMod hZ ν
          map_add' := fun x y => @fnui_add p hp S _ M _ instMod hZ ν x y
          map_smul' := fun z x =>
            ({ toFun := @fnui p hp S _ M _ instMod hZ ν
               map_zero' := @fnui_zero p hp S _ M _ instMod hZ ν
               map_add' := fun x y => @fnui_add p hp S _ M _ instMod hZ ν x y } :
              WittVector p S →+ M).map_zsmul z x
        }
        map_one_eq_zero' := by exact @fnui_one p hp S _ M _ instMod hZ ν
        leibniz' := fun a b => by
          -- `fnui_mul` is the (twisted) Leibniz rule: its RHS is
          -- `frobenius a • x + frobenius b • y` under `instMod`, which is
          -- definitionally `a • x + b • y` under the reducible `fnuiModule`.
          exact @fnui_mul p hp S _ M _ instMod hZ ν a b
      }
      pd := by
        intro b n
        let ξ : WittVector p S := rep p b
        have hb : b = ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩ := by
          apply Subtype.ext
          change b.val = verschiebung (rep p b)
          exact (verschiebung_rep p b).symm
        rw [hb]
        -- unfold the let-wrapped derivation so `fnui` is exposed:
        dsimp only
        change @fnui p hp S _ M _ instMod hZ ν
            (gammaVerschiebung p hZ (n + 1) ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) =
          (gammaVerschiebung p hZ n ⟨verschiebung ξ, ⟨ξ, rfl⟩⟩) •
            @fnui p hp S _ M _ instMod hZ ν (verschiebung ξ)
        -- `fnui(Vξ) = ν(ξ)` and the gamma-condition `fnui_gamma`, both under
        -- `instMod`; the twisted smul on the goal's RHS is definitionally the
        -- `frobenius`-twisted one, matching `fnui_gamma`'s conclusion.
        rw [@fnui_V p hp S _ M _ instMod hZ ν ξ]
        exact @fnui_gamma p hp S _ M _ instMod hZ ν ξ n
    }
  · intro ξ
    rfl

/-- **Corollary 4.12** (LZ 1.1, eqs. (1.14)–(1.15)), absolute form: there is
an additive map `F : PDDifferential ℤ (verschiebungIdealPD p S hZ) → …`
with `F(d(Vη)) = dη` for all `η : W(S)` and `F(d[a]) = [a]^{p-1}·d[a]`
for all `a : S` (no `R` occurs in the statement — this is base `ℤ`, full
ring; the `W(S)/W(R)`-relative version is not formalized yet).

Level-avatar reading (cf. `FVProComplex.FdV` / `FdTeich`): after the
truncation bridge of the live Theorem 5.6 tower (`FrobeniusTrunc` / Restriction*), the two identities descend to the
*scalar* instances (`ω ∈ P n 0`) of the axioms — `FdV` is `Fₙ(d_{n+1}(Vₙω))
= dₙω` (with `V` lifting the level), and `FdTeich` is
`Fₙ(d_{n+1}[a]_{n+1}) = [a]_n^{p-1}·dₙ([a]_n)`.  The identity `d(Fξ) =
p·F(dξ)` (an operator identity on ring elements) is **Lemma 4.10**
(`fnui_nuF`) used inside the proof; it is not a conjunct of this theorem
and should not be read here as the graded `dF = pFd`.

Proof: apply Proposition 4.11 (`fnui_isPDDerivation`) to the universal
PD-derivation `d = universalPDDerivation`, obtaining the twisted derivation
`D = Fν : W(S) → Ω¹[F]`, and descend through the universal property
(`PDDerivation.toLinearMap`).  The two displayed identities are
plain-module statements, proved by `fnui_V` and `fnui_teichmuller`.  (The
Frobenius-twisted module is put in scope only while forming the descent;
the value-level lemmas `fnui_V`/`fnui_teichmuller` are applied with the
plain module instance explicitly.) -/
theorem F_on_PD_differentials {S : Type*} [CommRing S]
    (hZ : ∀ n : ℕ, Nat.Coprime p n → IsUnit (n : S)) :
    ∃ F : PDDifferential ℤ (verschiebungIdealPD p S hZ) →
          PDDifferential ℤ (verschiebungIdealPD p S hZ),
      (∀ η : WittVector p S,
        F (universalPDDerivation ℤ (verschiebungIdealPD p S hZ) (verschiebung η)) =
          universalPDDerivation ℤ (verschiebungIdealPD p S hZ) η) ∧
      (∀ a : S,
        F (universalPDDerivation ℤ (verschiebungIdealPD p S hZ) (teichmuller p a)) =
          (teichmuller p a) ^ (p - 1) •
            universalPDDerivation ℤ (verschiebungIdealPD p S hZ) (teichmuller p a)) := by
  -- `univPD = d` is the universal PD-derivation into the *plain* module;
  -- its induced linear map is the identity (right-inverse of `ofLinearMap`).
  set_option maxHeartbeats 1200000 in
  let γ := verschiebungIdealPD p S hZ
  let univPD : PDDerivation ℤ γ (PDDifferential ℤ γ) :=
    PDDerivation.ofLinearMap ℤ γ (PDDifferential ℤ γ)
      (LinearMap.id : PDDifferential ℤ γ →ₗ[WittVector p S] PDDifferential ℤ γ)
  have htoid : PDDerivation.toLinearMap ℤ γ (PDDifferential ℤ γ) univPD =
      (LinearMap.id : PDDifferential ℤ γ →ₗ[WittVector p S] PDDifferential ℤ γ) := by
    dsimp [univPD]
    exact (pdDerivationEquiv ℤ γ (PDDifferential ℤ γ)).right_inv
      (LinearMap.id : PDDifferential ℤ γ →ₗ[WittVector p S] PDDifferential ℤ γ)
  have huniv : ∀ η : WittVector p S,
      univPD.toDerivation η = universalPDDerivation ℤ γ η := by
    intro η
    rw [← PDDerivation.toLinearMap_apply ℤ γ (PDDifferential ℤ γ) univPD η]
    rw [htoid]
    rfl
  have hD := @fnui_isPDDerivation p hp S _ (PDDifferential ℤ γ) _
    inferInstance hZ univPD
  obtain ⟨D, hDprop⟩ := hD
  -- Put the Frobenius-twisted module in scope (top-level, so that
  -- `PDDerivation.toLinearMap` realises the descent into `F_*Ω¹`: the source
  -- is the plain quotient module, the codomain is `fnuiModule`).  `f` is the
  -- underlying plain function.
  letI : Module (WittVector p S) (PDDifferential ℤ γ) := fnuiModule p S (PDDifferential ℤ γ)
  let f : PDDifferential ℤ γ → PDDifferential ℤ γ :=
    (PDDerivation.toLinearMap ℤ γ (PDDifferential ℤ γ) D).toFun
  have f_d : ∀ x : WittVector p S, f (universalPDDerivation ℤ γ x) = D.toDerivation x := by
    intro x
    exact PDDerivation.toLinearMap_apply ℤ γ (PDDifferential ℤ γ) D x
  refine ⟨f, ?_, ?_⟩
  · -- F(d(Vη)) = d(η)
    intro η
    rw [f_d (verschiebung η)]
    rw [hDprop (verschiebung η)]
    rw [@fnui_V p hp S _ (PDDifferential ℤ γ) _
      (Submodule.Quotient.module (pdRelation ℤ γ)) hZ univPD η]
    exact huniv η
  · -- F(d([a])) = [a]^{p-1} • d([a])
    intro a
    rw [f_d (teichmuller p a)]
    rw [hDprop (teichmuller p a)]
    rw [@fnui_teichmuller p hp S _ (PDDifferential ℤ γ) _
      (Submodule.Quotient.module (pdRelation ℤ γ)) hZ univPD a]
    congr 1

end FrobeniusPD

end DRW
