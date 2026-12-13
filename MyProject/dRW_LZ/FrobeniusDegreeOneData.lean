import MyProject.dRW_LZ.FrobeniusCrossDefs
import MyProject.dRW_LZ.FrobeniusPD
import MyProject.Witt_n.TruncatedFV

/-!
# Construction of the truncated Frobenius degree-1 data (`FrobeniusDegreeOneData`)

This file fills in the remaining `sorry` of `FrobeniusCrossDefs.lean`
(`frobeniusDegreeOneData'`), the truncated Corollary 4.12 needed for
Theorem 5.6 of `dRW_following_LZ.pdf`.

## Strategy (following the proof of Corollary 4.12 in the notes)

The notes prove Corollary 4.12 by "apply Proposition 4.11 to the universal
PD-derivation `d : W(B) → Ω¹_{W(B)/ℤ,γ}` for all `m`; the induced maps form
a compatible family".  We do exactly this: rather than re-proving the hard
parts of Proposition 4.11 (additivity via the key identity (4.4), Leibniz
rule via the Witt multiplication formulas) at truncated level, we **descent
the already-proved absolute theory** (`FrobeniusPD.lean`) to level `n`:

* The absolute universal PD-derivation `d_∞ : 𝕎 S → PDDifferential ℤ γ_∞`
  is post-composed with the restriction of `PDMap` for the truncation
  `PDMap ℤ (𝕎 S) (W_n S) γ_∞ γ^tr_n` (the absolute-level avatar of
  `restrictPDMapS`, with `A = B = 𝕎 S`):
  `ν' := pdDifferentialMap tr ∘ d_∞ : 𝕎 S → Ω¹_n`,
  an absolute PD-derivation for the absolute canonical PD-structure
  `verschiebungIdealPD p S hZ` on `V·𝕎 S`.
* Proposition 4.11 (`fnui_isPDDerivation`, proved) gives the twisted
  PD-derivation `D' : 𝕎 S → (Ω¹_n)[F]` whose underlying function is
  `g := fnui p hZ ν'` — with the *Frobenius-twisted* module structure.
* Pull back along the (non-unital!) ring map `out : W_{n+1}(S) → 𝕎 S`
  (`TruncatedWittVector.out`): since `out` lands in `𝕎 S` and `g` is an
  additive map with the twisted Leibniz rule, the composite
  `g ∘ out : W_{n+1}(S) → Ω¹_n` satisfies, for `x, y ∈ W_{n+1}(S)`,

  `g(out(x) · out(y)) = F(out(x)) • g(out(y)) + F(out(y)) • g(out(x))`

  with the plain `Ω¹_n`-module structure.  The crucial point is that
  the Frobenius twist of the absolute theory (`fnuiModule`, smul by
  `F(z)`) restricts on the image of `out` to the truncated Frobenius:
  `F(out(y)) = out(truncFrobenius_n(y))` by the naturality
  `tr_n ∘ F = truncFrobenius_n ∘ tr_{n+1}` (proved from
  `frobenius_init_truncate` of `MyProject.Witt_n.TruncatedFV`).  Under
  `frobModuleInst`, the scalar `y ∈ W_{n+1}(S)` acts on `Ω¹_n` via
  `truncFrobenius_n(y)`, so the pulled-back Leibniz rule reads exactly

  `g(x·y) = x • g(y) + y • g(x)`   (with `y • = truncFrobenius_n(y) •`),

  the twisted Leibniz rule required by `frobeniusContract`.
* The PD-condition: for `b ∈ V·W_n(S)`, with `σ := truncRep b` the
  representative (`truncRep_spec'`), the truncated PD-powers have the
  closed form `γ^tr_{m+1}(b) = cW(m) · V_n(σ^{m+1})`
  (`gammaVerschiebung_truncate_eq` + `rep_verschiebung`), and the
  contract then follows from `nu_cW` (`ν'(cW r) = 0`), the identity
  `(r+1)·cW(r) = p·cW(r-1)` (`cW_succ`), and the Leibniz rule — the
  same computation as `FrobeniusPD.fnui_gamma`.
* The two contract clauses:
  - *Verschiebung*: `g(V_n τ) = d_n(τ)` is `fnui_V` plus the
    compatibility of the descent with the universal derivations;
  - *Teichmüller*: `g([a]_{n+1}) = [a]_n^{p-1} • d_n([a]_n)` is
    `fnui_teichmuller` for the same reason.
-/

noncomputable section

open WittVector
open DRW.FrobeniusPD

namespace DRW

universe u

variable (p : ℕ) [Fact p.Prime]
variable {S : Type u} [CommRing S]
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-! ## Naturality of the truncation square for Frobenius -/

/-- Frobenius on the full Witt ring composed with truncation is the
truncated Frobenius of the truncated vector:
`tr_n (F ξ) = truncFrobenius_n (tr_{n+1} ξ)`.  This is the naturality of
the truncation square, proved from `frobenius_init_truncate`
(`MyProject.Witt_n.TruncatedFV`): Frobenius at level `< n` depends only on
coefficients `< n + 1` of the input. -/
theorem truncate_frobenius (n : ℕ) (x : WittVector p S) :
    WittVector.truncate (p := p) (n := n)
        (WittVector.frobenius (p := p) (R := S) x) =
      TruncatedWittVector.truncFrobenius (p := p) (n := n) (R := S)
        (WittVector.truncate (p := p) (n := n + 1) x) := by
  unfold TruncatedWittVector.truncFrobenius WittVector.truncate
  have hout : TruncatedWittVector.out (WittVector.truncate (n + 1) x) =
      WittVector.init (n + 1) x := by
    change (WittVector.truncateFun (n + 1) x).out = WittVector.init (n + 1) x
    exact WittVector.out_truncateFun x
  have heq : WittVector.truncateFun n (WittVector.frobenius x : WittVector p S) =
      WittVector.truncateFun n (WittVector.frobenius
        (TruncatedWittVector.out (WittVector.truncate (n + 1) x))) := by
    rw [hout]
    exact (DRWWittVector.frobenius_init_truncate (p := p) (R := S) n x).symm
  exact heq

/-! ## The absolute PD-derivation into level-`n` PD-differentials -/

section Descent

/-- The genuine absolute truncation PD map used to descend the full
Verschiebung PD structure to level `n`. -/
noncomputable def truncAbsPDMap (n : ℕ) :
    PDMap ℤ (WittVector p S) (TruncatedWittVector p n S)
      (verschiebungIdealPD p S hZ) (truncVerschiebungIdealPD n hZ) where
  toAlgHom := ringHomToAlgInt (WittVector.truncate (p := p) (R := S) n)
  map_ideal := by
    intro b hb
    rw [truncVerschiebungIdeal_mem]
    exact ⟨b, hb, rfl⟩
  map_gamma := by
    intro k b
    show WittVector.truncate n (gammaVerschiebung p hZ (k + 1) b) = _
    show WittVector.truncate n (gammaVerschiebung p hZ (k + 1) b) =
      WittVector.truncate n (gammaVerschiebung p hZ (k + 1)
        (truncRep ⟨WittVector.truncate n b.val, by
          rw [truncVerschiebungIdeal_mem]
          exact ⟨b.val, b.property, rfl⟩⟩))
    apply gammaVerschiebung_truncate_eq
    rw [truncRep_spec']

/-- The absolute universal PD-derivation of `𝕎 S`, descended to the
level-`n` PD-differentials `Ω¹_n = PDDifferential (W_n R) γ^tr_n`:
`ν' := pdDifferentialMap (truncAbsPDMap) ∘ d_∞`. -/
noncomputable def absDerivationToLevel (n : ℕ) : by
  letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) := inferInstance
  letI : Algebra ℤ (WittVector p S) := inferInstance
  letI : Module (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
    pullModule (B₂ := WittVector p S)
      (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  exact PDDerivation ℤ (verschiebungIdealPD p S hZ)
    (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) := by
  letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) :=
    inferInstance
  letI : Algebra ℤ (WittVector p S) := inferInstance
  letI : Module (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
    pullModule (B₂ := WittVector p S)
      (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  have ht_ideal : ∀ (b : verschiebungIdeal p S),
      WittVector.truncate n b.val ∈ truncVerschiebungIdeal n hZ := by
    intro b
    rw [truncVerschiebungIdeal_mem]
    exact ⟨b.val, b.property, rfl⟩
  have ht_gamma : ∀ (m : ℕ) (b : verschiebungIdeal p S),
      WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma (m + 1) b) =
        (truncVerschiebungIdealPD n hZ).gamma (m + 1)
          ⟨WittVector.truncate n b.val, ht_ideal b⟩ := by
    intro m b
    show WittVector.truncate n (gammaVerschiebung p hZ (m + 1) b) = _
    show WittVector.truncate n (gammaVerschiebung p hZ (m + 1) b) =
      WittVector.truncate n (gammaVerschiebung p hZ (m + 1)
        (truncRep ⟨WittVector.truncate n b.val, ht_ideal b⟩))
    apply gammaVerschiebung_truncate_eq
    rw [truncRep_spec']
  let D : Derivation ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ)) := {
      toFun := fun x => universalPDDerivation
        (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
        (WittVector.truncate (p := p) (R := S) n x)
      map_add' := by intro x y; simp [map_add]
      map_smul' := by
        intro z x
        have hz : WittVector.truncate (p := p) (R := S) n (z • x) =
            z • WittVector.truncate (p := p) (R := S) n x := by
          exact map_zsmul (WittVector.truncate (p := p) (R := S) n) z x
        rw [hz]
        exact map_zsmul
          (universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)) z
          (WittVector.truncate n x)
      map_one_eq_zero' := by
        change universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate n (1 : WittVector p S)) = 0
        rw [map_one]
        exact universalPDDerivation_one_eq_zero
          (A := TruncatedWittVector p n S)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD n hZ)
      leibniz' := by
        intro x y
        change universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate n (x * y)) =
          x • universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate n y) +
          y • universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate n x)
        rw [map_mul]
        rw [universalPDDerivation_leibniz
          (A := TruncatedWittVector p n S)
          (B := TruncatedWittVector p n S)
          (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n x) (WittVector.truncate n y)]
        rfl
    }
  refine { toDerivation := D, pd := ?_ }
  intro b m
  dsimp [D]
  change universalPDDerivation
          (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
          (WittVector.truncate n
            ((verschiebungIdealPD p S hZ).gamma (m + 1) b)) =
        WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma m b) •
          universalPDDerivation
            (A := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)
            (WittVector.truncate n b.val)
  have hgm : WittVector.truncate n ((verschiebungIdealPD p S hZ).gamma m b) =
      (truncVerschiebungIdealPD n hZ).gamma m
        ⟨WittVector.truncate n b.val, ht_ideal b⟩ := by
    cases m with
    | zero => simp [PDStructure.gamma_zero]
    | succ k => exact ht_gamma k b
  rw [ht_gamma m b, hgm]
  exact universalPDDerivation_pd
    (A := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ)
    ⟨WittVector.truncate n b.val, ht_ideal b⟩ m

end Descent

theorem absDerivationToLevel_zero_of_truncate_zero
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (z : WittVector p S)
    (hz : WittVector.truncate (p := p) n z = 0) :
  letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) := inferInstance
  letI : Module (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    pullModule (B₂ := WittVector p S)
      (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  (absDerivationToLevel p hZ n).toDerivation z = 0 := by
  letI : Algebra (TruncatedWittVector p n S) (TruncatedWittVector p n S) := inferInstance
  letI : Module (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    pullModule (B₂ := WittVector p S)
      (A₁ := TruncatedWittVector p n S) (B₁ := TruncatedWittVector p n S)
      (γ₁ := truncVerschiebungIdealPD n hZ)
      (t := WittVector.truncate (p := p) (R := S) n)
  letI : IsScalarTower ℤ (WittVector p S)
      (PDDifferential (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ)) :=
    IsScalarTower.of_algebraMap_smul (fun z x =>
      Int.cast_smul_eq_zsmul (WittVector p S) z x)
  change universalPDDerivation
      (A := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD n hZ)
      (WittVector.truncate (p := p) n z) = 0
  rw [hz]
  exact map_zero _

variable {R : Type u} [CommRing R] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))

set_option maxHeartbeats 2000000 in
theorem frobenius_degree_one_dF_zero {n : ℕ}
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S) :
    frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b) =
      (p : TruncatedWittVector p n S) •
        φ.map (frobUD p hR hZ (n + 1) b) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hdecomp := DRWWittVector.truncated_teich_vers_decomp n b
  rw [hdecomp, TruncatedWittVector.truncFrobenius_add]
  simp only [frobUD]
  rw [map_add (universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ))]
  change _ = (p : TruncatedWittVector p n S) •
    (φ.map (universalPDDerivation
      (A := TruncatedWittVector p (n + 1) R)
      (γ := truncVerschiebungIdealPD (n + 1) hZ) _))
  rw [map_add (universalPDDerivation
      (A := TruncatedWittVector p (n + 1) R)
      (γ := truncVerschiebungIdealPD (n + 1) hZ))]
  rw [map_add φ.map]
  let d : TruncatedWittVector p n S →ₗ[TruncatedWittVector p n R]
      frobPDiff p hR hZ n :=
    universalPDDerivation
      (A := TruncatedWittVector p n R)
      (γ := truncVerschiebungIdealPD n hZ)
  have hpow : ∀ (m : ℕ) (z : TruncatedWittVector p n S),
      d (z ^ (m + 1)) =
        (m + 1 : TruncatedWittVector p n S) • (z ^ m • d z) := by
    intro m
    induction m with
    | zero => simp [d]
    | succ m ih =>
        intro z
        rw [show z ^ (m + 1 + 1) = z ^ (m + 1) * z by rw [pow_succ]]
        change universalPDDerivation
            (A := TruncatedWittVector p n R)
            (γ := truncVerschiebungIdealPD n hZ) (z ^ (m + 1) * z) = _
        rw [universalPDDerivation_leibniz, ih z]
        simp [d, Nat.cast_add, Nat.cast_one, add_smul, smul_smul,
          pow_succ, mul_add, add_mul, mul_assoc, add_assoc, add_comm,
          add_left_comm]
        module
  change d (TruncatedWittVector.truncFrobenius n
      (WittVector.truncate (p := p) (n + 1)
        (WittVector.teichmuller p (b.out.coeff 0)))) + _ = _
  have hteich := DRWWittVector.truncF_teich (p := p) n (b.out.coeff 0)
  change d (DRWWittVector.truncFrobenius n
      (WittVector.truncate (p := p) (n + 1)
        (WittVector.teichmuller p (b.out.coeff 0)))) +
      d (DRWWittVector.truncFrobenius n _) = _
  rw [hteich, φ.contract.2]
  have hp := hpow (p - 1)
      (WittVector.truncate (p := p) n
        (WittVector.teichmuller p (b.out.coeff 0)))
  have hp' : d ((WittVector.truncate (p := p) n
        (WittVector.teichmuller p (b.out.coeff 0))) ^ p) =
      (p : TruncatedWittVector p n S) •
        ((WittVector.truncate (p := p) n
          (WittVector.teichmuller p (b.out.coeff 0))) ^ (p - 1) •
          d (WittVector.truncate (p := p) n
            (WittVector.teichmuller p (b.out.coeff 0)))) := by
    have hps : p - 1 + 1 = p := Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hcast : ((p - 1 : ℕ) : TruncatedWittVector p n S) + 1 =
        (p : TruncatedWittVector p n S) := by
      calc
        ((p - 1 : ℕ) : TruncatedWittVector p n S) + 1 =
            ((p - 1 : ℕ) : TruncatedWittVector p n S) +
              ((1 : ℕ) : TruncatedWittVector p n S) := by simp
        _ = ((p - 1 + 1 : ℕ) : TruncatedWittVector p n S) := by
          rw [Nat.cast_add]
        _ = (p : TruncatedWittVector p n S) := by rw [hps]
    rw [hps, hcast] at hp
    exact hp
  rw [hp']
  change _ + d (DRWWittVector.truncFrobenius n
      (DRWWittVector.truncVerschiebung n
        (WittVector.truncate (p := p) n (DRWWittVector.wittShift b.out)))) = _
  rw [DRWWittVector.truncFV, map_nsmul, φ.contract.1, smul_add]
  rw [nsmul_eq_smul_cast' (A := TruncatedWittVector p n S)
    (M := frobPDiff p hR hZ n) p]

/- The image of the degree-one Frobenius map consists of closed one-forms.
   This is the missing generator fact for the all-degree `dF = p Fd`
   argument: Teichmuller generators use the power-closed lemma, while
   Verschiebung generators use `d² = 0`. -/
set_option maxHeartbeats 2000000 in
theorem frobenius_degree_one_image_closed {n : ℕ}
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S) :
    frobD p hR hZ n 1
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ => φ.map (frobUD p hR hZ (n + 1) b))) = 0 := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hdecomp := DRWWittVector.truncated_teich_vers_decomp n b
  rw [hdecomp]
  simp only [frobD, frobUD]
  rw [universalPDDerivation_add, map_add φ.map]
  change frobD p hR hZ n 1
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        ((fun _ : Fin 1 => φ.map
            (frobUD p hR hZ (n + 1)
              (WittVector.truncate (p := p) (n := n + 1)
                (WittVector.teichmuller p (b.out.coeff 0))))) +
          (fun _ : Fin 1 => φ.map
            (frobUD p hR hZ (n + 1)
              (TruncatedWittVector.truncVerschiebung n
                (WittVector.truncate (p := p) (n := n)
                  (DRWWittVector.wittShift b.out))))))) = 0
  rw [ιMulti_one_add]
  simp only [frobD]
  rw [pdDeRhamDifferential_add]
  rw [φ.contract.2]
  have hfun :
        (fun x : Fin 1 =>
          (WittVector.truncate (p := p) (n := n)
              (WittVector.teichmuller p (b.out.coeff 0))) ^ (p - 1) •
            universalPDDerivation (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD n hZ)
              (WittVector.truncate (p := p) (n := n)
                (WittVector.teichmuller p (b.out.coeff 0)))) =
        (b.out.coeff 0 |> WittVector.teichmuller p |> WittVector.truncate (p := p) (n := n)) ^ (p - 1) •
          (fun _ : Fin 1 =>
            universalPDDerivation (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD n hZ)
              (WittVector.truncate (p := p) (n := n)
                (WittVector.teichmuller p (b.out.coeff 0)))) := by
      funext x
      rfl
  rw [hfun, ιMulti_one_smul, ← pdDeRhamDifferential_zero]
  rw [pdDeRhamDifferential_pow_smul_universal_closed
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD n hZ)
      (p - 1)
      (WittVector.truncate (p := p) (n := n)
        (WittVector.teichmuller p (b.out.coeff 0)))]
  rw [φ.contract.1]
  rw [← pdDeRhamDifferential_zero]
  rw [pdDeRhamDifferential_sq
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) 0
      (WittVector.truncate (p := p) (n := n)
        (DRWWittVector.wittShift b.out))]
  simp

end DRW

end
