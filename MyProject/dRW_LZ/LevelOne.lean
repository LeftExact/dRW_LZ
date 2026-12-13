import MyProject.dRW_LZ.PDDeRham
import MyProject.dRW_LZ.QuotientComplex
import MyProject.dRW_LZ.PDOmegaGradedAlgebra
import MyProject.dRW_LZ.Standard
import MyProject.dRW_LZ.FVProComplex
import MyProject.Witt_n.TruncatedFV

/-!
# The level-one step of the standard construction (Theorem 5.6)

This file supplies the first *concrete* instance of the standard construction
of `Short.tex` (Theorem 5.6 / LZ Proposition 1.6).  The induction of the
paper starts at level one:

> For `n = 1`, set `W₁Ω•_{S/R} = Ω•_{S/R} = Ω•_{W₁(S)/W₁(R),γ}`.

so the base of the recursion is the *ordinary* algebraic de Rham complex of
`S/R`, and at that level the quotient ideals `I` and `J` of the induction
step are trivial.  Concretely this file supplies:

1. `botPDStructure`, the trivial divided-power structure on the zero ideal
   `⊥ ⊆ B` (`γ₀(0) = 1`, `γₙ(0) = 0` for `n ≥ 1`; `Short.tex` Example 3.6).
   With this structure the PD-relations are empty (`pdRelation_bot`), the
   module of PD-differentials is the ordinary module of Kähler differentials
   (`pdDifferentialEquivKaehler`), and the PD de Rham complex is the
   ordinary algebraic de Rham complex `Ω•_{B/A}` (Stacks Project, Tag 0FKF)
   (`pdOmegaEquivDeRham`, built from mathlib's Kähler differentials and
   exterior powers).  `pdDeRhamDifferential_zero_eq` identifies the
   degree-`0→1` differential with the universal derivation.  This is the
   paper's `Ω•_{W₁(S)/W₁(R),γ} = Ω•_{S/R}`.

2. `wittRingComplex`, the first genuine `FVProComplex` instance of the
   project: the degree-zero part of the de Rham–Witt pro-system,
   `P n 0 = Wₙ(S)` and `P n i = 0` for `i > 0`.  Every axiom is proved with
   no `sorry`: the `F V = p` and projection-formula axioms are exactly the
   truncated-Witt identities `truncFV` and
   `truncVerschiebung_mul_truncFrobenius`, the additivity/multiplicativity
   of `F` and `V` are reduced to the ring homomorphism properties of
   `WittVector.frobenius` / `WittVector.verschiebung` together with
   `frobenius_init_truncate`, and the restriction/Frobenius compatibility
   is `frobenius_init_truncate` again.

3. `zeroGradedDGAIdeal` / `zeroQuotientPresentation` run the `QuotientComplex`
   machinery end-to-end on a concrete complex: at the first level the ideals
   `I` and `J` of the paper are trivial, and the quotient by the zero ideal
   of `wittRingComplex` is again (presented as) `wittRingComplex`.

4. `wittRingStep` is the first concrete `StandardConstructionStep` of the
   project: at level one `previous = raw = overline = final` is the
   degree-zero pro-complex `wittRingComplex`, both quotient stages are the
   identity presentation by the zero ideal
   (`zeroQuotientPresentationSelf`), and the `degree_zero` field holds by
   definition.  This is the honest base of the recursion: every field of the
   step object is instantiated with 0 `sorry`s.

This is the first step of Theorem 5.6.  The higher levels, with the
relations `I` and `J`, are constructed in `RelativeDRWInitialConstruction.lean`
and assembled in `RelativeDRWInitialAssembly.lean`.

A note on why the base case alone cannot finish the theorem: the assembled
object of Theorem 5.6 must have non-trivial positive-degree parts, and its
differential does not kill the scalar/Teichmüller elements
(`d[a] ≠ 0`), whereas the degree-zero pro-complex `wittRingComplex` has
vanishing positive degrees; a morphism out of it would be forced by
`map_scalar` to send `[a]` to `E.scalar [a]`, whose differential need not
vanish, so `wittRingComplex` is *not* the initial object.  The initial
object is the genuine de Rham–Witt pro-complex, whose construction is the
remaining work.
-/

noncomputable section

namespace DRW

universe u v

open scoped TensorProduct
open exteriorPower

/-! ## The trivial PD-structure on the zero ideal -/

section TrivialPD

variable {B : Type u} [CommRing B]

/-- The trivial divided powers on the zero ideal: `γ₀(0) = 1` and
`γₙ(0) = 0` for `n ≥ 1`.  Every element of the zero ideal is `0`, so this is
the only possible PD-structure on `⊥` (`Short.tex`, Example 3.6). -/
def botGamma : (↥(⊥ : Ideal B)) → ℕ → B := fun _ n => if n = 0 then (1 : B) else 0

/-- The trivial PD-structure on the zero ideal. -/
def botPDStructure : PDStructure (⊥ : Ideal B) where
  gamma := fun n x => botGamma x n
  gamma_one := by
    intro x
    have hx : (x : B) = 0 := (Submodule.mem_bot B).mp x.property
    simp [botGamma, hx]
  gamma_zero := by
    intro x
    simp [botGamma]
  gamma_mem := by
    intro n hn x
    have hn0 : n ≠ 0 := by omega
    simp [botGamma, hn0, Submodule.zero_mem (⊥ : Ideal B)]
  homog := by
    intro n a x
    simp [botGamma]
  add := by
    intro n x y
    rw [show botGamma (x + y) (n + 1) = (0 : B) by simp [botGamma]]
    symm
    exact Finset.sum_eq_zero (by
      intro i hi
      by_cases h : i = 0
      · subst h
        simp [botGamma]
      · simp [botGamma, h])
  mul := by
    intro m n x
    simp [botGamma]
  comp := by
    intro m n hm x
    have h1 : n + 1 ≠ 0 := by omega
    have h2 : (m + 1) * (n + 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
    simp [botGamma, h2]

/-- The PD-relations of the trivial PD-structure are trivial:
`pdRelation A γ₀ = ⊥`.  Indeed every generator is `D 0 - γₙ(0)•D 0 = 0`. -/
theorem pdRelation_bot (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    pdRelation A botPDStructure = (⊥ : Submodule B (Ω[B⁄A])) := by
  refine le_antisymm ?_ bot_le
  rw [pdRelation]
  rw [Submodule.span_le]
  intro ω hω
  rcases hω with ⟨b, n, rfl⟩
  have hb : (b : B) = 0 := (Submodule.mem_bot B).mp b.property
  have hγ : botPDStructure.gamma (n + 1) b = (0 : B) := by
    simp [botPDStructure, botGamma]
  have hDb : KaehlerDifferential.D A B (b : B) = 0 := by simp [hb]
  have hD0 : KaehlerDifferential.D A B (0 : B) = 0 := (KaehlerDifferential.D A B).map_zero
  simp [hγ, hDb, hD0]

/-- With the trivial PD-structure the module of PD-differentials is the
ordinary module of Kähler differentials: `Ω¹_{B/A,γ₀} ≃ Ω[B⁄A]`. -/
noncomputable def pdDifferentialEquivKaehler (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] : PDDifferential A (botPDStructure (B := B)) ≃ₗ[B] Ω[B⁄A] :=
  (pdRelation A (botPDStructure (B := B))).quotEquivOfEqBot (pdRelation_bot A B)

/-- Exterior powers are functorial in the module: a `B`-linear equivalence
`M ≃ₗ[B] N` induces an equivalence `⋀[B]^n M ≃ₗ[B] ⋀[B]^n N`. -/
noncomputable def exteriorPower.mapEquiv (B : Type u) (M N : Type v) [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]
    (n : ℕ) (e : M ≃ₗ[B] N) : ⋀[B]^n M ≃ₗ[B] ⋀[B]^n N :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by
      apply (exteriorPower.alternatingMapLinearEquiv (R := B) (M := N) (n := n)
        (N := ⋀[B]^n N)).symm.injective
      ext v
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def,
        LinearEquiv.apply_symm_apply])
    (by
      apply (exteriorPower.alternatingMapLinearEquiv (R := B) (M := M) (n := n)
        (N := ⋀[B]^n M)).symm.injective
      ext v
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def,
        LinearEquiv.symm_apply_apply])

/-- The ordinary algebraic de Rham complex `Ω•_{B/A}` (levelwise), defined
from mathlib's Kähler differentials and exterior powers.  Degree zero is `B`,
and degree `q + 1` is the `(q + 1)`-th exterior power of `Ω[B⁄A]` — the same
coefficient/degree shape as the algebraic de Rham complex of the
Stacks Project, Tag 0FKF. -/
noncomputable abbrev deRhamOmega (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] : ℕ → Type u
  | 0 => B
  | q + 1 => ↥(⋀[B]^(q + 1) (Ω[B⁄A]))

/-- The PD de Rham complex with the trivial PD-structure is the ordinary
algebraic de Rham complex: `Ω•_{B/A,γ₀} ≃ Ω•_{B/A}` (levelwise). -/
noncomputable def pdOmegaEquivDeRham (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] : (q : ℕ) → PDOmega A B (botPDStructure (B := B)) q ≃ deRhamOmega A B q
  | 0 => Equiv.refl B
  | q + 1 =>
      (exteriorPower.mapEquiv B (PDDifferential A (botPDStructure (B := B))) (Ω[B⁄A]) (q + 1)
        (pdDifferentialEquivKaehler A B)).toEquiv

set_option maxHeartbeats 1000000

/-- The degree-`0→1` differential of the trivial PD de Rham complex is the
ordinary de Rham differential: `d₀(b) = db` (the universal derivation into
`Ω[B⁄A]`, viewed in `deRhamOmega 1`). -/
theorem pdDeRhamDifferential_zero_eq (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (b : B) :
    pdOmegaEquivDeRham A B 1 (pdDeRhamDifferential A B (botPDStructure (B := B)) 0 b) =
      (exteriorPower.ιMulti B 1 fun _ => KaehlerDifferential.DLinearMap A B b : deRhamOmega A B 1) :=
  by
  dsimp [pdOmegaEquivDeRham, pdDeRhamDifferential]
  change exteriorPower.map 1 (pdDifferentialEquivKaehler A B).toLinearMap
      (exteriorPower.ιMulti B 1 (fun _ => universalPDDerivation A (botPDStructure (B := B)) b)) =
    exteriorPower.ιMulti B 1 (fun _ => KaehlerDifferential.DLinearMap A B b)
  rw [exteriorPower.map_apply_ιMulti]
  congr

end TrivialPD

/-! ## The degree-zero part of the de Rham–Witt pro-system -/

section WittRingComplex

variable (p : ℕ) [Fact p.Prime]

/-- The pro-system `P n i` of the degree-zero part of the de Rham–Witt
complex: `P n 0 = Wₙ(S)` and `P n i = PUnit` (the zero module) for `i > 0`.

The `@[reducible]` attribute lets typeclass search unfold the degree-zero
case to the canonical ring/module instances on `TruncatedWittVector`, so that
`x + y` and `a • x` in degree zero are definitionally the ring operations. -/
@[reducible]
def wittRingP (S : Type v) [CommRing S] : ℕ → ℕ → Type v
  | n, 0 => TruncatedWittVector p n S
  | _, _ + 1 => PUnit

section HelperLemmas

variable (S : Type v) [CommRing S]

/-- The `out` of a sum of truncated Witt vectors is the `init` of the sum of
the outs (addition on truncated Witt vectors is truncated addition). -/
lemma truncOut_add {n : ℕ} (x y : TruncatedWittVector p n S) :
    (x + y).out = WittVector.init n (x.out + y.out) := by
  change (WittVector.truncateFun n (x.out + y.out)).out =
    WittVector.init n (x.out + y.out)
  exact WittVector.out_truncateFun (n := n) (x.out + y.out)

/-- The `out` of a product of truncated Witt vectors is the `init` of the
product of the outs (multiplication on truncated Witt vectors is truncated
multiplication). -/
lemma truncOut_mul {n : ℕ} (x y : TruncatedWittVector p n S) :
    (x * y).out = WittVector.init n (x.out * y.out) := by
  change (WittVector.truncateFun n (x.out * y.out)).out =
    WittVector.init n (x.out * y.out)
  exact WittVector.out_truncateFun (n := n) (x.out * y.out)

/-- Truncating a truncated Witt vector is truncating its `out`. -/
lemma truncate_out {n m : ℕ} (hm : n ≤ m) (x : TruncatedWittVector p m S) :
    TruncatedWittVector.truncate (p := p) (R := S) hm x = WittVector.truncate n x.out := by
  conv_lhs => rw [← TruncatedWittVector.truncateFun_out (p := p) (R := S) (n := m) x]
  exact TruncatedWittVector.truncate_wittVector_truncate (p := p) (R := S) hm x.out

/-- Frobenius on truncated Witt vectors is additive. -/
lemma truncFrobenius_add (n : ℕ) (x y : TruncatedWittVector p (n + 1) S) :
    TruncatedWittVector.truncFrobenius n (x + y) =
      TruncatedWittVector.truncFrobenius n x + TruncatedWittVector.truncFrobenius n y := by
  unfold TruncatedWittVector.truncFrobenius
  rw [truncOut_add]
  rw [DRWWittVector.frobenius_init_truncate]
  rw [map_add (WittVector.frobenius (p := p) (R := S))]
  rw [map_add (WittVector.truncate (p := p) (n := n) (R := S))]

/-- Frobenius on truncated Witt vectors is multiplicative. -/
lemma truncFrobenius_mul (n : ℕ) (x y : TruncatedWittVector p (n + 1) S) :
    TruncatedWittVector.truncFrobenius n (x * y) =
      TruncatedWittVector.truncFrobenius n x * TruncatedWittVector.truncFrobenius n y := by
  unfold TruncatedWittVector.truncFrobenius
  rw [truncOut_mul]
  rw [DRWWittVector.frobenius_init_truncate]
  rw [map_mul (WittVector.frobenius (p := p) (R := S))]
  rw [map_mul (WittVector.truncate (p := p) (n := n) (R := S))]

/-- Verschiebung on truncated Witt vectors is additive. -/
lemma truncVerschiebung_add (n : ℕ) (x y : TruncatedWittVector p n S) :
    TruncatedWittVector.truncVerschiebung n (x + y) =
      TruncatedWittVector.truncVerschiebung n x + TruncatedWittVector.truncVerschiebung n y := by
  unfold TruncatedWittVector.truncVerschiebung
  rw [truncOut_add]
  rw [DRWWittVector.truncV_init_arg]
  rw [map_add (WittVector.verschiebung (p := p) (R := S))]
  rw [map_add (WittVector.truncate (p := p) (n := n + 1) (R := S))]

end HelperLemmas

/-- The degree-zero de Rham–Witt pro-complex: `P n 0 = Wₙ(S)` and all
higher degrees vanish.  This is the first genuine `FVProComplex` instance of
the project; the `F V = p`, projection-formula, additivity and
restriction-compatibility axioms are exactly the truncated-Witt identities
of `MyProject.Witt_n.TruncatedFV`. -/
noncomputable def wittRingComplex (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] : FVProComplex.{u, v, v} p R S where
  P := wittRingP p S
  addCommGroup := by intro n i; cases i <;> infer_instance
  module := by intro n i; cases i <;> infer_instance
  mul := fun {n i j} =>
    match i, j with
    | 0, 0 => fun x y => x * y
    | 0, j + 1 => fun _ _ => PUnit.unit
    | i + 1, 0 => fun _ _ => PUnit.unit
    | i + 1, j + 1 => fun _ _ => PUnit.unit
  one := fun n => (1 : TruncatedWittVector p n S)
  d := fun {n i} =>
    match i with
    | 0 => fun _ => PUnit.unit
    | i + 1 => fun _ => PUnit.unit
  R := fun {n i} =>
    match i with
    | 0 => TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)
    | i + 1 => fun _ => PUnit.unit
  F := fun {n i} =>
    match i with
    | 0 => TruncatedWittVector.truncFrobenius n
    | i + 1 => fun _ => PUnit.unit
  V := fun {n i} =>
    match i with
    | 0 => TruncatedWittVector.truncVerschiebung n
    | i + 1 => fun _ => PUnit.unit
  scalar := fun n x => x
  R_scalar := by
    intro n x
    rfl
  scalar_mul := by
    intro n x y
    rfl
  scalar_one := by
    intro n
    rfl
  d_sq := by intro n i x; rfl
  d_add := by intro n i x y; rfl
  mul_add := by
    intro n i j x y z
    cases i with
    | zero =>
        cases j with
        | zero =>
            change x * (y + z) = x * y + x * z
            rw [mul_add]
        | succ j => rfl
    | succ i => rfl
  add_mul := by
    intro n i j x y z
    cases i with
    | zero =>
        cases j with
        | zero =>
            change (x + y) * z = x * z + y * z
            rw [add_mul]
        | succ j => rfl
    | succ i => rfl
  one_mul := by
    intro n i x
    cases i with
    | zero =>
        change (1 : TruncatedWittVector p n S) * x = x
        rw [one_mul]
    | succ i => rfl
  mul_one := by
    intro n i x
    cases i with
    | zero =>
        change Eq.mp (congrArg (wittRingP p S n) (by omega : 0 + 0 = 0))
            (x * (1 : TruncatedWittVector p n S)) = x
        rw [mul_one]
        simp [eq_mp_self]
    | succ i => simp
  mul_assoc := by
    intro n i j k x y z
    cases i with
    | zero =>
        cases j with
        | zero =>
            cases k with
            | zero =>
                change Eq.mp (congrArg (wittRingP p S n) (by omega : 0 + (0 + 0) = (0 + 0) + 0))
                    ((x * y) * z) = x * (y * z)
                rw [mul_assoc]
                simp [eq_mp_self]
            | succ k => simp
        | succ j => simp
    | succ i => simp
  d_mul := by
    intro n i j x y
    simp
  F_add := by
    intro n i x y
    cases i with
    | zero =>
        change TruncatedWittVector.truncFrobenius n (x + y) =
          TruncatedWittVector.truncFrobenius n x + TruncatedWittVector.truncFrobenius n y
        exact truncFrobenius_add p S n x y
    | succ i => rfl
  V_add := by
    intro n i x y
    cases i with
    | zero =>
        change TruncatedWittVector.truncVerschiebung n (x + y) =
          TruncatedWittVector.truncVerschiebung n x + TruncatedWittVector.truncVerschiebung n y
        exact truncVerschiebung_add p S n x y
    | succ i => rfl
  F_mul := by
    intro n i j x y
    cases i with
    | zero =>
        cases j with
        | zero =>
            change TruncatedWittVector.truncFrobenius n (x * y) =
              TruncatedWittVector.truncFrobenius n x * TruncatedWittVector.truncFrobenius n y
            exact truncFrobenius_mul p S n x y
        | succ j => rfl
    | succ i => rfl
  FV := by
    intro n i x
    cases i with
    | zero =>
        change TruncatedWittVector.truncFrobenius n (TruncatedWittVector.truncVerschiebung n x) =
          (p : TruncatedWittVector p n S) • x
        have hsmul : ∀ k : ℕ, (k : TruncatedWittVector p n S) • x = k • x := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
        rw [hsmul p]
        exact DRWWittVector.truncFV (p := p) (R := S) n x
    | succ i => rfl
  FdV := by intro n i x; rfl
  proj := by
    intro n i j x y
    cases i with
    | zero =>
        cases j with
        | zero =>
            change TruncatedWittVector.truncVerschiebung n
                (x * TruncatedWittVector.truncFrobenius n y) =
              TruncatedWittVector.truncVerschiebung n x * y
            exact DRWWittVector.truncVerschiebung_mul_truncFrobenius (p := p) (R := S) n x y
        | succ j => rfl
    | succ i => rfl
  FdTeich := by intro n a; rfl
  scalar_mul' := by
    intro n i a x
    cases i with
    | zero =>
        change a * x = a • x
        rw [smul_eq_mul]
    | succ i => rfl
  d_scalar_p := by intro n; rfl
  dV_one_zero := by intro n; rfl
  F_scalar := by intro n x; rfl
  V_scalar := by intro n x; rfl
  R_zero := by
    intro n i
    cases i with
    | zero => simp
    | succ i => rfl
  R_neg := by
    intro n i x
    cases i with
    | zero => simp
    | succ i => rfl
  R_add := by
    intro n i x y
    cases i with
    | zero => simp
    | succ i => rfl
  R_mul := by
    intro n i j x y
    cases i with
    | zero =>
        cases j with
        | zero => simp
        | succ j => rfl
    | succ i => rfl
  R_one := by
    intro n
    simp
  R_d := by intro n i x; rfl
  R_F := by
    intro n i x
    cases i with
    | zero =>
        change TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1) (Nat.le_succ n)
            (TruncatedWittVector.truncFrobenius (n + 1) x) =
          TruncatedWittVector.truncFrobenius n
            (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2) (Nat.le_succ (n + 1)) x)
        unfold TruncatedWittVector.truncFrobenius
        rw [TruncatedWittVector.truncate_wittVector_truncate]
        have hout : (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
            (Nat.le_succ (n + 1)) x).out = WittVector.init (n + 1) x.out := by
          rw [truncate_out]
          change (WittVector.truncateFun (n + 1) x.out).out = WittVector.init (n + 1) x.out
          exact WittVector.out_truncateFun (n := n + 1) x.out
        rw [hout]
        exact (DRWWittVector.frobenius_init_truncate (p := p) (R := S) n x.out).symm
    | succ i => rfl
  R_V := by
    intro n i x
    cases i with
    | zero => exact TruncatedWittVector.truncate_truncVerschiebung (n + 1) x
    | succ i => rfl

/-- The degree-zero pro-system realizes the identification
`WₙΩ⁰ = Wₙ(S)` of Theorem 5.6 as a full `FVProComplex`. -/
theorem wittRingComplex_degree_zero (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) :
    (wittRingComplex p R S).P n 0 = TruncatedWittVector p n S := by
  rfl

end WittRingComplex

/-! ## Running the quotient machinery on a concrete complex -/

section ZeroIdeal

variable (p : ℕ) [Fact p.Prime]

/-- The zero ideal is a graded differential ideal in any `F`-`V`-pro-complex. -/
def zeroGradedDGAIdeal {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (C : FVProComplex.{u, v, v} p R S) : GradedDGAIdeal p C where
  carrier := fun n i => ⊥
  mul_left_mem := by
    intro n i j x y hy
    rw [(Submodule.mem_bot (R := TruncatedWittVector p n S)).mp hy, FVProComplex.mul_zero_right p C]
    exact Submodule.zero_mem _
  mul_right_mem := by
    intro n i j x y hx
    rw [(Submodule.mem_bot (R := TruncatedWittVector p n S)).mp hx, FVProComplex.mul_zero_left p C]
    exact Submodule.zero_mem _
  d_mem := by
    intro n i x hx
    rw [(Submodule.mem_bot (R := TruncatedWittVector p n S)).mp hx, FVProComplex.d_zero p C]
    exact Submodule.zero_mem _
  R_mem := by
    intro n i x hx
    rw [(Submodule.mem_bot (R := TruncatedWittVector p (n + 1) S)).mp hx, C.R_zero]
    exact Submodule.zero_mem _
  F_mem := by
    intro n i x hx
    rw [(Submodule.mem_bot (R := TruncatedWittVector p (n + 1) S)).mp hx, FVProComplex.F_zero p C]
    exact Submodule.zero_mem _
  V_mem := by
    intro n i x hx
    rw [(Submodule.mem_bot (R := TruncatedWittVector p n S)).mp hx, FVProComplex.V_zero p C]
    exact Submodule.zero_mem _

/-- At the first level the quotient ideals `I` and `J` of the paper's
induction step are trivial.  The quotient of the degree-zero complex by the
zero ideal is again the same complex, presented through the `QuotientComplex`
machinery: this runs the whole quotient pipeline
(`quotientComplex` + `quotientPresentation`) end-to-end on a genuine
`FVProComplex`. -/
noncomputable def zeroQuotientPresentation {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] :
    QuotientPresentation p (wittRingComplex p R S)
      (FVProComplex.GradedDGAIdeal.quotientComplex p (wittRingComplex p R S)
        (zeroGradedDGAIdeal p (wittRingComplex p R S)))
      (zeroGradedDGAIdeal p (wittRingComplex p R S)) :=
  FVProComplex.GradedDGAIdeal.quotientPresentation p (wittRingComplex p R S)
    (zeroGradedDGAIdeal p (wittRingComplex p R S))

/-- Composing with the identity is the identity. -/
theorem FVProComplex.Hom.comp_id {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {C D : FVProComplex.{u, v, v} p R S}
    (f : FVProComplex.Hom p C D) :
    FVProComplex.Hom.comp p f (FVProComplex.Hom.id p C) = f := by
  apply FVProComplex.Hom.ext
  intro n i x
  rfl

/-- The base-case quotient presentation: the zero ideal presents a complex
by itself, with the identity as quotient map (`C ⧸ 0 ≃ C`).  At the first
level of Theorem 5.6 the relations `I` and `J` are trivial, so this is the
presentation used by both quotient stages of the induction step. -/
noncomputable def zeroQuotientPresentationSelf {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] (C : FVProComplex.{u, v, v} p R S) :
    QuotientPresentation p C C (zeroGradedDGAIdeal p C) where
  quotient := FVProComplex.Hom.id p C
  kills := by
    intro n i x hx
    have hx0 : x = 0 := (Submodule.mem_bot (R := TruncatedWittVector p n S)).mp hx
    rw [hx0]
    rfl
  factor_comp := by
    intro E f hf
    exact ⟨f, FVProComplex.Hom.comp_id p f⟩
  factor_unique := by
    intro E f hf g h hg hh
    apply FVProComplex.Hom.ext
    intro n i x
    have hg' : g.toFun n i x = f.toFun n i x := by
      simpa [FVProComplex.Hom.id] using (hg (n := n) (i := i) x)
    have hh' : h.toFun n i x = f.toFun n i x := by
      simpa [FVProComplex.Hom.id] using (hh (n := n) (i := i) x)
    rw [hg', hh']
  factor_unique_comp := by
    intro E f g h hg hh
    rw [← FVProComplex.Hom.comp_id p g, ← FVProComplex.Hom.comp_id p h, hg, hh]

/-- The first concrete `StandardConstructionStep` (Theorem 5.6): at level
one the Verschiebung and projection-formula relations are trivial, so
`previous = raw = overline = final` is the degree-zero pro-complex
`P n 0 = Wₙ(S)`, and both quotient stages are the identity presentation by
the zero ideal.  This is the honest base of the recursion: every field of
the step object is instantiated (0 `sorry`s). -/
noncomputable def wittRingStep (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] : StandardConstructionStep.{u, v} p R S where
  previous := wittRingComplex p R S
  raw := wittRingComplex p R S
  overline := wittRingComplex p R S
  final := wittRingComplex p R S
  I := zeroGradedDGAIdeal p (wittRingComplex p R S)
  J := zeroGradedDGAIdeal p (wittRingComplex p R S)
  quotient_I := zeroQuotientPresentationSelf p (wittRingComplex p R S)
  quotient_J := zeroQuotientPresentationSelf p (wittRingComplex p R S)
  previous_to_raw := FVProComplex.Hom.id p (wittRingComplex p R S)
  raw_to_overline := (zeroQuotientPresentationSelf p (wittRingComplex p R S)).quotient
  overline_to_final := (zeroQuotientPresentationSelf p (wittRingComplex p R S)).quotient
  quotient_I_is_raw_to_overline := rfl
  quotient_J_is_overline_to_final := rfl
  degree_zero := by
    intro n
    exact Equiv.refl _

end ZeroIdeal

end DRW
