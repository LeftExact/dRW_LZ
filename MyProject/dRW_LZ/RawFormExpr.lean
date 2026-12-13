import MyProject.dRW_LZ.RawPDLevel
import MyProject.dRW_LZ.PDDeRham

/-!
# Raw form expressions for the universal PD de Rham level

For the induction step of Theorem 5.6 we need an explicit presentation of the
elements of `U_{n+1} = PDOmega(W_{n+1}(R), W_{n+1}(S), gamma_{n+1})`:

* degree `0`:  elements of `W_{n+1}(S)` themselves;
* degree `i+1`: `W_{n+1}(S)`-linear combinations of *exact wedges*
  `uPD(eta_1) ∧ ... ∧ uPD(eta_{i+1})` with `eta_j ∈ W_{n+1}(S)`.

`RawFormExpr p R S n` is the corresponding syntactic type (indexed by degree),
`evalRaw` evaluates into the raw level, and `evalRaw_surjective` proves every
element is hit — degree `0` by definition, positive degrees by
`span_pdOmega_exact_eq_top`.

No `sorry`.
-/

noncomputable section

universe u v

namespace DRW

open WittVector


variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- Global `Algebra (W_n R) (W_n S)` instance (hR/hZ become instance-implicit
via this wrapper so that the PD lemmas' instances synthesize uniformly). -/
instance truncatedWittAlgInst (n : ℕ)
    [hR : Fact (∀ m, Nat.Coprime p m → IsUnit (m : R))]
    [hZ : Fact (∀ m, Nat.Coprime p m → IsUnit (m : S))] :
    Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
  truncatedWittAlg p hR.elim hZ.elim n

/-- The exact-wedge generator `uPD(e 0) ∧ ... ∧ uPD(e (i-1))` in degree `i+1`
of the raw PD de Rham level `n`. -/
def rawGen (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) (e : Fin (i + 1) → TruncatedWittVector p n S) :
    @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
      (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) (i + 1) :=
  letI := truncatedWittAlg p hR hZ n
  exteriorPower.ιMulti (TruncatedWittVector p n S) (i + 1)
    (fun j => universalPDDerivation (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD n hZ) (e j))

/-- A syntactic expression for an element of degree `i` of the raw level `n`.
The `p R S` parameters are carried for uniformity. -/
inductive RawFormExpr (p : ℕ) (R S : Type v) (n : ℕ) : ℕ → Type v
  | zero : RawFormExpr p R S n i
  | add : RawFormExpr p R S n i → RawFormExpr p R S n i → RawFormExpr p R S n i
  | neg : RawFormExpr p R S n i → RawFormExpr p R S n i
  | smul : TruncatedWittVector p n S → RawFormExpr p R S n i → RawFormExpr p R S n i
  | coeff : TruncatedWittVector p n S → RawFormExpr p R S n 0
  | gen : (Fin (i + 1) → TruncatedWittVector p n S) → RawFormExpr p R S n (i + 1)

set_option maxHeartbeats 2000000

/-- Evaluate a raw expression in the raw PD de Rham level `n+1`.

Defined by recursion on the degree so that the `.gen` case sees the degree as
a literal successor and `rawGen` typechecks without whnf-timeouts. -/
def evalRaw (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) (n : ℕ) :
    (i : ℕ) → RawFormExpr p R S n i →
    @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
      (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) i
  | _, .zero => 0
  | _, .add a b => evalRaw hR hZ n _ a + evalRaw hR hZ n _ b
  | _, .neg a => -evalRaw hR hZ n _ a
  | _, .smul c a => c • evalRaw hR hZ n _ a
  | 0, .coeff b => b
  | i + 1, .gen e => rawGen (p := p) (R := R) (S := S) hR hZ n i e

/-- Syntactic difference of two expressions. -/
def RawFormExpr.sub (p : ℕ) (R S : Type v) (n i : ℕ)
    (a b : RawFormExpr p R S n i) : RawFormExpr p R S n i :=
  .add a (.neg b)

theorem evalRaw_add (n i : ℕ) (a b : RawFormExpr p R S n i) :
    evalRaw (p := p) (R := R) (S := S) hR hZ n i (RawFormExpr.add a b)
      = evalRaw (p := p) (R := R) (S := S) hR hZ n i a
        + evalRaw (p := p) (R := R) (S := S) hR hZ n i b := by
  cases i with
  | zero => rfl
  | succ k => rfl

theorem evalRaw_neg (n i : ℕ) (a : RawFormExpr p R S n i) :
    evalRaw (p := p) (R := R) (S := S) hR hZ n i (RawFormExpr.neg a) =
      -evalRaw (p := p) (R := R) (S := S) hR hZ n i a := by
  cases i with
  | zero => rfl
  | succ k => rfl

theorem evalRaw_sub (n i : ℕ) (a b : RawFormExpr p R S n i) :
    evalRaw (p := p) (R := R) (S := S) hR hZ n i (RawFormExpr.sub p R S n i a b)
      = evalRaw (p := p) (R := R) (S := S) hR hZ n i a
        - evalRaw (p := p) (R := R) (S := S) hR hZ n i b := by
  rw [RawFormExpr.sub, evalRaw_add, evalRaw_neg, sub_eq_add_neg]

/- The explicit `LevelDGA`-typed version of the evaluator.  Keeping this
   coercion at the presentation boundary avoids repeatedly asking elaboration
   to unfold the large `rawPDLevel` record. -/
def evalRawLevel (n i : ℕ) (e : RawFormExpr p R S n i) :
    (rawPDLevel p hR hZ n).P i := by
  simpa only [rawPDLevel] using (evalRaw p hR hZ n i e)

theorem evalRawLevel_add (n i : ℕ)
    (a b : RawFormExpr p R S n i) :
    evalRawLevel p hR hZ n i (RawFormExpr.add a b) =
      evalRawLevel p hR hZ n i a + evalRawLevel p hR hZ n i b := by
  unfold evalRawLevel
  convert evalRaw_add p hR hZ n i a b using 1 <;> rfl

theorem evalRawLevel_zero (n i : ℕ) :
    evalRawLevel p hR hZ n i (RawFormExpr.zero : RawFormExpr p R S n i) = 0 := by
  unfold evalRawLevel
  rfl

theorem evalRawLevel_neg (n i : ℕ) (a : RawFormExpr p R S n i) :
    evalRawLevel p hR hZ n i (RawFormExpr.neg a) =
      -evalRawLevel p hR hZ n i a := by
  unfold evalRawLevel
  change -evalRaw p hR hZ n i a = -evalRaw p hR hZ n i a
  rfl

theorem evalRawLevel_smul (n i : ℕ) (c : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i) :
    evalRawLevel p hR hZ n i (RawFormExpr.smul c a) =
      c • evalRawLevel p hR hZ n i a := by
  unfold evalRawLevel
  rfl

theorem evalRawLevel_sub (n i : ℕ)
    (a b : RawFormExpr p R S n i) :
    evalRawLevel p hR hZ n i (RawFormExpr.sub p R S n i a b) =
      evalRawLevel p hR hZ n i a - evalRawLevel p hR hZ n i b := by
  unfold evalRawLevel
  convert evalRaw_sub p hR hZ n i a b using 1 <;> rfl

set_option maxHeartbeats 800000 in
theorem evalRaw_surjective (n i : ℕ) :
    Function.Surjective (evalRaw (p := p) (R := R) (S := S) hR hZ n i) := by
  letI := truncatedWittAlg p hR hZ n
  match i with
  | 0 =>
    intro x
    exact ⟨.coeff x, rfl⟩
  | q + 1 =>
    intro x
    have hspan : x ∈ Submodule.span (TruncatedWittVector p n S)
        (Set.range fun g : Fin (q + 1) → TruncatedWittVector p n S =>
          (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
              (fun i => universalPDDerivation (TruncatedWittVector p n R)
                (truncVerschiebungIdealPD n hZ) (g i)) :
            @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
              (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
              (truncVerschiebungIdealPD n hZ) (q + 1))) := by
      rw [span_pdOmega_exact_eq_top (A := TruncatedWittVector p n R)
        (B := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ) q]
      trivial
    have key : ∀ y ∈ Submodule.span (TruncatedWittVector p n S)
        (Set.range fun g : Fin (q + 1) → TruncatedWittVector p n S =>
          (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
              (fun i => universalPDDerivation (TruncatedWittVector p n R)
                (truncVerschiebungIdealPD n hZ) (g i)) :
            @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
              (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
              (truncVerschiebungIdealPD n hZ) (q + 1))),
        ∃ ey, evalRaw (p := p) (R := R) (S := S) hR hZ n (q + 1) ey = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨g, rfl⟩
        exact ⟨.gen g, rfl⟩
      | zero => exact ⟨.zero, rfl⟩
      | add y z _ _ ihy ihz =>
        rcases ihy with ⟨ey, rfl⟩
        rcases ihz with ⟨ez, rfl⟩
        exact ⟨.add ey ez, rfl⟩
      | smul c y _ ihy =>
        rcases ihy with ⟨ey, rfl⟩
        exact ⟨.smul c ey, rfl⟩
    exact key x hspan

end DRW

end
