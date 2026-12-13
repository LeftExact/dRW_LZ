import MyProject.dRW_LZ.CrossLevelDescent
import MyProject.dRW_LZ.RawFormExpr
import MyProject.dRW_LZ.VerschiebungMap
import MyProject.dRW_LZ.ProjectionFormula
import MyProject.dRW_LZ.FrobeniusCrossDefs
import MyProject.dRW_LZ.PDMapDegreeCast
import MyProject.dRW_LZ.PDMapMultiplicativity
import MyProject.dRW_LZ.RestrictionDegreeCast
import MyProject.dRW_LZ.RestrictionRawLevel
import MyProject.dRW_LZ.FrobeniusTrunc

/-!
# One honest induction stage for Theorem 5.6

This file is the previous-level version of the M5--M7 scaffolding.  Unlike the
early raw smoke tests, the codomain of the raw Frobenius is an arbitrary
already-constructed previous level.
-/

open DRW DRWWittVector WittVector

noncomputable section

universe u v w

namespace DRW

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/- The fixed-level DGA carried by a finite FV-pro-complex.  Keeping this
projection explicit lets the induction data use the previous level's actual
FV/FdV axioms instead of an unrelated abstract DGA. -/
def levelDGAOfFV (C : FVProComplex p R S) (n : ℕ) : LevelDGA p S n where
  P := C.P n
  mul := @C.mul n
  one := C.one n
  d := @C.d n
  scalar := C.scalar n
  d_sq := by intro i x; exact C.d_sq x
  d_add := by intro i x y; exact C.d_add x y
  mul_add := by intro i j x y z; exact C.mul_add x y z
  add_mul := by intro i j x y z; exact C.add_mul x y z
  one_mul := by intro i x; exact C.one_mul x
  mul_one := by intro i x; exact C.mul_one x
  mul_assoc := by intro i j k x y z; exact C.mul_assoc x y z
  d_mul := by intro i j x y; exact C.d_mul x y
  scalar_mul := by intro x y; exact C.scalar_mul n x y
  scalar_one := C.scalar_one n
  scalar_mul' := by intro i a x; exact C.scalar_mul' a x

/-- Data available from the already-constructed previous level in one
induction step.  The raw expressions still present elements, but they now
evaluate into the previous level rather than into raw `U_n`. -/
structure PreviousLevelData (p : ℕ) [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) (n : ℕ) where
  level : LevelDGA.{v, v} p S n
  eval : ∀ i, RawFormExpr p R S n i → level.P i
  eval_surjective : ∀ i, Function.Surjective (eval i)
  eval_add : ∀ i (a b : RawFormExpr p R S n i),
    eval i (RawFormExpr.add a b) = eval i a + eval i b
  eval_sub : ∀ i (a b : RawFormExpr p R S n i),
    eval i (RawFormExpr.sub p R S n i a b) = eval i a - eval i b

/- A previous level together with the full finite FV structure.  The
presentation evaluator is retained as data because its surjectivity is what
makes the Verschiebung quotient well-defined. -/
structure PreviousFVLevelData (n : ℕ) where
  complex : FVProComplex.{v, v, v} p R S
  eval : ∀ i, RawFormExpr p R S n i → (levelDGAOfFV p complex n).P i
  eval_surjective : ∀ i, Function.Surjective (eval i)
  eval_add : ∀ i (a b : RawFormExpr p R S n i),
    eval i (RawFormExpr.add a b) = eval i a + eval i b
  eval_sub : ∀ i (a b : RawFormExpr p R S n i),
    eval i (RawFormExpr.sub p R S n i a b) = eval i a - eval i b

def PreviousFVLevelData.toPreviousLevelData {n : ℕ}
    (D : PreviousFVLevelData (p := p) (R := R) (S := S) n) :
      PreviousLevelData p hR hZ n where
  level := levelDGAOfFV p D.complex n
  eval := D.eval
  eval_surjective := D.eval_surjective
  eval_add := D.eval_add
  eval_sub := D.eval_sub

/-- The raw level at `n` as a degenerate previous-level datum.  This keeps the
old scaffold available as a specialization, while the main M6 interface is now
properly previous-level-valued. -/
def rawPreviousLevelData (n : ℕ) : PreviousLevelData p hR hZ n where
  level := rawPDLevel p hR hZ n
  eval := evalRaw p hR hZ n
  eval_surjective := evalRaw_surjective p hR hZ n
  eval_add := evalRaw_add p hR hZ n
  eval_sub := evalRaw_sub p hR hZ n

/- A genuine factor from the raw level into an already constructed previous
level.  Surjectivity of `PreviousLevelData.eval` is deliberately not used to
define this object: a representative choice alone does not preserve products
or the differential.  The fields below are exactly the structure needed to
compose such a factor with an all-degree Frobenius transport. -/
structure RawLevelFactorData (n : ℕ) (prev : PreviousLevelData p hR hZ n) where
  map : LevelDGA.Hom (rawPDLevel p hR hZ n) prev.level

/- The raw-level specialization is the identity factor.  Keeping this
specialization available makes the interface testable without weakening the
arbitrary-previous-level statement. -/
def rawLevelFactorData (n : ℕ) : RawLevelFactorData p hR hZ n
    (rawPreviousLevelData p hR hZ n) where
  map := {
    toFun := fun i x => x
    map_add := by intro i x y; rfl
    map_mul := by intro i j x y; rfl
    map_one := rfl
    map_d := by intro i x; rfl
    map_scalar := by intro x; rfl }

/-
/- A previous-level presentation induced by a genuine surjective DGA factor
from the raw presentation.  This is the bridge used by the finite-stage
tower: it records an evaluator without choosing representatives in the
target. -/
def previousLevelDataOfFactor {n : ℕ}
    (level : LevelDGA p S n)
    (factor : LevelDGA.Hom (rawPDLevel p hR hZ n) level)
    (factor_surjective : ∀ i, Function.Surjective (factor.toFun i)) :
    PreviousLevelData p hR hZ n where
  level := level
  eval := fun i e => factor.toFun i
    (by simpa only [rawPDLevel] using (evalRaw p hR hZ n i e))
  eval_surjective := by
    intro i x
    rcases factor_surjective i x with ⟨y, hy⟩
    rcases evalRaw_surjective p hR hZ n i y with ⟨e, he⟩
    refine ⟨e, ?_⟩
    change factor.toFun i (evalRaw p hR hZ n i e) = x
    rw [he, hy]
  eval_add := by
    intro i a b
    change factor.toFun i (evalRaw p hR hZ n i (RawFormExpr.add a b)) = _
    rw [evalRaw_add, factor.map_add]
  eval_sub := by
    intro i a b
    change factor.toFun i (evalRaw p hR hZ n i
      (RawFormExpr.sub p R S n i a b)) = _
    rw [evalRaw_sub, factor.map_sub]
 -/

/- The same presentation bridge with the raw evaluator explicitly typed as a
   `LevelDGA` element. -/
def previousLevelDataOfFactor {n : ℕ}
    (level : LevelDGA p S n)
    (factor : LevelDGA.Hom (rawPDLevel p hR hZ n) level)
    (factor_surjective : ∀ i, Function.Surjective (factor.toFun i)) :
    PreviousLevelData p hR hZ n where
  level := level
  eval := fun i e => factor.toFun i (evalRawLevel p hR hZ n i e)
  eval_surjective := by
    intro i x
    rcases factor_surjective i x with ⟨y, hy⟩
    rcases evalRaw_surjective p hR hZ n i y with ⟨e, he⟩
    refine ⟨e, ?_⟩
    have he' : evalRawLevel p hR hZ n i e = y := by
      unfold evalRawLevel
      convert he using 1 <;> rfl
    dsimp
    rw [he', hy]
  eval_add := by
    intro i a b
    rw [evalRawLevel_add, factor.map_add]
  eval_sub := by
    intro i a b
    rw [evalRawLevel_sub, factor.map_sub]

/- A finite-stage evaluator should carry the raw DGA factor itself.  The
   weaker `PreviousLevelData` interface is retained for quotient mechanics,
   but this bridge records the multiplicative/differential facts needed when
   proving Frobenius and Verschiebung compatibility. -/
structure PreviousLevelFactorData (n : ℕ) where
  level : LevelDGA.{v, v} p S n
  factor : LevelDGA.Hom (rawPDLevel p hR hZ n) level
  factor_surjective : ∀ i, Function.Surjective (factor.toFun i)

def PreviousLevelFactorData.toPreviousLevelData
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n) :
    PreviousLevelData p hR hZ n :=
  previousLevelDataOfFactor p hR hZ D.level D.factor D.factor_surjective

theorem PreviousLevelFactorData.eval_eq
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (i : ℕ) (e : RawFormExpr p R S n i) :
    (D.toPreviousLevelData).eval i e =
      D.factor.toFun i (evalRawLevel p hR hZ n i e) := rfl

theorem PreviousLevelFactorData.eval_smul
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (e : RawFormExpr p R S n i) :
    (D.toPreviousLevelData).eval i (.smul c e) =
      c • (D.toPreviousLevelData).eval i e := by
  rw [D.eval_eq, D.eval_eq]
  rw [show evalRawLevel p hR hZ n i (.smul c e) =
      c • evalRawLevel p hR hZ n i e by
        unfold evalRawLevel
        cases i <;> rfl]
  exact LevelDGA.Hom.map_smul D.factor c
    (evalRawLevel p hR hZ n i e)

/-- The seed submodules for the first ideal `I_{n+1}`, now formed from
expressions that vanish in the actual previous level. -/
def stageVerschiebungSeeds (n : ℕ) (prev : PreviousLevelData p hR hZ n)
    (i : ℕ) :
    Submodule (TruncatedWittVector p (n + 1) S)
      ((rawPDLevel p hR hZ (n + 1)).P i) :=
  Submodule.span (TruncatedWittVector p (n + 1) S)
    (Set.range fun e : {e : RawFormExpr p R S n i // prev.eval i e = 0} =>
      evalRaw p hR hZ (n + 1) i (Vexpr p i e.val))

/-- The first, previous-level-correct ideal `I_{n+1}`. -/
def stageVerschiebungIdeal (n : ℕ) (prev : PreviousLevelData p hR hZ n) :
    LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n + 1)
      (rawPDLevel p hR hZ (n + 1)) :=
  LevelDGA.HomogeneousDGAIdeal.fromSeeds (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungSeeds p hR hZ n prev)

/-- The first quotient `U_{n+1}/I_{n+1}` for the honest induction stage. -/
def stageOverlineLevel (n : ℕ) (prev : PreviousLevelData p hR hZ n) :
    LevelDGA p S (n + 1) :=
  LevelDGA.HomogeneousDGAIdeal.quotientLevel p
    (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n prev)

/-- The first quotient map. -/
def stageOverlineQuotHom (n : ℕ) (prev : PreviousLevelData p hR hZ n) :
    LevelDGA.Hom (rawPDLevel p hR hZ (n + 1))
      (stageOverlineLevel p hR hZ n prev) :=
  (stageVerschiebungIdeal p hR hZ n prev).quotientHom

/-- The seed generators of `I_{n+1}` are in the ideal by construction. -/
theorem stageVerschiebungSeeds_mem (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (e : RawFormExpr p R S n i) (he : prev.eval i e = 0) :
    evalRaw p hR hZ (n + 1) i (Vexpr p i e)
      ∈ (stageVerschiebungIdeal p hR hZ n prev).carrier i :=
  LevelDGA.mem_fromSeeds_of_mem _ _ i _
    (Submodule.subset_span ⟨⟨e, he⟩, rfl⟩)

/-! The positive-degree generator calculation used by the raw M5 seed proof.
It is deliberately stated for the raw cross itself: the degree-one
contraction law sends each `d(V ξ)` to `d ξ`, and the exterior cross map then
acts componentwise on exact wedges. -/
theorem frobeniusCross_rawGen_V
    (n q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    frobeniusCross p hR hZ n φ (q + 1)
        (evalRaw p hR hZ (n + 1) (q + 1)
          (Vexpr p (q + 1) (.gen g))) =
      (p : TruncatedWittVector p n S) •
        evalRaw p hR hZ n (q + 1) (.gen g) := by
  unfold Vexpr evalRaw frobeniusCross rawGen
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  change frobeniusTransport p hR hZ n q φ.map
      ((TruncatedWittVector.truncVerschiebung n 1) •
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun j => @universalPDDerivation
            (TruncatedWittVector p (n + 1) S) _
            (TruncatedWittVector p (n + 1) R) _
            (truncatedWittAlg p hR hZ (n + 1))
            (truncVerschiebungIdeal (n + 1) hZ)
            (truncVerschiebungIdealPD (n + 1) hZ)
            (TruncatedWittVector.truncVerschiebung n (g j))))) = _
  rw [frobeniusTransport_smul p hR hZ n q φ.map]
  have hFV :
      TruncatedWittVector.truncFrobenius n
          (TruncatedWittVector.truncVerschiebung n (1 : TruncatedWittVector p n S)) =
        (p : TruncatedWittVector p n S) • 1 := by
    cases n with
    | zero =>
      apply TruncatedWittVector.ext
      intro i
      exact Fin.elim0 i
    | succ n =>
      change WittVector.truncate (n + 1)
          (WittVector.frobenius
            (WittVector.truncateFun (n + 2)
              (WittVector.verschiebung
                ((1 : TruncatedWittVector p (n + 1) S).out))).out) = _
      rw [WittVector.out_truncateFun,
        DRWWittVector.frobenius_init_truncate,
        WittVector.frobenius_verschiebung, map_mul]
      have hout :
          (TruncatedWittVector.out
              (1 : TruncatedWittVector p (n + 1) S)) =
            (1 : WittVector p S) := truncOut_one p n
      rw [hout]
      simp [mul_comm]
  rw [hFV]
  simp [smul_smul]
  have htransport :
      frobeniusTransport p hR hZ n q φ.map
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun j => @universalPDDerivation
            (TruncatedWittVector p (n + 1) S) _
            (TruncatedWittVector p (n + 1) R) _
            (truncatedWittAlg p hR hZ (n + 1))
            (truncVerschiebungIdeal (n + 1) hZ)
            (truncVerschiebungIdealPD (n + 1) hZ)
            (TruncatedWittVector.truncVerschiebung n (g j)))) =
        exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
          (fun j => @universalPDDerivation
            (TruncatedWittVector p n S) _
            (TruncatedWittVector p n R) _
            (truncatedWittAlg p hR hZ n)
            (truncVerschiebungIdeal n hZ)
            (truncVerschiebungIdealPD n hZ) (g j)) := by
    unfold frobeniusTransport
    rw [@exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1)
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map
    (fun j => @universalPDDerivation
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p (n + 1) R) _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (TruncatedWittVector.truncVerschiebung n (g j)))]
    congr 2
    funext j
    exact φ.contract.1 (g j)
  rw [htransport]

theorem frobeniusCross_rawGen_V_zero
    (n q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S)
    (hzero : evalRaw p hR hZ n (q + 1) (.gen g) = 0) :
    frobeniusCross p hR hZ n φ (q + 1)
        (evalRaw p hR hZ (n + 1) (q + 1)
          (Vexpr p (q + 1) (.gen g))) = 0 := by
  rw [frobeniusCross_rawGen_V p hR hZ n q φ g, hzero]
  simp

/- The unweighted exact-wedge calculation used when the normalized
   expression carries its coefficient separately. -/
theorem frobeniusCross_rawGen_dV
    (n q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    frobeniusCross p hR hZ n φ (q + 1)
        (evalRaw p hR hZ (n + 1) (q + 1)
          (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j)))) =
      evalRaw p hR hZ n (q + 1) (.gen g) := by
  unfold evalRaw rawGen frobeniusCross
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  change (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1)
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun j => @universalPDDerivation
          (TruncatedWittVector p (n + 1) S) _
          (TruncatedWittVector p (n + 1) R) _
          (truncatedWittAlg p hR hZ (n + 1))
          (truncVerschiebungIdeal (n + 1) hZ)
          (truncVerschiebungIdealPD (n + 1) hZ)
          (TruncatedWittVector.truncVerschiebung n (g j)))) = _
  rw [@exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1)
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map
    (fun j => @universalPDDerivation
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p (n + 1) R) _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (TruncatedWittVector.truncVerschiebung n (g j)))]
  congr 2
  funext j
  exact φ.contract.1 (g j)

theorem frobeniusCross_dV_coeff
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p n S) :
    frobeniusCross p hR hZ n φ 1
      ((rawPDLevel p hR hZ (n + 1)).d
        (evalRawLevel p hR hZ (n + 1) 0
          (Vexpr p 0 (.coeff b)))) =
    (rawPDLevel p hR hZ n).d
        (evalRawLevel p hR hZ n 0 (.coeff b)) := by
  unfold evalRawLevel Vexpr VexprAcc
  simp only [one_mul]
  change frobeniusCross p hR hZ n φ 1
      ((rawPDLevel p hR hZ (n + 1)).d
        (evalRawLevel p hR hZ (n + 1) 0
          (.coeff (TruncatedWittVector.truncVerschiebung n b)))) =
    (rawPDLevel p hR hZ n).d
      (evalRawLevel p hR hZ n 0 (.coeff b))
  rw [show (rawPDLevel p hR hZ (n + 1)).d
      (evalRawLevel p hR hZ (n + 1) 0
        (.coeff (TruncatedWittVector.truncVerschiebung n b))) =
      evalRawLevel p hR hZ (n + 1) 1
        (.gen (fun _ : Fin 1 =>
          TruncatedWittVector.truncVerschiebung n b)) by rfl]
  rw [show (rawPDLevel p hR hZ n).d
      (evalRawLevel p hR hZ n 0 (.coeff b)) =
      evalRawLevel p hR hZ n 1 (.gen (fun _ : Fin 1 => b)) by rfl]
  change frobeniusCross p hR hZ n φ 1
      (evalRawLevel p hR hZ (n + 1) 1
        (.gen (fun _ : Fin 1 =>
          TruncatedWittVector.truncVerschiebung n b))) =
    evalRawLevel p hR hZ n 1 (.gen (fun _ : Fin 1 => b))
  exact frobeniusCross_rawGen_dV p hR hZ n 0 φ (fun _ => b)

theorem frobeniusCross_dV_gen_zero
    (n q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    frobeniusCross p hR hZ n φ (q + 2)
      ((rawPDLevel p hR hZ (n + 1)).d
        (evalRawLevel p hR hZ (n + 1) (q + 1)
          (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j))))) = 0 := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  have hs : (rawPDLevel p hR hZ (n + 1)).d
      (evalRawLevel p hR hZ (n + 1) (q + 1)
        (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j)))) = 0 := by
    unfold evalRawLevel
    change @pdDeRhamDifferential
      (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)
      (rawGen p hR hZ (n + 1) q
        (fun j => TruncatedWittVector.truncVerschiebung n (g j))) = 0
    exact pdDeRhamDifferential_exact_iMulti
      (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (truncVerschiebungIdealPD (n + 1) hZ) q
      (fun j => TruncatedWittVector.truncVerschiebung n (g j))
  rw [hs]
  change frobeniusTransport p hR hZ n (q + 1) φ.map 0 = 0
  exact frobeniusTransport_zero p hR hZ n (q + 1) φ.map

theorem PreviousLevelFactorData.frobeniusAlgebra_dV_coeff
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p n S) :
    D.factor.toFun 1
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1
          ((rawPDLevel p hR hZ (n + 1)).d
            (evalRawLevel p hR hZ (n + 1) 0
              (Vexpr p 0 (.coeff b))))) =
      D.factor.toFun 1
        ((rawPDLevel p hR hZ n).d
          (evalRawLevel p hR hZ n 0 (.coeff b))) := by
  rw [show (rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1 =
      frobeniusCross p hR hZ n φ 1 by rfl]
  rw [frobeniusCross_dV_coeff p hR hZ n φ b]

theorem PreviousLevelFactorData.frobeniusAlgebra_dV_coeff_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p n S)
    (hzero : (D.toPreviousLevelData).eval 0 (.coeff b) = 0) :
    D.factor.toFun 1
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1
          ((rawPDLevel p hR hZ (n + 1)).d
            (evalRawLevel p hR hZ (n + 1) 0
              (Vexpr p 0 (.coeff b))))) = 0 := by
  rw [PreviousLevelFactorData.frobeniusAlgebra_dV_coeff
    (p := p) (hR := hR) (hZ := hZ) D φ b]
  rw [D.factor.map_d]
  have hz : D.factor.toFun 0
      (evalRawLevel p hR hZ n 0 (.coeff b)) = 0 := by
    rw [← D.eval_eq]
    exact hzero
  rw [hz, LevelDGA.d_zero]

theorem PreviousLevelFactorData.frobeniusAlgebra_smul_gen_V
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (c : TruncatedWittVector p n S)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    D.factor.toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
          (evalRaw p hR hZ (n + 1) (q + 1)
            (Vexpr p (q + 1) (.smul c (.gen g))))) =
      (p : TruncatedWittVector p n S) •
        (D.toPreviousLevelData).eval (q + 1) (.smul c (.gen g)) := by
  unfold Vexpr VexprAcc
  simp only [one_mul]
  change D.factor.toFun (q + 1)
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
        ((TruncatedWittVector.truncVerschiebung n c) •
          evalRawLevel p hR hZ (n + 1) (q + 1)
            (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j))))) = _
  change D.factor.toFun (q + 1)
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
        ((TruncatedWittVector.truncVerschiebung n c) •
          evalRawLevel p hR hZ (n + 1) (q + 1)
            (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j))))) =
    (p : TruncatedWittVector p n S) •
      D.factor.toFun (q + 1)
        (evalRawLevel p hR hZ n (q + 1) (.smul c (.gen g)))
  rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_smul]
  rw [TruncatedWittVector.truncFV_alias (p := p) n c]
  have hD : frobeniusCross p hR hZ n φ (q + 1)
      (evalRawLevel p hR hZ (n + 1) (q + 1)
        (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j)))) =
      evalRawLevel p hR hZ n (q + 1) (.gen g) := by
    unfold evalRawLevel
    exact frobeniusCross_rawGen_dV p hR hZ n q φ g
  rw [show (rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1) =
      frobeniusCross p hR hZ n φ (q + 1) by rfl, hD]
  rw [show evalRawLevel p hR hZ n (q + 1) (.smul c (.gen g)) =
      c • evalRawLevel p hR hZ n (q + 1) (.gen g) by
        unfold evalRawLevel
        rfl]
  have hsmul := D.factor.map_smul (i := q + 1) c
    (evalRawLevel p hR hZ n (q + 1) (.gen g))
  rw [hsmul]
  rw [D.factor.map_smul (i := q + 1) (p • c)
    (evalRawLevel p hR hZ n (q + 1) (.gen g))]
  simp [smul_smul, mul_comm]

/- The factor-level form of the corrected generator calculation.  Unlike the
   weaker presentation interface, this statement uses the actual raw DGA
   factor, so the previous-level value is definitionally the image of the
   raw exact generator. -/
theorem PreviousLevelFactorData.frobeniusAlgebra_gen_V
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    D.factor.toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
          (evalRaw p hR hZ (n + 1) (q + 1)
            (Vexpr p (q + 1) (.gen g)))) =
      (p : TruncatedWittVector p n S) •
        (D.toPreviousLevelData).eval (q + 1) (.gen g) := by
  rw [show (rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1) =
      frobeniusCross p hR hZ n φ (q + 1) by rfl]
  rw [frobeniusCross_rawGen_V p hR hZ n q φ g]
  rw [D.eval_eq]
  exact D.factor.map_smul (p : TruncatedWittVector p n S)
    (evalRawLevel p hR hZ n (q + 1) (.gen g))

theorem PreviousLevelFactorData.frobeniusAlgebra_gen_V_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p n S)
    (hzero : (D.toPreviousLevelData).eval (q + 1) (.gen g) = 0) :
    D.factor.toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
          (evalRaw p hR hZ (n + 1) (q + 1)
            (Vexpr p (q + 1) (.gen g)))) = 0 := by
  rw [PreviousLevelFactorData.frobeniusAlgebra_gen_V
    (p := p) (hR := hR) (hZ := hZ) D q φ g, hzero, smul_zero]
  rfl

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i
            (VexprAcc p i c (.zero)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i (evalRawLevel p hR hZ n i (.zero))) := by
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i 0) = _
  rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_zero,
    D.factor.map_zero]
  rw [show evalRawLevel p hR hZ n i (.zero) = 0 by rfl]
  rw [D.factor.map_zero]
  change 0 = (p : TruncatedWittVector p n S) • (c • 0)
  simp

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_add
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (a b : RawFormExpr p R S n i)
    (ha : D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i (evalRawLevel p hR hZ n i a)))
    (hb : D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i (evalRawLevel p hR hZ n i b))) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i
            (VexprAcc p i c (.add a b)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i
          (evalRawLevel p hR hZ n i (.add a b))) := by
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a) +
          evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b))) = _
  rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_add,
    D.factor.map_add, ha, hb,
    show evalRawLevel p hR hZ n i (.add a b) =
      evalRawLevel p hR hZ n i a + evalRawLevel p hR hZ n i b by
        exact evalRawLevel_add p hR hZ n i a b]
  rw [D.factor.map_add]
  simpa [smul_smul] using (smul_add ((p : TruncatedWittVector p n S) • c)
    (D.factor.toFun i (evalRawLevel p hR hZ n i a))
    (D.factor.toFun i (evalRawLevel p hR hZ n i b))).symm

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_neg
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i (evalRawLevel p hR hZ n i a))) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i
            (VexprAcc p i c (.neg a)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i
          (evalRawLevel p hR hZ n i (.neg a))) := by
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (-evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a))) = _
  rw [(rawFrobeniusAlgebraCross p hR hZ n φ).map_neg,
    D.factor.map_neg, ha,
    show evalRawLevel p hR hZ n i (.neg a) =
      -evalRawLevel p hR hZ n i a by
        exact evalRaw_neg p hR hZ n i a]
  rw [← neg_smul]
  rw [D.factor.map_neg]
  simpa [smul_smul] using
    (smul_neg ((p : TruncatedWittVector p n S) * c)
      (D.factor.toFun i (evalRawLevel p hR hZ n i a))).symm

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_smul
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c d : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a))) =
      (p : TruncatedWittVector p n S) •
        ((c * d) • D.factor.toFun i (evalRawLevel p hR hZ n i a))) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i
            (VexprAcc p i c (.smul d a)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i
          (evalRawLevel p hR hZ n i (.smul d a))) := by
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a))) = _
  rw [ha]
  rw [show evalRawLevel p hR hZ n i (.smul d a) =
      d • evalRawLevel p hR hZ n i a by
        unfold evalRawLevel
        rfl]
  rw [D.factor.map_smul]
  simp [smul_smul, mul_assoc, mul_comm, mul_left_comm]

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_coeff
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (c b : TruncatedWittVector p n S) :
    D.factor.toFun 0
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 0
          (evalRawLevel p hR hZ (n + 1) 0
            (VexprAcc p 0 c (.coeff b)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun 0
          (evalRawLevel p hR hZ n 0 (.coeff b))) := by
  change D.factor.toFun 0
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 0
        (TruncatedWittVector.truncVerschiebung n (c * b))) = _
  change D.factor.toFun 0
      (TruncatedWittVector.truncFrobenius n
        (TruncatedWittVector.truncVerschiebung n (c * b))) = _
  rw [TruncatedWittVector.truncFV_alias (p := p) n (c * b)]
  have harg : (p • (c * b) : TruncatedWittVector p n S) =
      (p : TruncatedWittVector p n S) •
        evalRawLevel p hR hZ n 0 (.coeff (c * b)) := by
    change p • (c * b) = (p : TruncatedWittVector p n S) * (c * b)
    rw [nsmul_eq_mul]
  rw [harg]
  rw [show evalRawLevel p hR hZ n 0 (.coeff (c * b)) =
      c • evalRawLevel p hR hZ n 0 (.coeff b) by rfl]
  rw [D.factor.map_smul]
  rw [D.factor.map_smul (i := 0) c
    (evalRawLevel p hR hZ n 0 (.coeff b))]

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_gen
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (q : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (c : TruncatedWittVector p n S)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    D.factor.toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
          (evalRawLevel p hR hZ (n + 1) (q + 1)
            (VexprAcc p (q + 1) c (.gen g)))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun (q + 1)
          (evalRawLevel p hR hZ n (q + 1) (.gen g))) := by
  have h := PreviousLevelFactorData.frobeniusAlgebra_smul_gen_V
    (p := p) (hR := hR) (hZ := hZ) D q φ c g
  rw [D.eval_eq] at h
  rw [show evalRawLevel p hR hZ n (q + 1) (.smul c (.gen g)) =
      c • evalRawLevel p hR hZ n (q + 1) (.gen g) by
        unfold evalRawLevel
        rfl,
    D.factor.map_smul] at h
  unfold evalRawLevel
  unfold evalRawLevel at h
  simp only [Vexpr, VexprAcc, one_mul] at h
  change D.factor.toFun (q + 1)
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (q + 1)
        (evalRaw p hR hZ (n + 1) (q + 1)
          (.smul (TruncatedWittVector.truncVerschiebung n c)
            (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j)))))) = _
  exact h

theorem PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_factor
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (e : RawFormExpr p R S n i) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c e))) =
      (p : TruncatedWittVector p n S) •
        (c • D.factor.toFun i (evalRawLevel p hR hZ n i e)) := by
  induction e generalizing c with
  | zero =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_zero
        (p := p) (hR := hR) (hZ := hZ) D φ (i := _) (c := c)
  | add a b iha ihb =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_add
        (p := p) (hR := hR) (hZ := hZ) D φ (i := _) (c := c) a b
        (iha c) (ihb c)
  | neg a iha =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_neg
        (p := p) (hR := hR) (hZ := hZ) D φ (i := _) (c := c) a (iha c)
  | smul d a iha =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_smul
        (p := p) (hR := hR) (hZ := hZ) D φ (i := _) (c := c) d a
        (iha (c := c * d))
  | coeff b =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_coeff
        (p := p) (hR := hR) (hZ := hZ) D φ c b
  | @gen k g =>
      exact PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_gen
        (p := p) (hR := hR) (hZ := hZ) D k φ c g

theorem PreviousLevelFactorData.frobeniusAlgebra_Vexpr
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (e : RawFormExpr p R S n i) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))) =
      (p : TruncatedWittVector p n S) •
        (D.toPreviousLevelData).eval i e := by
  have h := PreviousLevelFactorData.frobeniusAlgebra_VexprAcc_factor
    (p := p) (hR := hR) (hZ := hZ) D φ i 1 e
  rw [D.eval_eq]
  unfold Vexpr
  rw [smul_smul, mul_one] at h
  exact h

theorem PreviousLevelFactorData.frobeniusAlgebra_Vexpr_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (e : RawFormExpr p R S n i)
    (hzero : (D.toPreviousLevelData).eval i e = 0) :
    D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
          (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))) = 0 := by
  rw [PreviousLevelFactorData.frobeniusAlgebra_Vexpr
    (p := p) (hR := hR) (hZ := hZ) D φ i e, hzero, smul_zero]
  rfl

theorem PreviousLevelFactorData.frobeniusAlgebra_kills_V_seed_generator
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (k : ℕ) (e : RawFormExpr p R S n k)
    (he : (D.toPreviousLevelData).eval k e = 0) :
    D.factor.toFun k
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun k
        (evalRawLevel p hR hZ (n + 1) k (Vexpr p k e))) = 0 := by
  exact PreviousLevelFactorData.frobeniusAlgebra_Vexpr_zero
    (p := p) (hR := hR) (hZ := hZ) D φ k e he

/-- The class of a syntactic Verschiebung expression in the first quotient. -/
def stageVgenClass (n i : ℕ) (prev : PreviousLevelData p hR hZ n)
    (e : RawFormExpr p R S n i) :
    (stageOverlineLevel p hR hZ n prev).P i :=
  (stageOverlineQuotHom p hR hZ n prev).toFun i
    (evalRaw p hR hZ (n + 1) i (Vexpr p i e))

/-- Well-definedness of the previous-level Verschiebung presentation. -/
theorem stageVgenClass_congr (n i : ℕ) (prev : PreviousLevelData p hR hZ n)
    (e e' : RawFormExpr p R S n i)
    (h : prev.eval i e = prev.eval i e') :
    stageVgenClass p hR hZ n i prev e =
      stageVgenClass p hR hZ n i prev e' := by
  refine (Submodule.Quotient.eq
    (p := (stageVerschiebungIdeal p hR hZ n prev).carrier i)).mpr ?_
  have hdiff : prev.eval i (RawFormExpr.sub p R S n i e e') = 0 := by
    rw [prev.eval_sub, h, sub_self]
  have hseed := stageVerschiebungSeeds_mem p hR hZ n i prev
    (RawFormExpr.sub p R S n i e e') hdiff
  have hVe : evalRaw p hR hZ (n + 1) i
      (Vexpr p i (RawFormExpr.sub p R S n i e e')) =
        evalRaw p hR hZ (n + 1) i (Vexpr p i e) -
          evalRaw p hR hZ (n + 1) i (Vexpr p i e') := by
    have h1 : RawFormExpr.sub p R S n i e e' = RawFormExpr.add e (RawFormExpr.neg e') := rfl
    rw [h1, Vexpr_evalRaw_add, Vexpr_evalRaw_neg, sub_eq_add_neg]
  rw [hVe] at hseed
  exact hseed

/-- Choose a raw presentation of a previous-level element. -/
def stageChooseExpr (n i : ℕ) (prev : PreviousLevelData p hR hZ n)
    (x : prev.level.P i) : RawFormExpr p R S n i :=
  (prev.eval_surjective i x).choose

theorem stageChooseExpr_spec (n i : ℕ) (prev : PreviousLevelData p hR hZ n)
    (x : prev.level.P i) :
    prev.eval i (stageChooseExpr p hR hZ n i prev x) = x :=
  (prev.eval_surjective i x).choose_spec

/-- The genuine Verschiebung from the previous level into the first quotient. -/
def stageVerschiebungMap (n : ℕ) (prev : PreviousLevelData p hR hZ n)
    (i : ℕ) :
    prev.level.P i → (stageOverlineLevel p hR hZ n prev).P i :=
  fun x => stageVgenClass p hR hZ n i prev
    (stageChooseExpr p hR hZ n i prev x)

/-- Compute `stageVerschiebungMap` on any chosen presentation. -/
theorem stageVerschiebungMap_eq (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n) (e : RawFormExpr p R S n i)
    (x : prev.level.P i) (hx : prev.eval i e = x) :
    stageVerschiebungMap p hR hZ n prev i x =
      stageVgenClass p hR hZ n i prev e := by
  unfold stageVerschiebungMap
  exact stageVgenClass_congr p hR hZ n i prev
    (stageChooseExpr p hR hZ n i prev x) e
    (by rw [stageChooseExpr_spec, hx])

/- The descended Verschiebung is additive, independently of the chosen
presentation of a previous-level element. -/
theorem stageVerschiebungMap_add (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (x y : prev.level.P i) :
    stageVerschiebungMap p hR hZ n prev i (x + y) =
      stageVerschiebungMap p hR hZ n prev i x +
        stageVerschiebungMap p hR hZ n prev i y := by
  have hx := stageChooseExpr_spec p hR hZ n i prev x
  have hy := stageChooseExpr_spec p hR hZ n i prev y
  have hsum := prev.eval_add i
    (stageChooseExpr p hR hZ n i prev x)
    (stageChooseExpr p hR hZ n i prev y)
  rw [hx, hy] at hsum
  rw [stageVerschiebungMap_eq p hR hZ n i prev
    (RawFormExpr.add (stageChooseExpr p hR hZ n i prev x)
      (stageChooseExpr p hR hZ n i prev y)) (x + y) hsum]
  rw [show stageVgenClass p hR hZ n i prev
      (RawFormExpr.add (stageChooseExpr p hR hZ n i prev x)
        (stageChooseExpr p hR hZ n i prev y)) =
      stageVgenClass p hR hZ n i prev (stageChooseExpr p hR hZ n i prev x) +
        stageVgenClass p hR hZ n i prev (stageChooseExpr p hR hZ n i prev y) by
    unfold stageVgenClass
    rw [Vexpr_evalRaw_add]
    exact (stageOverlineQuotHom p hR hZ n prev).map_add _ _]
  rw [← stageVerschiebungMap_eq p hR hZ n i prev
    (stageChooseExpr p hR hZ n i prev x) x hx,
    ← stageVerschiebungMap_eq p hR hZ n i prev
      (stageChooseExpr p hR hZ n i prev y) y hy]

theorem stageVerschiebungMap_zero (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n) :
    stageVerschiebungMap p hR hZ n prev i (0 : prev.level.P i) = 0 := by
  have h := stageVerschiebungMap_add p hR hZ n i prev
    (0 : prev.level.P i) 0
  rw [add_zero] at h
  have h' := congrArg (fun z => z -
      stageVerschiebungMap p hR hZ n prev i 0) h
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'.symm

theorem stageVerschiebungMap_neg (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n) (x : prev.level.P i) :
    stageVerschiebungMap p hR hZ n prev i (-x) =
      -stageVerschiebungMap p hR hZ n prev i x := by
  have h := stageVerschiebungMap_add p hR hZ n i prev (-x) x
  rw [neg_add_cancel, stageVerschiebungMap_zero p hR hZ n i prev] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem stageVerschiebungMap_sub (n i : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (x y : prev.level.P i) :
    stageVerschiebungMap p hR hZ n prev i (x - y) =
      stageVerschiebungMap p hR hZ n prev i x -
        stageVerschiebungMap p hR hZ n prev i y := by
  rw [sub_eq_add_neg, stageVerschiebungMap_add,
    stageVerschiebungMap_neg, sub_eq_add_neg]

/-- Previous-level-correct statement that raw Frobenius kills `I`. -/
def StageFrobeniusKillsVerschiebungIdeal (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j) :
    Prop :=
  ∀ {j : ℕ} (x : (rawPDLevel p hR hZ (n + 1)).P j),
    x ∈ (stageVerschiebungIdeal p hR hZ n prev).carrier j →
      Fraw j x = 0

/-- Seed criterion for the previous-level-correct `Fraw_kills_I`. -/
theorem StageFrobeniusKillsVerschiebungIdeal.ofSeeds (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_add : ∀ {i : ℕ}
      (a b : (rawPDLevel p hR hZ (n + 1)).P i),
      Fraw i (a + b) = Fraw i a + Fraw i b)
    (Fraw_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
      (a : (rawPDLevel p hR hZ (n + 1)).P i),
      Fraw i (c • a) = TruncatedWittVector.truncFrobenius n c • Fraw i a)
    (Fraw_mul : ∀ {i j : ℕ}
      (x : (rawPDLevel p hR hZ (n + 1)).P i)
      (y : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw (i + j) ((rawPDLevel p hR hZ (n + 1)).mul y x) =
        prev.level.mul (Fraw j y) (Fraw i x))
    (Fraw_d : ∀ {i : ℕ}
      (x : (rawPDLevel p hR hZ (n + 1)).P i),
      Fraw (i + 1) ((rawPDLevel p hR hZ (n + 1)).d x) =
        prev.level.d (Fraw i x))
    (Fraw_kills_seeds : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → Fraw k x = 0) :
    StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw := by
  intro j x hx
  exact crossLevel_kills_fromSeeds p
    (rawPDLevel p hR hZ (n + 1)) prev.level
    (stageVerschiebungSeeds p hR hZ n prev) Fraw
    (fun a b => Fraw_add a b)
    (fun c a => Fraw_smul c a)
    (fun x y => Fraw_mul x y)
    (fun x => Fraw_d x)
    Fraw_kills_seeds x hx

/- The correct finite-stage algebraic obligations for the raw Frobenius.  It
does not impose a chain-map law; the differential identities are handled by
the separate `FdV` and Teichmuller contracts. -/
structure StageFrobeniusAlgebraData (n : ℕ)
    (prev : PreviousLevelData p hR hZ n) where
  map : ∀ i, (rawPDLevel p hR hZ (n + 1)).P i → prev.level.P i
  map_add : ∀ {i} (x y : (rawPDLevel p hR hZ (n + 1)).P i),
    map i (x + y) = map i x + map i y
  map_smul : ∀ {i} (c : TruncatedWittVector p (n + 1) S)
    (x : (rawPDLevel p hR hZ (n + 1)).P i),
    map i (c • x) = TruncatedWittVector.truncFrobenius n c • map i x
  map_mul : ∀ {i j}
    (x : (rawPDLevel p hR hZ (n + 1)).P i)
    (y : (rawPDLevel p hR hZ (n + 1)).P j),
    map (j + i) ((rawPDLevel p hR hZ (n + 1)).mul x y) =
      prev.level.mul (map i x) (map j y)
  map_one : map 0 (rawPDLevel p hR hZ (n + 1)).one = prev.level.one

def StageFrobeniusAlgebraData.ofRawCross {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (factor : RawLevelFactorData p hR hZ n prev)
    (cross : LevelDGA.FrobeniusCrossAlgebraMap
      (rawPDLevel p hR hZ (n + 1)) (rawPDLevel p hR hZ n)) :
    StageFrobeniusAlgebraData p hR hZ n prev where
  map := fun i x => factor.map.toFun i (cross.toFun i x)
  map_add := by
    intro i x y
    rw [cross.map_add, factor.map.map_add]
  map_smul := by
    intro i c x
    rw [LevelDGA.FrobeniusCrossAlgebraMap.map_smul cross,
      factor.map.map_smul]
  map_mul := by
    intro i j x y
    rw [cross.map_mul, factor.map.map_mul]
  map_one := by
    rw [cross.map_one, factor.map.map_one]

/- The degree-one Frobenius contract supplies this algebraic raw map directly;
no false `F(d b) = d(F b)` witness is requested. -/
def stageFrobeniusAlgebraDataOfDegreeOne {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (factor : RawLevelFactorData p hR hZ n prev)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    StageFrobeniusAlgebraData p hR hZ n prev :=
  StageFrobeniusAlgebraData.ofRawCross p hR hZ prev factor
    (rawFrobeniusAlgebraCross p hR hZ n φ)

theorem stageFrobeniusAlgebraDataOfDegreeOne_rawV_zero {n : ℕ}
    (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (e : RawFormExpr p R S n i)
    (hzero : (D.toPreviousLevelData).eval i e = 0) :
    (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
      D.toPreviousLevelData { map := D.factor } φ).map i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) = 0 := by
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))) = 0
  exact PreviousLevelFactorData.frobeniusAlgebra_Vexpr_zero
    (p := p) (hR := hR) (hZ := hZ) D φ i e hzero

/- The legacy finite-stage obligations for the raw Frobenius.  This packages exactly
the cross-level DGA laws needed by M6, including the Frobenius-twisted scalar
law; it does not manufacture any of these laws. -/
structure StageFrobeniusData (n : ℕ) (prev : PreviousLevelData p hR hZ n) where
  map : ∀ i, (rawPDLevel p hR hZ (n + 1)).P i → prev.level.P i
  map_add : ∀ {i} (x y : (rawPDLevel p hR hZ (n + 1)).P i),
    map i (x + y) = map i x + map i y
  map_smul : ∀ {i} (c : TruncatedWittVector p (n + 1) S)
    (x : (rawPDLevel p hR hZ (n + 1)).P i),
    map i (c • x) = TruncatedWittVector.truncFrobenius n c • map i x
  map_mul : ∀ {i j}
    (x : (rawPDLevel p hR hZ (n + 1)).P i)
    (y : (rawPDLevel p hR hZ (n + 1)).P j),
    map (j + i) ((rawPDLevel p hR hZ (n + 1)).mul x y) =
      prev.level.mul (map i x) (map j y)
  map_one : map 0 (rawPDLevel p hR hZ (n + 1)).one = prev.level.one
  map_d : ∀ {i} (x : (rawPDLevel p hR hZ (n + 1)).P i),
    map (i + 1) ((rawPDLevel p hR hZ (n + 1)).d x) = prev.level.d (map i x)

/-- Compose a proved raw cross-level Frobenius with a proved raw-to-previous
level factor.  All DGA and twisted-scalar laws come from the two inputs. -/
theorem rawFactor_map_smul {n : ℕ} {prev : PreviousLevelData p hR hZ n}
    (f : LevelDGA.Hom (rawPDLevel p hR hZ n) prev.level)
    {i : ℕ} (a : TruncatedWittVector p n S)
    (x : (rawPDLevel p hR hZ n).P i) :
    f.toFun i (a • x) = a • f.toFun i x := by
  rw [← (rawPDLevel p hR hZ n).scalar_mul' a x]
  have h : f.toFun i ((rawPDLevel p hR hZ n).mul
      ((rawPDLevel p hR hZ n).scalar a) x) =
      prev.level.mul (f.toFun 0 ((rawPDLevel p hR hZ n).scalar a))
        (f.toFun i x) := by
    convert f.map_mul ((rawPDLevel p hR hZ n).scalar a) x using 1 <;> simp
  rw [h, f.map_scalar, prev.level.scalar_mul']

theorem rawCross_map_smul {n : ℕ}
    (cross : LevelDGA.FrobeniusCrossLevelHom
      (rawPDLevel p hR hZ (n + 1)) (rawPDLevel p hR hZ n))
    {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    cross.toFun i (c • x) =
      TruncatedWittVector.truncFrobenius n c • cross.toFun i x := by
  rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c x]
  have h : cross.toFun i
      ((rawPDLevel p hR hZ (n + 1)).mul
        ((rawPDLevel p hR hZ (n + 1)).scalar c) x) =
      (rawPDLevel p hR hZ n).mul
        (cross.toFun 0 ((rawPDLevel p hR hZ (n + 1)).scalar c))
        (cross.toFun i x) := by
    convert cross.map_mul ((rawPDLevel p hR hZ (n + 1)).scalar c) x using 1 <;> simp
  rw [h, cross.map_scalar, (rawPDLevel p hR hZ n).scalar_mul']

def StageFrobeniusData.ofRawCross {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (factor : RawLevelFactorData p hR hZ n prev)
    (cross : LevelDGA.FrobeniusCrossLevelHom
      (rawPDLevel p hR hZ (n + 1)) (rawPDLevel p hR hZ n)) :
    StageFrobeniusData p hR hZ n prev where
  map := fun i x => factor.map.toFun i (cross.toFun i x)
  map_add := by
    intro i x y
    rw [cross.map_add, factor.map.map_add]
  map_smul := by
    intro i c x
    rw [rawCross_map_smul p hR hZ cross, rawFactor_map_smul p hR hZ factor.map]
  map_mul := by
    intro i j x y
    rw [cross.map_mul, factor.map.map_mul]
  map_one := by
    rw [cross.map_one, factor.map.map_one]
  map_d := by
    intro i x
    rw [cross.map_d, factor.map.map_d]

/- The degree-one Frobenius contract now supplies the raw cross-level map;
the only remaining input here is the mathematically separate seed-killing
statement needed for the first quotient. -/
def stageFrobeniusDataOfDegreeOne {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (factor : RawLevelFactorData p hR hZ n prev)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ.map (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b)) :
    StageFrobeniusData p hR hZ n prev :=
  StageFrobeniusData.ofRawCross p hR hZ prev factor
    (rawFrobeniusCross p hR hZ n φ hφ)

theorem StageFrobeniusData.map_sub {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusData p hR hZ n prev) {i : ℕ}
    (x y : (rawPDLevel p hR hZ (n + 1)).P i) :
    F.map i (x - y) = F.map i x - F.map i y := by
  rw [sub_eq_add_neg, F.map_add]
  have h := F.map_add (i := i) (-y) y
  rw [neg_add_cancel] at h
  have hz : F.map i (0 : (rawPDLevel p hR hZ (n + 1)).P i) = 0 := by
    have h0 := F.map_add (i := i)
      (0 : (rawPDLevel p hR hZ (n + 1)).P i) 0
    rw [zero_add] at h0
    have h1 := congrArg (fun z => z - F.map i (0 :
      (rawPDLevel p hR hZ (n + 1)).P i)) h0
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
  rw [hz] at h
  have hy : F.map i (-y) = -F.map i y := by
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [hy, sub_eq_add_neg]

/-
noncomputable def stageFrobeniusOverlineCross {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0) :
    LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level := by
  let hkill : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map :=
    StageFrobeniusData.kills_I_of_seeds p hR hZ F hseeds
  let hsub : ∀ (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      F.map j (a - b) = F.map j a - F.map j b :=
    fun j a b => F.map_sub a b
  let Fbar : ∀ j, (stageOverlineLevel p hR hZ n prev).P j → prev.level.P j :=
    fun j => stageFrobeniusOverline p hR hZ n j prev F.map (hsub j) hkill
  refine {
    toFun := Fbar
    map_add := ?_
    map_mul := ?_
    map_one := ?_
    map_d := ?_
    map_scalar := ?_ }
  · intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    dsimp [Fbar, stageFrobeniusOverline]
    change F.map i (a + b) = F.map i a + F.map i b
    rw [F.map_add]
  · intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change F.map (j + i)
      ((rawPDLevel p hR hZ (n + 1)).mul a b) = _
    exact F.map_mul a b
  · change F.map 0 (rawPDLevel p hR hZ (n + 1)).one = prev.level.one
    exact F.map_one
  · intro i x
    refine Quotient.inductionOn x ?_
    intro a
    change F.map (i + 1)
      ((rawPDLevel p hR hZ (n + 1)).d a) = _
    exact F.map_d a
  · intro c
    change F.map 0 ((rawPDLevel p hR hZ (n + 1)).scalar c) = _
    have hc : c • (rawPDLevel p hR hZ (n + 1)).one =
        (rawPDLevel p hR hZ (n + 1)).scalar c := by
      rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c
        ((rawPDLevel p hR hZ (n + 1)).one)]
      exact (rawPDLevel p hR hZ (n + 1)).mul_one (i := 0) _
    rw [← hc, F.map_smul, F.map_one]
    rw [← prev.level.scalar_mul'
      (TruncatedWittVector.truncFrobenius n c) prev.level.one]
    exact prev.level.mul_one _
    rw [← prev.level.scalar_mul'
      (TruncatedWittVector.truncFrobenius n c) prev.level.one]
    exact prev.level.mul_one _
    have hc2 : TruncatedWittVector.truncFrobenius n c • prev.level.one =
        prev.level.scalar (TruncatedWittVector.truncFrobenius n c) := by
      rw [← prev.level.scalar_mul'
        (TruncatedWittVector.truncFrobenius n c) prev.level.one]
      exact prev.level.mul_one _
    exact hc2
-/

theorem StageFrobeniusData.kills_I_of_seeds {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusData p hR hZ n prev)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0) :
    StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map := by
  exact StageFrobeniusKillsVerschiebungIdeal.ofSeeds p hR hZ n prev F.map
    (fun a b => F.map_add a b)
    (fun c a => F.map_smul c a)
    (fun x y => F.map_mul y x)
    (fun x => F.map_d x)
    hseeds

/- The closure step for the first ideal is formal once the raw Frobenius is
known on the syntactic Verschiebung generators. -/
theorem StageFrobeniusData.kills_seeds_of_rawV {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusData p hR hZ n prev)
    (hV : ∀ i (e : RawFormExpr p R S n i),
      F.map i (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) =
        (p : TruncatedWittVector p n S) • prev.eval i e) :
    ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0 := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      rw [hV k e]
      simp [e.property]
  | zero =>
      have h0 := F.map_add (i := k)
        (0 : (rawPDLevel p hR hZ (n + 1)).P k) 0
      rw [zero_add] at h0
      have hz : F.map k (0 : (rawPDLevel p hR hZ (n + 1)).P k) = 0 := by
        have hz' := congrArg (fun z => z - F.map k
          (0 : (rawPDLevel p hR hZ (n + 1)).P k)) h0
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz'.symm
      exact hz
  | add x y _ _ hx hy =>
      rw [F.map_add, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [F.map_smul, hx, smul_zero]

/- The actual seed obligation only asks that the raw Frobenius vanish on
the expressions whose previous-level value is zero.  In positive degree the
Verschiebung contract gives the previous value itself (not `p` times it), so
the stronger `kills_seeds_of_rawV` hypothesis above is not the right
interface for the general induction step. -/
theorem StageFrobeniusData.kills_seeds_of_rawV_zero {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusData p hR hZ n prev)
    (hVzero : ∀ i (e : RawFormExpr p R S n i),
      prev.eval i e = 0 →
        F.map i (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) = 0) :
    ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0 := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      exact hVzero k e e.property
  | zero =>
      have h0 := F.map_add (i := k)
        (0 : (rawPDLevel p hR hZ (n + 1)).P k) 0
      rw [zero_add] at h0
      have hz : F.map k (0 : (rawPDLevel p hR hZ (n + 1)).P k) = 0 := by
        have hz' := congrArg (fun z => z - F.map k
          (0 : (rawPDLevel p hR hZ (n + 1)).P k)) h0
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz'.symm
      exact hz
  | add x y _ _ hx hy =>
      rw [F.map_add, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [F.map_smul, hx, smul_zero]

theorem StageFrobeniusData.kills_I_of_rawV_zero {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusData p hR hZ n prev)
    (hVzero : ∀ i (e : RawFormExpr p R S n i),
      prev.eval i e = 0 →
        F.map i (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) = 0) :
    StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map := by
  exact StageFrobeniusData.kills_I_of_seeds p hR hZ F
    (StageFrobeniusData.kills_seeds_of_rawV_zero p hR hZ F hVzero)

/-- Descend a previous-level-valued raw Frobenius through `I`. -/
def stageFrobeniusOverline (n j : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw) :
    (stageOverlineLevel p hR hZ n prev).P j → prev.level.P j :=
  Quotient.lift (Fraw j)
    (fun a b (h : (Submodule.quotientRel
        (p := (stageVerschiebungIdeal p hR hZ n prev).carrier j)) a b) => by
      have hab : a - b ∈ (stageVerschiebungIdeal p hR hZ n prev).carrier j :=
        (Submodule.quotientRel_def
          (p := (stageVerschiebungIdeal p hR hZ n prev).carrier j)).mp h
      have hkill : Fraw j (a - b) = 0 := Fraw_kills_I (a - b) hab
      have hsub : Fraw j (a - b) = Fraw j a - Fraw j b := Fraw_sub j a b
      rw [hkill] at hsub
      exact sub_eq_zero.mp hsub.symm)

/- Correct M6 descent for the algebraic Frobenius.  This is intentionally
separate from `stageFrobeniusOverline`, whose legacy output is a chain map. -/
def StageFrobeniusAlgebraData.rawCross {n : ℕ}
    {prev : PreviousLevelData p hR hZ n}
    (F : StageFrobeniusAlgebraData p hR hZ n prev) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (rawPDLevel p hR hZ (n + 1)) prev.level where
  toFun := F.map
  map_add := by intro i x y; exact F.map_add x y
  map_mul := by intro i j x y; exact F.map_mul x y
  map_one := F.map_one
  map_scalar := by
    intro c
    change F.map 0 ((rawPDLevel p hR hZ (n + 1)).scalar c) = _
    have hc : c • (rawPDLevel p hR hZ (n + 1)).one =
        (rawPDLevel p hR hZ (n + 1)).scalar c := by
      rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c
        ((rawPDLevel p hR hZ (n + 1)).one)]
      simpa using (rawPDLevel p hR hZ (n + 1)).mul_one (i := 0) _
    rw [← hc, F.map_smul, F.map_one]
    rw [← prev.level.scalar_mul'
      (TruncatedWittVector.truncFrobenius n c) prev.level.one]
    simpa using prev.level.mul_one (i := 0) _

noncomputable def stageFrobeniusAlgebraOverline {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusAlgebraData p hR hZ n prev)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (stageOverlineLevel p hR hZ n prev) prev.level := by
  let hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (stageVerschiebungIdeal p hR hZ n prev)
      (StageFrobeniusAlgebraData.rawCross p hR hZ F) := by
    unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
    intro i x hx
    exact hI x hx
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross
    (p := p) (S := S) (n := n)
    (stageVerschiebungIdeal p hR hZ n prev)
    (StageFrobeniusAlgebraData.rawCross p hR hZ F) hkill

/- The quotient-level Frobenius--Verschiebung identity for the actual
   degree-one Frobenius construction. -/
theorem stageFrobeniusAlgebraOverline_frobenius_V_ofDegreeOne {n : ℕ}
    (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map) :
    ∀ i (x : D.level.P i),
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ) hI).toFun i
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x) =
      (p : TruncatedWittVector p n S) • x := by
  intro i x
  let e := stageChooseExpr p hR hZ n i D.toPreviousLevelData x
  have he : D.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ n i D.toPreviousLevelData x
  rw [stageVerschiebungMap_eq p hR hZ n i D.toPreviousLevelData e x he]
  unfold stageVgenClass
  change D.factor.toFun i
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))) = _
  rw [PreviousLevelFactorData.frobeniusAlgebra_Vexpr
    (p := p) (hR := hR) (hZ := hZ) D φ i e]
  rw [he]
  rfl

/- Bundle the first quotient descent once the raw Frobenius has been shown to
kill the Verschiebung ideal. -/
noncomputable def stageFrobeniusOverlineCross_ofData {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0) :
    LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level := by
  let hkill : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map :=
    StageFrobeniusData.kills_I_of_seeds p hR hZ F hseeds
  let Fbar : ∀ j, (stageOverlineLevel p hR hZ n prev).P j → prev.level.P j :=
    fun j => stageFrobeniusOverline p hR hZ n j prev F.map
      (fun j a b => StageFrobeniusData.map_sub p hR hZ F a b) hkill
  refine {
    toFun := Fbar
    map_add := ?_
    map_mul := ?_
    map_one := ?_
    map_d := ?_
    map_scalar := ?_ }
  · intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change F.map i (a + b) = F.map i a + F.map i b
    rw [F.map_add]
  · intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change F.map (j + i)
      ((rawPDLevel p hR hZ (n + 1)).mul a b) = _
    exact F.map_mul a b
  · change F.map 0 (rawPDLevel p hR hZ (n + 1)).one = prev.level.one
    exact F.map_one
  · intro i x
    refine Quotient.inductionOn x ?_
    intro a
    change F.map (i + 1)
      ((rawPDLevel p hR hZ (n + 1)).d a) = _
    exact F.map_d a
  · intro c
    change F.map 0 ((rawPDLevel p hR hZ (n + 1)).scalar c) = _
    have hc : c • (rawPDLevel p hR hZ (n + 1)).one =
        (rawPDLevel p hR hZ (n + 1)).scalar c := by
      rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c
        ((rawPDLevel p hR hZ (n + 1)).one)]
      simpa using (rawPDLevel p hR hZ (n + 1)).mul_one (i := 0) _
    rw [← hc, F.map_smul, F.map_one]
    rw [← prev.level.scalar_mul'
      (TruncatedWittVector.truncFrobenius n c) prev.level.one]
    simpa using prev.level.mul_one (i := 0) _

/-
/- Bundled form of the first quotient descent. -/
noncomputable def stageFrobeniusOverlineCross_ofData {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0) :
    LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level := by
  let hkill : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map :=
    StageFrobeniusData.kills_I_of_seeds p hR hZ F hseeds
  let Fbar : ∀ j, (stageOverlineLevel p hR hZ n prev).P j → prev.level.P j :=
    fun j => stageFrobeniusOverline p hR hZ n j prev F.map
      (fun j a b => F.map_sub (p := p) (hR := hR) (hZ := hZ) a b) hkill
  refine {
    toFun := Fbar
    map_add := ?_
    map_mul := ?_
    map_one := ?_
    map_d := ?_
    map_scalar := ?_ }
  · intro i x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    dsimp [Fbar, stageFrobeniusOverline]
    change F.map i (a + b) = F.map i a + F.map i b
    rw [F.map_add]
  · intro i j x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change F.map (j + i)
      ((rawPDLevel p hR hZ (n + 1)).mul a b) = _
    exact F.map_mul a b
  · change F.map 0 (rawPDLevel p hR hZ (n + 1)).one = prev.level.one
    exact F.map_one
  · intro i x
    refine Quotient.inductionOn x ?_
    intro a
    change F.map (i + 1)
      ((rawPDLevel p hR hZ (n + 1)).d a) = _
    exact F.map_d a
  · intro c
    change F.map 0 ((rawPDLevel p hR hZ (n + 1)).scalar c) = _
    have hc : c • (rawPDLevel p hR hZ (n + 1)).one =
        (rawPDLevel p hR hZ (n + 1)).scalar c := by
      rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c
        ((rawPDLevel p hR hZ (n + 1)).one)]
      exact (rawPDLevel p hR hZ (n + 1)).mul_one _
    rw [← hc, F.map_smul, F.map_one]
 -/

/- Bundled form of the complete two-ideal descent, conditional only on the
   two explicit seed-killing obligations.
noncomputable def stageFrobeniusFinalFrobCross_ofData {n : ℕ}
    (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hI : ∀ k (x : (rawPDLevel p hR hZ (n + 1)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ n prev k → F.map k x = 0)
    (hJ : ∀ k (x : (stageOverlineLevel p hR hZ n prev).P k),
      x ∈ projRelSeeds p (stageOverlineLevel p hR hZ n prev) prev.level
        (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev F.map
          (fun a b => F.map_sub (p := p) (hR := hR) (hZ := hZ) a b)
          (StageFrobeniusData.kills_I_of_seeds p hR hZ F hI)) k →
      stageFrobeniusOverline p hR hZ n k prev F.map
        (fun a b => F.map_sub (p := p) (hR := hR) (hZ := hZ) a b)
        (StageFrobeniusData.kills_I_of_seeds p hR hZ F hI) x = 0) :
    LevelDGA.FrobeniusCrossLevelHom
      (stageFinalLevel p hR hZ n prev F.map
        (fun j a b => F.map_sub (p := p) (hR := hR) (hZ := hZ) a b)
        (StageFrobeniusData.kills_I_of_seeds p hR hZ F hI)) prev.level := by
  let hI' := StageFrobeniusData.kills_I_of_seeds p hR hZ F hI
  let Fbar : ∀ j, (stageOverlineLevel p hR hZ n prev).P j → prev.level.P j :=
    fun j => stageFrobeniusOverline p hR hZ n j prev F.map
      (fun a b => F.map_sub (p := p) (hR := hR) (hZ := hZ) a b) hI'
  let hJ' : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev) Fbar := by
    exact FrobeniusKillsProjectionIdeal.ofSeeds p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev) Fbar
      (fun a b => by
        refine Quotient.inductionOn₂ a b ?_
        intro x y
        change F.map _ (x + y) = _
        rw [F.map_add])
      (fun c a => by
        refine Quotient.inductionOn a ?_
        intro x
        change F.map 0 (_ • x) = _
        rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c
          ((rawPDLevel p hR hZ (n + 1)).one), F.map_smul, F.map_one]
        rfl)
      (fun x y => by
        refine Quotient.inductionOn₂ x y ?_
        intro a b
        change F.map (_ + _) ((rawPDLevel p hR hZ (n + 1)).mul a b) = _
        exact F.map_mul a b)
      (fun x => by
        refine Quotient.inductionOn x ?_
        intro a
        change F.map (_ + 1) ((rawPDLevel p hR hZ (n + 1)).d a) = _
        exact F.map_d a)
      hJ
  exact frobeniusFinalFrobCross p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev) Fbar
    (stageFrobeniusOverlineCross_ofData p hR hZ prev F hI)
    hJ'
 -/

theorem stageFrobeniusOverline_comp_mk (n j : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (x : (rawPDLevel p hR hZ (n + 1)).P j) :
    stageFrobeniusOverline p hR hZ n j prev Fraw Fraw_sub Fraw_kills_I
      ((stageOverlineQuotHom p hR hZ n prev).toFun j x) = Fraw j x := rfl

theorem stageFrobeniusOverline_sub (n j : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (a b : (stageOverlineLevel p hR hZ n prev).P j) :
    stageFrobeniusOverline p hR hZ n j prev Fraw Fraw_sub Fraw_kills_I (a - b) =
      stageFrobeniusOverline p hR hZ n j prev Fraw Fraw_sub Fraw_kills_I a -
        stageFrobeniusOverline p hR hZ n j prev Fraw Fraw_sub Fraw_kills_I b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  exact Fraw_sub j x y

/-- The final previous-level-correct quotient. -/
def stageFinalLevel (n : ℕ) (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw) :
    LevelDGA p S (n + 1) :=
  finalLevel p (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)

/-- Final quotient map from the first quotient to the final stage level. -/
def stageFinalQuotHom (n : ℕ) (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw) :
    LevelDGA.Hom (stageOverlineLevel p hR hZ n prev)
      (stageFinalLevel p hR hZ n prev Fraw Fraw_sub Fraw_kills_I) :=
  finalQuotHom p (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)

/-! The bundled form of the second quotient descent.  This is the form needed
by the finite tower assembly: its source is the final level at `n+1`, while
its target is the already constructed previous level at `n`. -/

noncomputable def stageFrobeniusFinalCross (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fcross : LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
      Fcross) :
    LevelDGA.CrossLevelHom
      (stageFinalLevel p hR hZ n prev Fraw Fraw_sub Fraw_kills_I) prev.level :=
  frobeniusFinalCross p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
    Fcross Fcross_kills_J

/- Correctly typed Frobenius version of the second quotient descent. -/
noncomputable def stageFrobeniusFinalFrobCross (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
      Fcross) :
    LevelDGA.FrobeniusCrossLevelHom
      (stageFinalLevel p hR hZ n prev Fraw Fraw_sub Fraw_kills_I) prev.level :=
  frobeniusFinalFrobCross p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
    Fcross Fcross_kills_J

theorem stageFrobeniusFinalCross_comp_mk (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fcross : LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
      Fcross)
    {i : ℕ} (x : (stageOverlineLevel p hR hZ n prev).P i) :
    (stageFrobeniusFinalCross p hR hZ n prev Fraw Fraw_sub Fraw_kills_I
      Fcross Fcross_kills_J).toFun i
      ((stageFinalQuotHom p hR hZ n prev Fraw Fraw_sub Fraw_kills_I).toFun i x) =
      Fcross.toFun i x := by
  exact frobeniusFinalCross_comp_mk p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
    Fcross Fcross_kills_J x

/-- Final descended previous-level-valued Frobenius. -/
def stageFrobeniusDescended (n j : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fbar_kills_J : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)) :
    (stageFinalLevel p hR hZ n prev Fraw Fraw_sub Fraw_kills_I).P j →
      prev.level.P j :=
  frobeniusFinal p j (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
    (fun j a b =>
      stageFrobeniusOverline_sub p hR hZ n j prev Fraw Fraw_sub Fraw_kills_I a b)
    Fbar_kills_J

theorem stageFrobeniusFinalCross_eq_descended (n : ℕ)
    (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fbar_kills_J : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
    (Fcross : LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
      Fcross)
    (hcross : ∀ i (x : (stageOverlineLevel p hR hZ n prev).P i),
      Fcross.toFun i x =
        stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub Fraw_kills_I x) :
    ∀ i (x : (stageFinalLevel p hR hZ n prev Fraw Fraw_sub Fraw_kills_I).P i),
      (stageFrobeniusFinalCross p hR hZ n prev Fraw Fraw_sub Fraw_kills_I
        Fcross Fcross_kills_J).toFun i x =
      stageFrobeniusDescended p hR hZ n i prev Fraw Fraw_sub Fraw_kills_I
        Fbar_kills_J x := by
  intro i x
  have h := frobeniusFinalCross_eq_degreewise p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
    Fcross Fcross_kills_J hcross
    (fun j a b => stageFrobeniusOverline_sub p hR hZ n j prev
      Fraw Fraw_sub Fraw_kills_I a b) i x
  simpa [stageFrobeniusFinalCross, stageFrobeniusDescended] using h

end DRW

end
