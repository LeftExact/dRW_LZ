import MyProject.dRW_LZ.FiniteFVStage
import MyProject.dRW_LZ.RecursiveRestriction
import MyProject.dRW_LZ.RestrictionFrobenius
import MyProject.dRW_LZ.PDOmegaLevelLift

namespace DRW

noncomputable section

universe v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

noncomputable def transportFrobeniusCross
    {n : ℕ}
    {A C : LevelDGA p S (n + 1)}
    {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (hA : A = C) (hB : B = D) :
    LevelDGA.FrobeniusCrossAlgebraMap A B := by
  refine
    { toFun := fun i x =>
        cast (congrArg (fun q => q.P i) hB.symm)
          (f.toFun i (cast (congrArg (fun q => q.P i) hA) x))
      map_add := ?_
      map_mul := ?_
      map_one := ?_
      map_scalar := ?_ }
  · intro i x y
    cases hA
    cases hB
    exact f.map_add x y
  · intro i j x y
    cases hA
    cases hB
    exact f.map_mul x y
  · cases hA
    cases hB
    exact f.map_one
  · intro x
    cases hA
    cases hB
    exact f.map_scalar x

noncomputable def transportV
    {n : ℕ}
    {A C : LevelDGA p S n}
    {B D : LevelDGA p S (n + 1)}
    (V : ∀ i, C.P i → D.P i)
    (hA : A = C) (hB : B = D) :
    ∀ i, A.P i → B.P i := fun i x =>
      cast (congrArg (fun q => q.P i) hB.symm)
        (V i (cast (congrArg (fun q => q.P i) hA) x))

theorem transportV_add
    {n : ℕ} {A C : LevelDGA p S n} {B D : LevelDGA p S (n + 1)}
    (V : ∀ i, C.P i → D.P i) (hA : A = C) (hB : B = D)
    (hV : ∀ i (x y : C.P i), V i (x + y) = V i x + V i y)
    (i : ℕ) (x y : A.P i) :
    transportV V hA hB i (x + y) =
      transportV V hA hB i x + transportV V hA hB i y := by
  cases hA
  cases hB
  exact hV i x y

theorem transportV_scalar
    {n : ℕ} {A C : LevelDGA p S n} {B D : LevelDGA p S (n + 1)}
    (V : ∀ i, C.P i → D.P i) (hA : A = C) (hB : B = D)
    (hV : ∀ x : TruncatedWittVector p n S,
      V 0 (C.scalar x) = D.scalar (TruncatedWittVector.truncVerschiebung n x))
    (x : TruncatedWittVector p n S) :
    transportV V hA hB 0 (A.scalar x) =
      B.scalar (TruncatedWittVector.truncVerschiebung n x) := by
  cases hA
  cases hB
  exact hV x

theorem transportV_d_one_zero
    {n : ℕ} {A C : LevelDGA p S n} {B D : LevelDGA p S (n + 1)}
    (V : ∀ i, C.P i → D.P i) (hA : A = C) (hB : B = D)
    (hV : D.d (V 0 C.one) = 0) :
    B.d (transportV V hA hB 0 A.one) = 0 := by
  cases hA
  cases hB
  exact hV

theorem transportFrobeniusCross_FV
    {n : ℕ} {A C : LevelDGA p S (n + 1)} {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (V : ∀ i, D.P i → C.P i) (hA : A = C) (hB : B = D)
    (hFV : ∀ i (x : D.P i), f.toFun i (V i x) =
      (p : TruncatedWittVector p n S) • x)
    (i : ℕ) (x : B.P i) :
    (transportFrobeniusCross f hA hB).toFun i
      (transportV V hB hA i x) =
      (p : TruncatedWittVector p n S) • x := by
  cases hA
  cases hB
  exact hFV i x

theorem transportFrobeniusCross_FdV
    {n : ℕ} {A C : LevelDGA p S (n + 1)} {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (V : ∀ i, D.P i → C.P i) (hA : A = C) (hB : B = D)
    (hFdV : ∀ i (x : D.P i), f.toFun (i + 1) (C.d (V i x)) = D.d x)
    (i : ℕ) (x : B.P i) :
    (transportFrobeniusCross f hA hB).toFun (i + 1)
        (A.d (transportV V hB hA i x)) = B.d x := by
  cases hA
  cases hB
  exact hFdV i x

theorem transportFrobeniusCross_scalar
    {n : ℕ} {A C : LevelDGA p S (n + 1)} {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D) (hA : A = C) (hB : B = D)
    (x : TruncatedWittVector p (n + 1) S) :
    (transportFrobeniusCross f hA hB).toFun 0 (A.scalar x) =
      B.scalar (TruncatedWittVector.truncFrobenius n x) := by
  cases hA
  cases hB
  exact f.map_scalar x

theorem transportFrobeniusCross_FdTeich
    {n : ℕ} {A C : LevelDGA p S (n + 1)} {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D) (hA : A = C) (hB : B = D)
    (hteich : ∀ a : S,
      f.toFun 1 (C.d (C.scalar
        (WittVector.truncate (p := p) (n + 1)
          (WittVector.teichmuller p a)))) =
        (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
          D.d (D.scalar
            (WittVector.truncate (p := p) n (WittVector.teichmuller p a))))
    (a : S) :
    (transportFrobeniusCross f hA hB).toFun 1
        (A.d (A.scalar
          (WittVector.truncate (p := p) (n + 1)
            (WittVector.teichmuller p a)))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        B.d (B.scalar
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a))) := by
  cases hA
  cases hB
  exact hteich a

theorem transportV_proj
    {n : ℕ} {A C : LevelDGA p S (n + 1)} {B D : LevelDGA p S n}
    (f : LevelDGA.FrobeniusCrossAlgebraMap C D)
    (V : ∀ i, D.P i → C.P i) (hA : A = C) (hB : B = D)
    (hproj : ∀ {i j} (x : D.P i) (y : C.P j),
      V (j + i) (D.mul x (f.toFun j y)) =
        C.mul (V i x) y)
    {i j : ℕ} (x : B.P i) (y : A.P j) :
    transportV V hB hA (j + i)
        (B.mul x ((transportFrobeniusCross f hA hB).toFun j y)) =
      A.mul (transportV V hB hA i x) y := by
  cases hA
  cases hB
  exact hproj x y

theorem recursivePreviousLevel_succ_eq_stage (n : ℕ) :
    recursivePreviousLevel hR hZ (n + 1) =
      algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage := by
  rfl

theorem recursivePreviousLevel_eq_data_prev (n : ℕ) :
    recursivePreviousLevel hR hZ n =
      (recursiveDegreeOneSuccessorData hR hZ n).prev.level :=
  (recursiveData_prev_level hR hZ n).symm

theorem recursivePreviousLevel_eq_stage_prev (n : ℕ) :
    recursivePreviousLevel hR hZ n =
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev.level := by
  exact (recursiveData_prev_level hR hZ n).symm.trans
    ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ).symm

/- The canonical data at one adjacent index.  This is the bridge between the
   quotient-level recursive construction and the finite-stage record. -/
def recursiveEdgeExtension (n : ℕ) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (recursivePreviousLevel hR hZ (n + 1))
      (recursivePreviousLevel hR hZ n) := by
  exact transportFrobeniusCross
    (recursiveDegreeOneInductiveExtension hR hZ n).F
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursivePreviousLevel_eq_stage_prev hR hZ n)

def recursiveEdgeV (n i : ℕ) :
    (recursivePreviousLevel hR hZ n).P i →
      (recursivePreviousLevel hR hZ (n + 1)).P i := by
  exact transportV
    (recursiveDegreeOneInductiveExtension hR hZ n).V
    (recursivePreviousLevel_eq_stage_prev hR hZ n)
    (recursivePreviousLevel_succ_eq_stage hR hZ n) i

theorem recursiveEdgeV_add (n i : ℕ)
    (x y : (recursivePreviousLevel hR hZ n).P i) :
    recursiveEdgeV hR hZ n i (x + y) =
      recursiveEdgeV hR hZ n i x + recursiveEdgeV hR hZ n i y := by
  simpa [recursiveEdgeV] using transportV_add
    (recursiveDegreeOneInductiveExtension hR hZ n).V
    (recursivePreviousLevel_eq_stage_prev hR hZ n)
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursiveDegreeOneInductiveExtension hR hZ n).V_add i x y

theorem recursiveEdge_FV (n i : ℕ)
    (x : (recursivePreviousLevel hR hZ n).P i) :
    (recursiveEdgeExtension hR hZ n).toFun i
        (recursiveEdgeV hR hZ n i x) =
      (p : TruncatedWittVector p n S) • x := by
  simpa [recursiveEdgeExtension, recursiveEdgeV] using transportFrobeniusCross_FV
    (recursiveDegreeOneInductiveExtension hR hZ n).F
    (recursiveDegreeOneInductiveExtension hR hZ n).V
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursivePreviousLevel_eq_stage_prev hR hZ n)
    (recursiveDegreeOneInductiveExtension hR hZ n).FV i x

theorem recursiveEdge_FdV (n i : ℕ)
    (x : (recursivePreviousLevel hR hZ n).P i) :
    (recursiveEdgeExtension hR hZ n).toFun (i + 1)
        ((recursivePreviousLevel hR hZ (n + 1)).d
          (recursiveEdgeV hR hZ n i x)) =
      (recursivePreviousLevel hR hZ n).d x := by
  simpa [recursiveEdgeExtension, recursiveEdgeV] using transportFrobeniusCross_FdV
    (recursiveDegreeOneInductiveExtension hR hZ n).F
    (recursiveDegreeOneInductiveExtension hR hZ n).V
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursivePreviousLevel_eq_stage_prev hR hZ n)
    (recursiveDegreeOneInductiveExtension hR hZ n).FdV i x

theorem recursiveEdge_F_scalar (n : ℕ)
    (x : TruncatedWittVector p (n + 1) S) :
    (recursiveEdgeExtension hR hZ n).toFun 0
        ((recursivePreviousLevel hR hZ (n + 1)).scalar x) =
      (recursivePreviousLevel hR hZ n).scalar
        (TruncatedWittVector.truncFrobenius n x) := by
  simpa [recursiveEdgeExtension] using transportFrobeniusCross_scalar
    (recursiveDegreeOneInductiveExtension hR hZ n).F
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursivePreviousLevel_eq_stage_prev hR hZ n) x

theorem recursiveEdge_proj (n : ℕ) {i j : ℕ}
    (x : (recursivePreviousLevel hR hZ n).P i)
    (y : (recursivePreviousLevel hR hZ (n + 1)).P j) :
    recursiveEdgeV hR hZ n (j + i)
        ((recursivePreviousLevel hR hZ n).mul x
          ((recursiveEdgeExtension hR hZ n).toFun j y)) =
      (recursivePreviousLevel hR hZ (n + 1)).mul
        (recursiveEdgeV hR hZ n i x) y := by
  simpa [recursiveEdgeExtension, recursiveEdgeV] using transportV_proj
    (recursiveDegreeOneInductiveExtension hR hZ n).F
    (recursiveDegreeOneInductiveExtension hR hZ n).V
    (recursivePreviousLevel_succ_eq_stage hR hZ n)
    (recursivePreviousLevel_eq_stage_prev hR hZ n)
    (recursiveDegreeOneInductiveExtension hR hZ n).proj x y

theorem recursiveRestrictionStep_R_F
    {n i : ℕ}
    (x : (recursivePreviousLevel hR hZ (n + 2)).P i) :
    (recursiveRestrictionStep hR hZ n).map.toFun i
        ((recursiveEdgeExtension hR hZ (n + 1)).toFun i x) =
      (recursiveEdgeExtension hR hZ n).toFun i
        ((recursiveRestrictionStep hR hZ (n + 1)).map.toFun i x) := by
  let nextData := recursiveDegreeOneSuccessorData hR hZ (n + 1)
  let prevData := recursiveDegreeOneSuccessorData hR hZ n
  let sq := recursiveCanonicalRestrictionSquare hR hZ n
    (recursiveRestrictionStep hR hZ n)
  let r := HeterogeneousRestrictionSquare.mapAtPreviousEndpoints hR hZ sq
  let hfactor : ∀ j (y : (rawPDLevel p hR hZ (n + 1)).P j),
      r.toFun j (nextData.prev.factor.toFun j y) =
        prevData.prev.factor.toFun j
          ((rawRestrictionCross p hR hZ n).toFun j y) := by
    exact fun j y =>
      HeterogeneousRestrictionSquare.mapAtPreviousEndpoints_comp_factor
        hR hZ sq j y
  let hV := degreeOne_stageV_expected hR hZ nextData prevData r hfactor
  let hFraw := recursive_stageFraw_naturality hR hZ r hfactor
  let hF := degreeOne_stageF_expected hR hZ nextData prevData
    r hfactor hFraw
  let hJ := degreeOneFinalRestriction_jseed hR hZ nextData prevData
    r hfactor hV hF
  have hmain := degreeOneFinalRestriction_frobenius_naturality
    hR hZ nextData prevData r hfactor hJ hF i
    (cast (congrArg (fun q => q.P i)
      (by rfl : (recursivePreviousLevel hR hZ (n + 2)) =
        algebraFinalLevelAt hR hZ (n + 1) nextData.stage)) x)
  have htransport : ∀ j (z : nextData.prev.level.P j),
      cast (congrArg (fun q => q.P j)
        (recursiveData_prev_level hR hZ n)) (r.toFun j z) =
        (recursiveRestrictionStep hR hZ n).map.toFun j
          (cast (congrArg (fun q => q.P j)
            (recursiveCanonicalRestriction_hC hR hZ n)) z) := by
    intro j z
    have hz := level_cast_roundtrip
      (recursiveData_prev_level hR hZ n) j
      ((recursiveRestrictionStep hR hZ n).map.toFun j
        (cast (congrArg (fun q => q.P j)
          (recursiveCanonicalRestriction_hC hR hZ n)) z))
    rw [← hz]
    congr 1
  have hmain' := congrArg
    (fun z => cast (congrArg (fun q => q.P i)
      (recursiveData_prev_level hR hZ n)) z) hmain
  rw [htransport i
    (cast (congrArg (fun q => q.P i)
      (nextData.stage_prev_level_eq hR hZ))
      ((algebraFrobeniusAt hR hZ (n + 1) nextData.stage).toFun i
        (cast (congrArg (fun q => q.P i)
          (recursivePreviousLevel_succ_eq_stage hR hZ (n + 1)).symm) x)))] at hmain'
  have hmap :
      (recursiveRestrictionStep hR hZ (n + 1)).map =
        degreeOneFinalRestriction hR hZ nextData prevData r hfactor hJ := by
    unfold recursiveRestrictionStep
    dsimp [recursiveRestrictionStep_succ, degreeOneRestrictionSquarePackage]
    congr 1
  rw [← hmap] at hmain'
  simp [recursiveEdgeExtension, transportFrobeniusCross, cast_cast] at hmain'
  change (recursiveRestrictionStep hR hZ n).map.toFun i
      ((recursiveEdgeExtension hR hZ (n + 1)).toFun i x) =
    (recursiveEdgeExtension hR hZ n).toFun i
      ((recursiveRestrictionStep hR hZ (n + 1)).map.toFun i x) at hmain'
  exact hmain'

set_option maxHeartbeats 1000000 in
/-- Restriction commutes with Verschiebung on the recursive tower:
`R (V x) = V (R x)` for `x` at level `n + 1`. -/
theorem recursiveRestrictionStep_R_V
    {n i : ℕ}
    (x : (recursivePreviousLevel hR hZ (n + 1)).P i) :
    (recursiveRestrictionStep hR hZ (n + 1)).map.toFun i
        (recursiveEdgeV hR hZ (n + 1) i x) =
      recursiveEdgeV hR hZ n i
        ((recursiveRestrictionStep hR hZ n).map.toFun i x) := by
  let nextData := recursiveDegreeOneSuccessorData hR hZ (n + 1)
  let prevData := recursiveDegreeOneSuccessorData hR hZ n
  let sq := recursiveCanonicalRestrictionSquare hR hZ n
    (recursiveRestrictionStep hR hZ n)
  let r := HeterogeneousRestrictionSquare.mapAtPreviousEndpoints hR hZ sq
  let hfactor : ∀ j (y : (rawPDLevel p hR hZ (n + 1)).P j),
      r.toFun j (nextData.prev.factor.toFun j y) =
        prevData.prev.factor.toFun j
          ((rawRestrictionCross p hR hZ n).toFun j y) := by
    exact fun j y =>
      HeterogeneousRestrictionSquare.mapAtPreviousEndpoints_comp_factor
        hR hZ sq j y
  let hV := degreeOne_stageV_expected hR hZ nextData prevData r hfactor
  let hFraw := recursive_stageFraw_naturality hR hZ r hfactor
  let hF := degreeOne_stageF_expected hR hZ nextData prevData
    r hfactor hFraw
  let hJ := degreeOneFinalRestriction_jseed hR hZ nextData prevData
    r hfactor hV hF
  have hmain := degreeOneFinalRestriction_verschiebung_naturality
    hR hZ nextData prevData r hfactor hJ i
    (cast (congrArg (fun q => q.P i)
      (recursivePreviousLevel_eq_stage_prev hR hZ (n + 1))) x)
  have htransport : ∀ j (z : nextData.prev.level.P j),
      cast (congrArg (fun q => q.P j)
        (recursiveData_prev_level hR hZ n)) (r.toFun j z) =
        (recursiveRestrictionStep hR hZ n).map.toFun j
          (cast (congrArg (fun q => q.P j)
            (recursiveCanonicalRestriction_hC hR hZ n)) z) := by
    intro j z
    have hz := level_cast_roundtrip
      (recursiveData_prev_level hR hZ n) j
      ((recursiveRestrictionStep hR hZ n).map.toFun j
        (cast (congrArg (fun q => q.P j)
          (recursiveCanonicalRestriction_hC hR hZ n)) z))
    rw [← hz]
    congr 1
  have hmap :
      (recursiveRestrictionStep hR hZ (n + 1)).map =
        degreeOneFinalRestriction hR hZ nextData prevData r hfactor hJ := by
    unfold recursiveRestrictionStep
    dsimp [recursiveRestrictionStep_succ, degreeOneRestrictionSquarePackage]
    congr 1
  have hx : (recursiveRestrictionStep hR hZ n).map.toFun i x =
      cast (congrArg (fun q => q.P i) (recursiveData_prev_level hR hZ n))
        (r.toFun i (cast (congrArg (fun q => q.P i)
          (recursiveCanonicalRestriction_hC hR hZ n).symm) x)) := by
    rw [htransport]
    congr 1
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm
  rw [← hmap] at hmain
  rw [hx]
  have hVn : ∀ (y : nextData.stage.prev.level.P i),
      (recursiveDegreeOneInductiveExtension hR hZ (n + 1)).V i y =
        algebraFinalVAt hR hZ nextData.stage i y := fun _ => rfl
  have hVp : ∀ (y : prevData.stage.prev.level.P i),
      (recursiveDegreeOneInductiveExtension hR hZ n).V i y =
        algebraFinalVAt hR hZ prevData.stage i y := fun _ => rfl
  unfold recursiveEdgeV transportV
  rw [hVn, hVp]
  simp only [cast_cast] at hmain ⊢
  exact hmain

theorem rawFrobeniusAlgebraCross_FdTeich
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n) (a : S) :
    (rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1
        ((rawPDLevel p hR hZ (n + 1)).d
          ((rawPDLevel p hR hZ (n + 1)).scalar
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a)))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        (rawPDLevel p hR hZ n).d
          ((rawPDLevel p hR hZ n).scalar
            (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a))) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hφ := φ.contract.2 a
  have htran : ∀ v : Fin 1 → frobPDiff p hR hZ (n + 1),
      frobeniusTransport p hR hZ n 0 φ.map
          (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) 1 v) =
        exteriorPower.ιMulti (TruncatedWittVector p n S) 1
          (fun i => φ.map (v i)) := fun v =>
    @exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
      (frobPDiff p hR hZ (n + 1)) _ _ 1 (frobModuleInst p hR hZ n)
      (frobTowerInst p hR hZ n) φ.map v
  change frobeniusTransport p hR hZ n 0 φ.map
      (pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S)
        (truncVerschiebungIdealPD (n + 1) hZ) 0
        (WittVector.truncate (p := p) (n := n + 1)
          (WittVector.teichmuller p a))) =
    (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
      pdDeRhamDifferential (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0
        (WittVector.truncate (p := p) n (WittVector.teichmuller p a))
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero, htran,
    ← ιMulti_one_smul]
  exact congrArg (exteriorPower.ιMulti (TruncatedWittVector p n S) 1)
    (funext fun _ => hφ)

theorem rawPDLevel_d_scalar_p (n : ℕ) :
    (rawPDLevel p hR hZ n).d
      ((rawPDLevel p hR hZ n).scalar (p : TruncatedWittVector p n S)) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  show pdDeRhamDifferential (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0
    (p : TruncatedWittVector p n S) = 0
  rw [pdDeRhamDifferential_zero]
  have hp : algebraMap (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) (p : TruncatedWittVector p n R) =
      (p : TruncatedWittVector p n S) :=
    map_natCast (algebraMap (TruncatedWittVector p n R)
      (TruncatedWittVector p n S)) p
  rw [← hp, universalPDDerivation_algebraMap]
  exact @ιMulti_one_zero (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ)

theorem rawPDLevel_d_truncV_one (n : ℕ) :
    (rawPDLevel p hR hZ (n + 1)).d
      ((rawPDLevel p hR hZ (n + 1)).scalar
        (TruncatedWittVector.truncVerschiebung n
          (1 : TruncatedWittVector p n S))) = 0 := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  have hCross : ∀ a : WittVector p R,
      truncatedAlgMapCross p hR hZ (n + 1)
        (WittVector.truncate (p := p) (n := n + 1) a) =
      WittVector.truncate (p := p) (n + 1)
        (WittVector.map (algebraMap R S : R →+* S) a) := fun a =>
    RingHom.liftOfRightInverse_comp_apply
      (WittVector.truncate (p := p) (n := n + 1))
      TruncatedWittVector.out TruncatedWittVector.truncateFun_out
      ⟨(WittVector.truncate (p := p) (n := n + 1)).comp
          (WittVector.map (algebraMap R S : R →+* S)), by
        intro z hz
        rw [WittVector.mem_ker_truncate] at hz
        rw [RingHom.mem_ker, RingHom.comp_apply]
        show WittVector.truncateFun (n + 1)
            (WittVector.map (algebraMap R S : R →+* S) z) = 0
        apply TruncatedWittVector.ext
        intro i
        simp only [WittVector.coeff_truncateFun, WittVector.map_coeff,
          TruncatedWittVector.coeff_zero]
        rw [hz i i.isLt, map_zero]⟩ a
  have h_eq : TruncatedWittVector.truncVerschiebung n
      (1 : TruncatedWittVector p n S) =
      truncatedAlgMapCross p hR hZ (n + 1)
        (TruncatedWittVector.truncVerschiebung n
          (1 : TruncatedWittVector p n R)) := by
    unfold TruncatedWittVector.truncVerschiebung
    rw [hCross]
    congr 1
    rw [WittVector.map_verschiebung]
    apply congrArg
    apply WittVector.ext
    intro i
    rw [WittVector.map_coeff]
    by_cases h : i < n
    · rw [TruncatedWittVector.coeff_out (x := (1 : TruncatedWittVector p n S)) ⟨i, h⟩]
      rw [TruncatedWittVector.coeff_out (x := (1 : TruncatedWittVector p n R)) ⟨i, h⟩]
      change (WittVector.truncateFun n (1 : WittVector p S)).coeff ⟨i, h⟩ =
        (algebraMap R S) ((WittVector.truncateFun n (1 : WittVector p R)).coeff ⟨i, h⟩)
      rw [WittVector.coeff_truncateFun, WittVector.coeff_truncateFun]
      by_cases h0 : i = 0
      · subst i
        simp [WittVector.one_coeff_zero]
      · have hi : 0 < i := Nat.pos_of_ne_zero h0
        rw [WittVector.one_coeff_eq_of_pos p S i hi,
          WittVector.one_coeff_eq_of_pos p R i hi]
        simp
    · simp only [TruncatedWittVector.out]
      simp [h]
  show pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
    (TruncatedWittVector p (n + 1) S) (truncVerschiebungIdealPD (n + 1) hZ) 0
    (TruncatedWittVector.truncVerschiebung n
      (1 : TruncatedWittVector p n S)) = 0
  rw [pdDeRhamDifferential_zero, h_eq]
  change exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) 1
    (fun _ => universalPDDerivation (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (n + 1) hZ)
      (algebraMap (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector.truncVerschiebung n
          (1 : TruncatedWittVector p n R)))) = 0
  rw [universalPDDerivation_algebraMap]
  exact @ιMulti_one_zero (TruncatedWittVector p (n + 1) R)
    (TruncatedWittVector p (n + 1) S) _ _ _ _
    (truncVerschiebungIdealPD (n + 1) hZ)

theorem recursiveLevel_d_scalar_p (n : ℕ) :
    (recursivePreviousLevel hR hZ n).d
      ((recursivePreviousLevel hR hZ n).scalar (p : TruncatedWittVector p n S)) = 0 := by
  have h := congrArg ((recursivePreviousFactor hR hZ n).toFun 1)
    (rawPDLevel_d_scalar_p hR hZ n)
  rw [(recursivePreviousFactor hR hZ n).map_d,
    (recursivePreviousFactor hR hZ n).map_scalar] at h
  rw [LevelDGA.Hom.map_zero] at h
  exact h

/-- The recursive finite quotient remains relative over the base Witt
algebra. This transports the raw universal-differential vanishing through
the actual raw-to-final I/J factor. -/
theorem recursiveLevel_relative (n : ℕ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    ∀ r : TruncatedWittVector p n R,
      (recursivePreviousLevel hR hZ n).d
        ((recursivePreviousLevel hR hZ n).scalar
          (algebraMap (TruncatedWittVector p n R)
            (TruncatedWittVector p n S) r)) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  intro r
  let f := recursivePreviousFactor hR hZ n
  have hraw : (rawPDLevel p hR hZ n).d
      ((rawPDLevel p hR hZ n).scalar
        (algebraMap (TruncatedWittVector p n R)
          (TruncatedWittVector p n S) r)) = 0 := by
    change pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0 _ = 0
    exact rawPDLevel_relative (p := p) (R := R) (S := S)
      (hZ := hZ) (n := n) r
  have h := congrArg (f.toFun 1) hraw
  rw [f.map_d, f.map_scalar, f.map_zero] at h
  exact h

/-- The recursive finite quotient carries the canonical PD-derivation law:
it is inherited from the raw PD de Rham stage through the actual quotient
factor, rather than installed as an assumption. -/
theorem recursiveLevel_pd (n : ℕ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    ∀ (b : truncVerschiebungIdeal n hZ) (k : ℕ),
      (recursivePreviousLevel hR hZ n).d
          ((recursivePreviousLevel hR hZ n).scalar
            ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b)) =
        ((truncVerschiebungIdealPD n hZ).gamma k b :
          TruncatedWittVector p n S) •
          (recursivePreviousLevel hR hZ n).d
            ((recursivePreviousLevel hR hZ n).scalar
              (b : TruncatedWittVector p n S)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  intro b k
  let f := recursivePreviousFactor hR hZ n
  have hraw : (rawPDLevel p hR hZ n).d
      ((rawPDLevel p hR hZ n).scalar
        ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b)) =
      ((truncVerschiebungIdealPD n hZ).gamma k b :
        TruncatedWittVector p n S) •
        (rawPDLevel p hR hZ n).d
          ((rawPDLevel p hR hZ n).scalar (b : TruncatedWittVector p n S)) := by
    change pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0 _ = _
    exact rawPDLevel_pd (p := p) (R := R) (S := S)
      (hZ := hZ) (n := n) b k
  have h := congrArg (f.toFun 1) hraw
  rw [f.map_d, f.map_scalar, f.map_smul, f.map_d, f.map_scalar] at h
  exact h

theorem degreeOneMkAuto_final_V_scalar
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : TruncatedWittVector p n S) :
    let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
    (algebraFinalVAt hR hZ data.stage 0) (D.level.scalar x) =
      (algebraFinalLevelAt hR hZ n data.stage).scalar
        (TruncatedWittVector.truncVerschiebung n x) := by
  dsimp only
  let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
  let qI := stageOverlineQuotHom p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let qJ := finalQuotHom p
    (stageOverlineLevel p hR hZ n data.stage.prev) data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  have hx : data.stage.prev.eval 0 (.coeff x) = D.level.scalar x := by
    change D.factor.toFun 0
      ((rawPDLevel p hR hZ n).scalar x) = D.level.scalar x
    rw [D.factor.map_scalar]
  rw [show algebraFinalVAt hR hZ data.stage 0 (D.level.scalar x) =
      qJ.toFun 0 (stageVerschiebungMap p hR hZ n data.stage.prev 0
        (D.level.scalar x)) by rfl]
  rw [stageVerschiebungMap_eq p hR hZ n 0 data.stage.prev (.coeff x)
    (D.level.scalar x) hx]
  unfold stageVgenClass
  change qJ.toFun 0 (qI.toFun 0
      (evalRaw p hR hZ (n + 1) 0 (Vexpr p 0 (.coeff x)))) =
    qJ.toFun 0 (qI.toFun 0
      ((rawPDLevel p hR hZ (n + 1)).scalar
        (TruncatedWittVector.truncVerschiebung n x)))
  congr 2
  simp [Vexpr, VexprAcc, evalRaw, evalRawLevel, rawPDLevel]

theorem degreeOneMkAuto_final_dV_one_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
    (algebraFinalLevelAt hR hZ n data.stage).d
      (algebraFinalVAt hR hZ data.stage 0 D.level.one) = 0 := by
  dsimp only
  let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
  let qI := stageOverlineQuotHom p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let qJ := finalQuotHom p
    (stageOverlineLevel p hR hZ n data.stage.prev) data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  have hone : data.stage.prev.eval 0 (.coeff 1) = D.level.one := by
    change D.factor.toFun 0 ((rawPDLevel p hR hZ n).one) = D.level.one
    rw [D.factor.map_one]
  rw [show algebraFinalVAt hR hZ data.stage 0 D.level.one =
      qJ.toFun 0 (stageVerschiebungMap p hR hZ n data.stage.prev 0 D.level.one) by rfl]
  rw [stageVerschiebungMap_eq p hR hZ n 0 data.stage.prev (.coeff 1)
    D.level.one hone]
  unfold stageVgenClass
  change qJ.toFun 1
    ((stageOverlineLevel p hR hZ n data.stage.prev).d
      (qI.toFun 0 (evalRaw p hR hZ (n + 1) 0
        (Vexpr p 0 (.coeff (1 : TruncatedWittVector p n S)))))) = 0
  rw [qJ.map_d]
  change qJ.toFun 1 (qI.toFun 1
    ((rawPDLevel p hR hZ (n + 1)).d
      (evalRawLevel p hR hZ (n + 1) 0
        (Vexpr p 0 (.coeff (1 : TruncatedWittVector p n S)))))) = 0
  have hraw : (rawPDLevel p hR hZ (n + 1)).d
      (evalRawLevel p hR hZ (n + 1) 0
        (Vexpr p 0 (.coeff (1 : TruncatedWittVector p n S)))) = 0 := by
    simpa [Vexpr, VexprAcc, evalRaw, evalRawLevel, rawPDLevel] using
      (rawPDLevel_d_truncV_one hR hZ n)
  rw [hraw, qI.map_zero, qJ.map_zero]

set_option maxHeartbeats 2000000 in
theorem degreeOneMkAuto_frobenius_final_FdTeich
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) (a : S) :
    let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
    (algebraFrobeniusAt hR hZ n data.stage).toFun 1
        ((algebraFinalLevelAt hR hZ n data.stage).d
          ((algebraFinalLevelAt hR hZ n data.stage).scalar
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a)))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        data.stage.prev.level.d (data.stage.prev.level.scalar
          (WittVector.truncate (p := p) n (WittVector.teichmuller p a))) := by
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
  let stage := degreeOnePreM8StageData hR hZ D φ hI
    (previousLevelFactorData_scalarCentral hR hZ D)
  let qI := stageOverlineQuotHom p hR hZ n stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ stage.prev
    stage.Fraw stage.Fraw_kills_I
  let qJ := finalQuotHom p
    (stageOverlineLevel p hR hZ n stage.prev) stage.prev.level
    (stageVerschiebungMap p hR hZ n stage.prev) Fbar.toFun
  have hfinal := frobeniusFinalAlgebraCross_comp_mk
    (p := p) (S := S) (stageOverlineLevel p hR hZ n stage.prev)
    stage.prev.level (stageVerschiebungMap p hR hZ n stage.prev) Fbar.toFun
    Fbar stage.Fbar_kills_J
    (qI.toFun 1
      ((rawPDLevel p hR hZ (n + 1)).d
        ((rawPDLevel p hR hZ (n + 1)).scalar
          (WittVector.truncate (p := p) (n + 1)
            (WittVector.teichmuller p a)))))
  have hraw := rawFrobeniusAlgebraCross_FdTeich hR hZ n φ a
  change (frobeniusFinalAlgebraCross (p := p)
      (stageOverlineLevel p hR hZ n stage.prev) stage.prev.level
      (stageVerschiebungMap p hR hZ n stage.prev) Fbar.toFun Fbar
      stage.Fbar_kills_J).toFun 1
      (qJ.toFun 1 (qI.toFun 1
        ((rawPDLevel p hR hZ (n + 1)).d
          ((rawPDLevel p hR hZ (n + 1)).scalar
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a)))))) = _
  rw [hfinal]
  change stage.Fraw.map 1
      ((rawPDLevel p hR hZ (n + 1)).d
        ((rawPDLevel p hR hZ (n + 1)).scalar
          (WittVector.truncate (p := p) (n + 1)
            (WittVector.teichmuller p a)))) = _
  change D.factor.toFun 1
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1
        ((rawPDLevel p hR hZ (n + 1)).d
          ((rawPDLevel p hR hZ (n + 1)).scalar
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a))))) = _
  rw [hraw, D.factor.map_smul, D.factor.map_d, D.factor.map_scalar]
  cases (DegreeOneSuccessorData.mkAuto hR hZ D φ).stage_prev_level_eq hR hZ
  rfl

theorem recursiveEdge_FdTeich (n : ℕ) (a : S) :
    (recursiveEdgeExtension hR hZ n).toFun 1
        ((recursivePreviousLevel hR hZ (n + 1)).d
          ((recursivePreviousLevel hR hZ (n + 1)).scalar
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a)))) =
      (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
        (recursivePreviousLevel hR hZ n).d
          ((recursivePreviousLevel hR hZ n).scalar
            (WittVector.truncate (p := p) n
              (WittVector.teichmuller p a))) := by
  cases n with
  | zero =>
      let data := recursiveDegreeOneSuccessorData hR hZ 0
      have hteich : ∀ a : S,
          (algebraFrobeniusAt hR hZ 0 data.stage).toFun 1
              ((algebraFinalLevelAt hR hZ 0 data.stage).d
                ((algebraFinalLevelAt hR hZ 0 data.stage).scalar
                  (WittVector.truncate (p := p) (0 + 1)
                    (WittVector.teichmuller p a)))) =
            (WittVector.truncate (p := p) 0 (WittVector.teichmuller p a)) ^ (p - 1) •
              data.stage.prev.level.d (data.stage.prev.level.scalar
                (WittVector.truncate (p := p) 0 (WittVector.teichmuller p a))) := by
        intro b
        exact degreeOneMkAuto_frobenius_final_FdTeich hR hZ
          (basePreviousLevelFactorData hR hZ)
          (frobeniusDegreeOneData' hR hZ 0) b
      simpa [recursiveEdgeExtension, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportFrobeniusCross_FdTeich
        (algebraFrobeniusAt hR hZ 0 data.stage)
        (recursivePreviousLevel_succ_eq_stage hR hZ 0)
        (recursivePreviousLevel_eq_stage_prev hR hZ 0) hteich a
  | succ n =>
      let data := recursiveDegreeOneSuccessorData hR hZ (n + 1)
      have hteich : ∀ a : S,
          (algebraFrobeniusAt hR hZ (n + 1) data.stage).toFun 1
              ((algebraFinalLevelAt hR hZ (n + 1) data.stage).d
                ((algebraFinalLevelAt hR hZ (n + 1) data.stage).scalar
                  (WittVector.truncate (p := p) (n + 1 + 1)
                    (WittVector.teichmuller p a)))) =
            (WittVector.truncate (p := p) (n + 1)
              (WittVector.teichmuller p a)) ^ (p - 1) •
              data.stage.prev.level.d (data.stage.prev.level.scalar
                (WittVector.truncate (p := p) (n + 1)
                  (WittVector.teichmuller p a))) := by
        intro b
        exact degreeOneMkAuto_frobenius_final_FdTeich hR hZ
          (nextPreviousLevelFactorData_fullyAuto hR hZ
            (recursivePreviousLevelFactorData hR hZ n)
            (frobeniusDegreeOneData' hR hZ n))
          (frobeniusDegreeOneData' hR hZ (n + 1)) b
      simpa [recursiveEdgeExtension, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportFrobeniusCross_FdTeich
        (algebraFrobeniusAt hR hZ (n + 1) data.stage)
        (recursivePreviousLevel_succ_eq_stage hR hZ (n + 1))
        (recursivePreviousLevel_eq_stage_prev hR hZ (n + 1)) hteich a

theorem recursiveEdge_V_scalar (n : ℕ) (x : TruncatedWittVector p n S) :
    recursiveEdgeV hR hZ n 0
        ((recursivePreviousLevel hR hZ n).scalar x) =
      (recursivePreviousLevel hR hZ (n + 1)).scalar
        (TruncatedWittVector.truncVerschiebung n x) := by
  cases n with
  | zero =>
      let data := recursiveDegreeOneSuccessorData hR hZ 0
      have hV : ∀ x : TruncatedWittVector p 0 S,
          (algebraFinalVAt hR hZ data.stage 0)
              (data.stage.prev.level.scalar x) =
            (algebraFinalLevelAt hR hZ 0 data.stage).scalar
              (TruncatedWittVector.truncVerschiebung 0 x) := by
        intro y
        exact degreeOneMkAuto_final_V_scalar hR hZ
          (basePreviousLevelFactorData hR hZ)
          (frobeniusDegreeOneData' hR hZ 0) y
      simpa [recursiveEdgeV, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportV_scalar
          (algebraFinalVAt hR hZ data.stage)
          (recursivePreviousLevel_eq_stage_prev hR hZ 0)
          (recursivePreviousLevel_succ_eq_stage hR hZ 0) hV x
  | succ n =>
      let data := recursiveDegreeOneSuccessorData hR hZ (n + 1)
      have hV : ∀ x : TruncatedWittVector p (n + 1) S,
          (algebraFinalVAt hR hZ data.stage 0)
              (data.stage.prev.level.scalar x) =
            (algebraFinalLevelAt hR hZ (n + 1) data.stage).scalar
              (TruncatedWittVector.truncVerschiebung (n + 1) x) := by
        intro y
        exact degreeOneMkAuto_final_V_scalar hR hZ
          (nextPreviousLevelFactorData_fullyAuto hR hZ
            (recursivePreviousLevelFactorData hR hZ n)
            (frobeniusDegreeOneData' hR hZ n))
          (frobeniusDegreeOneData' hR hZ (n + 1)) y
      simpa [recursiveEdgeV, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportV_scalar
          (algebraFinalVAt hR hZ data.stage)
          (recursivePreviousLevel_eq_stage_prev hR hZ (n + 1))
          (recursivePreviousLevel_succ_eq_stage hR hZ (n + 1)) hV x

theorem recursiveEdge_dV_one_zero (n : ℕ) :
    (recursivePreviousLevel hR hZ (n + 1)).d
      (recursiveEdgeV hR hZ n 0 (recursivePreviousLevel hR hZ n).one) = 0 := by
  cases n with
  | zero =>
      let data := recursiveDegreeOneSuccessorData hR hZ 0
      have hd' := degreeOneMkAuto_final_dV_one_zero hR hZ
          (basePreviousLevelFactorData hR hZ)
          (frobeniusDegreeOneData' hR hZ 0)
      have hd : (algebraFinalLevelAt hR hZ 0 data.stage).d
          (algebraFinalVAt hR hZ data.stage 0 data.stage.prev.level.one) = 0 := by
        cases data.stage_prev_level_eq hR hZ
        exact hd'
      simpa [recursiveEdgeV, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportV_d_one_zero
          (algebraFinalVAt hR hZ data.stage)
          (recursivePreviousLevel_eq_stage_prev hR hZ 0)
          (recursivePreviousLevel_succ_eq_stage hR hZ 0) hd
  | succ n =>
      let data := recursiveDegreeOneSuccessorData hR hZ (n + 1)
      have hd' := degreeOneMkAuto_final_dV_one_zero hR hZ
          (nextPreviousLevelFactorData_fullyAuto hR hZ
            (recursivePreviousLevelFactorData hR hZ n)
            (frobeniusDegreeOneData' hR hZ n))
          (frobeniusDegreeOneData' hR hZ (n + 1))
      have hd : (algebraFinalLevelAt hR hZ (n + 1) data.stage).d
          (algebraFinalVAt hR hZ data.stage 0 data.stage.prev.level.one) = 0 := by
        cases data.stage_prev_level_eq hR hZ
        exact hd'
      simpa [recursiveEdgeV, recursiveDegreeOneInductiveExtension,
        DegreeOneInductiveExtension.ofSuccessor, data] using transportV_d_one_zero
          (algebraFinalVAt hR hZ data.stage)
          (recursivePreviousLevel_eq_stage_prev hR hZ (n + 1))
          (recursivePreviousLevel_succ_eq_stage hR hZ (n + 1)) hd

noncomputable def recursiveFiniteStage (N : ℕ) :
    FiniteFVStage (p := p) (S := S) N where
  level := fun k => recursivePreviousLevel hR hZ k.1
  raw := fun k => rawPDLevel p hR hZ k.1
  factor := fun k => recursivePreviousFactor hR hZ k.1
  factor_surjective := fun k i => by
    cases k with
    | mk k hk =>
        cases k with
        | zero =>
            intro y
            exact ⟨y, rfl⟩
        | succ k =>
            simpa [recursivePreviousLevel, recursivePreviousFactor] using
              (algebraFinalQuotHom_surjective hR hZ k i
                (recursiveDegreeOneSuccessorData hR hZ k).stage)
  restriction := fun k => by
    simpa [recursivePreviousLevel] using
      (recursiveRestrictionStep hR hZ k.1).map
  frobenius := fun k => by
    simpa [recursivePreviousLevel] using
      recursiveEdgeExtension hR hZ k.1
  verschiebung := fun k i => recursiveEdgeV hR hZ k.1 i
  V_add := fun k i x y => recursiveEdgeV_add hR hZ k.1 i x y
  FV := fun k i x => recursiveEdge_FV hR hZ k.1 i x
  FdV := fun k i x => recursiveEdge_FdV hR hZ k.1 i x
  proj := fun k i j x y => by
    cases k with
    | mk k hk =>
        simpa [Fin.castSucc, Fin.castAdd, Fin.succ] using
          (recursiveEdge_proj hR hZ k x y)

/-- The final recursive quotient level inherits degree-one skew-symmetry and
the independent square-zero relation from the raw exterior algebra. -/
theorem recursiveLevel_alternating (n : ℕ) :
    HasAlternatingMulDegreeOne (recursivePreviousLevel hR hZ n) where
  mul_swap := by
    intro x y
    let F := recursiveFiniteStage hR hZ n
    let k : Fin (n + 1) := ⟨n, by omega⟩
    let f := F.factor k
    obtain ⟨x₀, hx⟩ := F.factor_surjective k 1 x
    obtain ⟨y₀, hy⟩ := F.factor_surjective k 1 y
    have hrawClass := rawPDLevel_alternating p hR hZ n
    have hraw := hrawClass.mul_swap x₀ y₀
    change (F.raw k).mul x₀ y₀ = -(F.raw k).mul y₀ x₀ at hraw
    have h := congrArg (f.toFun 2) hraw
    have hmxy : f.toFun 2 ((F.raw k).mul x₀ y₀) =
        (F.level k).mul (f.toFun 1 x₀) (f.toFun 1 y₀) := by
      simpa using f.map_mul x₀ y₀
    have hmyx : f.toFun 2 ((F.raw k).mul y₀ x₀) =
        (F.level k).mul (f.toFun 1 y₀) (f.toFun 1 x₀) := by
      simpa using f.map_mul y₀ x₀
    rw [hmxy, f.map_neg, hmyx] at h
    rw [hx, hy] at h
    exact h
  mul_sq := by
    intro x
    let F := recursiveFiniteStage hR hZ n
    let k : Fin (n + 1) := ⟨n, by omega⟩
    let f := F.factor k
    obtain ⟨x₀, hx⟩ := F.factor_surjective k 1 x
    have hrawClass := rawPDLevel_alternating p hR hZ n
    have hraw := hrawClass.mul_sq x₀
    change (F.raw k).mul x₀ x₀ = 0 at hraw
    have h := congrArg (f.toFun 2) hraw
    have hmxx : f.toFun 2 ((F.raw k).mul x₀ x₀) =
        (F.level k).mul (f.toFun 1 x₀) (f.toFun 1 x₀) := by
      simpa using f.map_mul x₀ x₀
    rw [hmxx, f.map_zero] at h
    rw [hx] at h
    exact h

/-- Centrality of degree-zero Witt scalars descends from the raw PD de Rham
level through the actual surjective I/J quotient factor at every finite
level. -/
theorem recursiveLevel_central (n : ℕ) :
    (recursivePreviousLevel hR hZ n).HasCentralScalars := by
  intro i ω a
  let F := recursiveFiniteStage hR hZ n
  let k : Fin (n + 1) := ⟨n, by omega⟩
  let f := F.factor k
  have hsurj := F.factor_surjective k i
  obtain ⟨x, hx⟩ := hsurj ω
  have hraw := rawPDLevel_central p hR hZ n x a
  have h := congrArg (f.toFun i) hraw
  change f.toFun i (Eq.mp (congrArg (F.raw k).P
      (by omega : 0 + i = i))
    ((F.raw k).mul x ((F.raw k).scalar a))) = f.toFun i (a • x) at h
  have hcast {a b : ℕ} (e : a = b) (z : (F.raw k).P a) :
      f.toFun b (Eq.mp (congrArg (F.raw k).P e) z) =
        Eq.mp (congrArg (F.level k).P e) (f.toFun a z) := by
    cases e
    rfl
  rw [hcast (by omega) ((F.raw k).mul x ((F.raw k).scalar a))] at h
  have hmul := f.map_mul x ((F.raw k).scalar a)
  rw [f.map_scalar] at hmul
  rw [hmul, f.map_smul] at h
  rw [← hx]
  change Eq.mp (congrArg (recursivePreviousLevel hR hZ n).P
      (by omega : 0 + i = i))
    ((recursivePreviousLevel hR hZ n).mul
      ((recursivePreviousFactor hR hZ n).toFun i x)
      ((recursivePreviousLevel hR hZ n).scalar a)) =
    a • (recursivePreviousFactor hR hZ n).toFun i x
  exact h

end
end DRW
