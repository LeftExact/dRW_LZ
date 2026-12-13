import MyProject.dRW_LZ.RestrictionCoherence

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem cast_level_eq_of_heq {n i : ℕ}
    {C D : LevelDGA p S n} (h : C = D)
    (x : C.P i) (y : D.P i) (hxy : HEq x y) :
    cast (congrArg (fun q => q.P i) h) x = y := by
  cases h
  exact eq_of_heq hxy

theorem cast_level_symm_of_eq {n i : ℕ}
    {C D : LevelDGA p S n} (h : C = D)
    (x : C.P i) (y : D.P i)
    (hxy : cast (congrArg (fun q => q.P i) h) x = y) :
    cast (congrArg (fun q => q.P i) h.symm) y = x := by
  cases h
  exact hxy.symm

theorem crossLevelHom_cast_comp
    {n : ℕ}
    {X : LevelDGA p S (n + 1)}
    {Y : LevelDGA p S n}
    {C C' : LevelDGA p S (n + 1)}
    {D D' : LevelDGA p S n}
    (hC : C' = C) (hD : D' = D)
    (r : LevelDGA.CrossLevelHom C D)
    (rho : ∀ i, X.P i → Y.P i)
    (f : ∀ i, X.P i → C'.P i)
    (g : ∀ i, Y.P i → D'.P i)
    (a : ∀ i, X.P i → C.P i)
    (b : ∀ i, Y.P i → D.P i)
    (hf : ∀ i x, cast (congrArg (fun q => q.P i) hC) (f i x) = a i x)
    (hg : ∀ i x, cast (congrArg (fun q => q.P i) hD.symm)
      (b i (rho i x)) = g i (rho i x))
    (hcomp : ∀ i x, r.toFun i (a i x) = b i (rho i x)) :
    ∀ i x, (cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
      hC.symm hD.symm) r).toFun i (f i x) = g i (rho i x) := by
  intro i x
  rw [crossLevelHom_cast_toFun hC hD r i (f i x), hf i x]
  have hp := congrArg
    (fun z : D.P i => cast (congrArg (fun q => q.P i) hD.symm) z)
    (hcomp i x)
  rw [hg i x] at hp
  exact hp

theorem degreeOneFinalRestriction_jseed
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hV : ∀ i (x : next.stage.prev.level.P i),
      (stageOverlineRestriction p hR hZ
        next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun i
        (stageVerschiebungMap p hR hZ (n + 1)
          next.stage.prev i x) =
      stageVerschiebungMap p hR hZ n prev.stage.prev i
        (cast (congrArg (fun q => q.P i)
          (prev.stage_prev_level_eq hR hZ).symm)
          (r.toFun i
            (cast (congrArg (fun q => q.P i)
              (next.stage_prev_level_eq hR hZ)) x))))
    (hF : ∀ i (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P i),
      r.toFun i
        (cast (congrArg (fun q => q.P i)
          (next.stage_prev_level_eq hR hZ))
          ((stageFrobeniusAlgebraOverline p hR hZ
            next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x)) =
      cast (congrArg (fun q => q.P i)
        (prev.stage_prev_level_eq hR hZ))
        ((stageFrobeniusAlgebraOverline p hR hZ
          prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun i
          ((stageOverlineRestriction p hR hZ
            next.stage.prev prev.stage.prev
            (by
              simpa [next.stage_prev_eq, prev.stage_prev_eq] using
                rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
                  hR hZ next.prev prev.prev r hfactor)).toFun i x))) :
    ∀ k (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P k),
      x ∈ projRelSeeds p
        (stageOverlineLevel p hR hZ (n + 1) next.stage.prev)
        next.stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
          next.stage.Fraw next.stage.Fraw_kills_I).toFun k →
      (stageOverlineRestriction p hR hZ
        next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun k x ∈
        (projectionFormulaIdeal p
          (stageOverlineLevel p hR hZ n prev.stage.prev)
          prev.stage.prev.level
          (stageVerschiebungMap p hR hZ n prev.stage.prev)
          (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
            prev.stage.Fraw prev.stage.Fraw_kills_I).toFun).carrier k := by
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let rOver := stageOverlineRestriction p hR hZ
    next.stage.prev prev.stage.prev
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hI)
  have hC : next.stage.prev.level = next.prev.level :=
    next.stage_prev_level_eq hR hZ
  have hD : prev.stage.prev.level = prev.prev.level :=
    prev.stage_prev_level_eq hR hZ
  have hCD : LevelDGA.CrossLevelHom next.prev.level prev.prev.level =
      LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D) hC.symm hD.symm
  let rRaw : LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    cast hCD r
  have hrRaw : ∀ i (x : next.stage.prev.level.P i),
      rRaw.toFun i x =
        cast (congrArg (fun q => q.level.P i) prev.stage_prev_eq.symm)
          (r.toFun i
            (cast (congrArg (fun q => q.level.P i) next.stage_prev_eq) x)) := by
    intro i x
    exact crossLevelHom_cast_toFun hC hD r i x
  have hseed := crossLevel_maps_projection_seed_of_intertwining
    (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
      next.stage.Fraw next.stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n prev.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
      prev.stage.Fraw prev.stage.Fraw_kills_I).toFun
    rOver rRaw (by
      intro i x
      rw [hrRaw]
      convert hV i x using 1 <;> rfl)
    (by
      intro i x
      rw [hrRaw]
      have hF' := congrArg
        (fun y : prev.prev.level.P i =>
          cast (congrArg (fun q => q.P i)
            (prev.stage_prev_level_eq hR hZ).symm) y) (hF i x)
      dsimp [rOver]
      convert hF' using 1 <;> try rfl
      rw [cast_cast]
      rfl)
  dsimp [rOver] at hseed
  exact hseed

theorem degreeOne_stageV_expected
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (i : ℕ) (x : next.stage.prev.level.P i) :
    (stageOverlineRestriction p hR hZ
      next.stage.prev prev.stage.prev
      (by
        simpa [next.stage_prev_eq, prev.stage_prev_eq] using
          rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
            hR hZ next.prev prev.prev r hfactor)).toFun i
      (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev i x) =
      stageVerschiebungMap p hR hZ n prev.stage.prev i
        (cast (congrArg (fun q => q.P i)
          (prev.stage_prev_level_eq hR hZ).symm)
          (r.toFun i
            (cast (congrArg (fun q => q.P i)
              (next.stage_prev_level_eq hR hZ)) x))) := by
  let hraw := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let hA : next.prev.toPreviousLevelData = next.stage.prev := by
    simpa [next.stage_prev_eq]
  let hB : prev.prev.toPreviousLevelData = prev.stage.prev := by
    simpa [prev.stage_prev_eq]
  let hseed : ∀ k (y : (rawPDLevel p hR hZ (n + 2)).P k),
      y ∈ stageVerschiebungSeeds p hR hZ (n + 1) next.stage.prev k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k y ∈
          (stageVerschiebungIdeal p hR hZ n prev.stage.prev).carrier k := by
    simpa [hA, hB] using hraw
  have h := stageVerschiebungRestriction_naturality_cast
    hR hZ next.prev prev.prev r hfactor hA hB hseed i
      x
  convert h using 1 <;> rfl

theorem degreeOne_stageF_expected
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hFraw : ∀ j (y : (rawPDLevel p hR hZ (n + 2)).P j),
      (cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
        (next.stage_prev_level_eq hR hZ).symm
        (prev.stage_prev_level_eq hR hZ).symm) r).toFun j
          (next.stage.Fraw.map j y) =
        prev.stage.Fraw.map j
          ((rawRestrictionCross p hR hZ (n + 1)).toFun j y))
    (i : ℕ) (x : (stageOverlineLevel p hR hZ (n + 1)
      next.stage.prev).P i) :
    r.toFun i
      (cast (congrArg (fun q => q.P i)
        (next.stage_prev_level_eq hR hZ))
        ((stageFrobeniusAlgebraOverline p hR hZ
          next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x)) =
      cast (congrArg (fun q => q.P i)
        (prev.stage_prev_level_eq hR hZ))
        ((stageFrobeniusAlgebraOverline p hR hZ
          prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun i
          ((stageOverlineRestriction p hR hZ
            next.stage.prev prev.stage.prev
            (by
              simpa [next.stage_prev_eq, prev.stage_prev_eq] using
                rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
                  hR hZ next.prev prev.prev r hfactor)).toFun i x)) := by
  let hraw := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let hC : next.stage.prev.level = next.prev.level :=
    next.stage_prev_level_eq hR hZ
  let hD : prev.stage.prev.level = prev.prev.level :=
    prev.stage_prev_level_eq hR hZ
  let hCD : LevelDGA.CrossLevelHom next.prev.level prev.prev.level =
      LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D) hC.symm hD.symm
  let rStage : LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    cast hCD r
  have hstage := stageFrobeniusOverlineRestriction_naturality
    hR hZ next.stage.prev prev.stage.prev rStage
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hraw)
    next.stage.Fraw.map prev.stage.Fraw.map
    hFraw next.stage.Fraw_sub prev.stage.Fraw_sub
    next.stage.Fraw_kills_I prev.stage.Fraw_kills_I i x
  have hcast := crossLevelHom_cast_toFun hC hD r i
    ((stageFrobeniusAlgebraOverline p hR hZ
      next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x)
  change rStage.toFun i
      ((stageFrobeniusAlgebraOverline p hR hZ
        next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x) = _ at hstage
  rw [hcast] at hstage
  have hstage' := congrArg
    (fun z : prev.stage.prev.level.P i =>
      cast (congrArg (fun q => q.P i) hD) z) hstage
  have heq (y : (stageOverlineLevel p hR hZ n prev.stage.prev).P i) :
      (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
        prev.stage.Fraw prev.stage.Fraw_kills_I).toFun i y =
        stageFrobeniusOverline p hR hZ n i prev.stage.prev
          prev.stage.Fraw.map prev.stage.Fraw_sub prev.stage.Fraw_kills_I y := by
    rfl
  rw [← heq] at hstage'
  convert hstage' using 1 <;> simp [cast_cast]

/- The recursive successor package carries the canonical truncated
   Frobenius maps.  This wrapper discharges the only extra hypothesis of
   `recursiveRawFrobeniusRestriction_naturality` using the independently
   proved degree-one restriction square.  Keeping the wrapper here makes the
   canonical input explicit without weakening the general one-step theorem. -/
theorem recursiveRawFrobeniusRestriction_naturality_canonical
    {n : ℕ}
    (r : LevelDGA.CrossLevelHom
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level
      (recursiveDegreeOneSuccessorData hR hZ n).prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x) =
        (recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 2)).P i) :
    r.toFun i
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i
          ((rawFrobeniusAlgebraCross p hR hZ (n + 1)
            (recursiveDegreeOneSuccessorData hR hZ (n + 1)).φ).toFun i x)) =
      (recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).φ).toFun i
          ((rawRestrictionCross p hR hZ (n + 1)).toFun i x)) := by
  apply recursiveRawFrobeniusRestriction_naturality hR hZ
    (recursiveDegreeOneSuccessorData hR hZ (n + 1))
    (recursiveDegreeOneSuccessorData hR hZ n) r hfactor
  intro v
  cases n with
  | zero =>
      change restrictionOne p hR hZ 0
          ((frobeniusDegreeOneData' hR hZ 1).map v) =
        (frobeniusDegreeOneData' hR hZ 0).map
          (restrictionOne p hR hZ 1 v)
      exact frobeniusDegreeOneData'_restriction p hR hZ 0 v
  | succ n =>
      change restrictionOne p hR hZ (n + 1)
          ((frobeniusDegreeOneData' hR hZ (n + 2)).map v) =
        (frobeniusDegreeOneData' hR hZ (n + 1)).map
          (restrictionOne p hR hZ (n + 2) v)
      exact frobeniusDegreeOneData'_restriction p hR hZ (n + 1) v

theorem recursive_stageFraw_naturality
    {n : ℕ}
    (r : LevelDGA.CrossLevelHom
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level
      (recursiveDegreeOneSuccessorData hR hZ n).prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x) =
        (recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (j : ℕ) (y : (rawPDLevel p hR hZ (n + 2)).P j) :
      (cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ).symm
        ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ).symm) r).toFun j
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw.map j y) =
        (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw.map j
          ((rawRestrictionCross p hR hZ (n + 1)).toFun j y) := by
  cases n with
  | zero =>
      rw [crossLevelHom_cast_toFun
        ((recursiveDegreeOneSuccessorData hR hZ 1).stage_prev_level_eq hR hZ)
        ((recursiveDegreeOneSuccessorData hR hZ 0).stage_prev_level_eq hR hZ)
        r j]
      have h := recursiveRawFrobeniusRestriction_naturality_canonical
        hR hZ r hfactor j y
      convert h using 1 <;> simp [recursiveDegreeOneSuccessorData,
        DegreeOneSuccessorData.mkAuto,
        degreeOnePreM8StageData,
        PreM8AlgebraStageData.ofDegreeOne,
        PreM8AlgebraStageData.ofDegreeOne_FdV,
        PreM8AlgebraStageData.ofFraw_FdV,
        stageFrobeniusAlgebraDataOfDegreeOne,
        StageFrobeniusAlgebraData.ofRawCross] <;> rfl
  | succ n =>
      rw [crossLevelHom_cast_toFun
        ((recursiveDegreeOneSuccessorData hR hZ (n + 2)).stage_prev_level_eq hR hZ)
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ)
        r j]
      have h := recursiveRawFrobeniusRestriction_naturality_canonical
        hR hZ r hfactor j y
      convert h using 1 <;> simp [recursiveDegreeOneSuccessorData,
        DegreeOneSuccessorData.mkAuto,
        degreeOnePreM8StageData,
        PreM8AlgebraStageData.ofDegreeOne,
        PreM8AlgebraStageData.ofDegreeOne_FdV,
        PreM8AlgebraStageData.ofFraw_FdV,
        stageFrobeniusAlgebraDataOfDegreeOne,
        StageFrobeniusAlgebraData.ofRawCross] <;> rfl

noncomputable def recursivePreviousLevel : (n : ℕ) → LevelDGA p S n
  | 0 => rawPDLevel p hR hZ 0
  | n + 1 => algebraFinalLevelAt hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage

noncomputable def recursivePreviousFactor : (n : ℕ) →
    LevelDGA.Hom (rawPDLevel p hR hZ n) (recursivePreviousLevel hR hZ n)
  | 0 => LevelDGA.Hom.id (rawPDLevel p hR hZ 0)
  | n + 1 => algebraFinalQuotHom hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage

theorem recursiveSuccessor_prev_level
    (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level =
      recursivePreviousLevel hR hZ (n + 1) := by
  cases n <;> simp [recursivePreviousLevelFactorData,
    nextPreviousLevelFactorData_fullyAuto,
    nextPreviousLevelFactorData, degreeOnePreM8StageData_fullyAuto,
    degreeOnePreM8StageData_auto, recursiveDegreeOneSuccessorData,
    recursivePreviousLevel, DegreeOneSuccessorData.mkAuto]

theorem recursiveData_prev_level_zero :
    (recursiveDegreeOneSuccessorData hR hZ 0).prev.level =
      recursivePreviousLevel hR hZ 0 := by
  rfl

theorem recursiveData_prev_factorData (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ n).prev =
      recursivePreviousLevelFactorData hR hZ n := by
  cases n with
  | zero => rfl
  | succ n => exact recursiveDegreeOneSuccessorData_prev hR hZ n

theorem recursiveStage_auto (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ n).stage =
      degreeOnePreM8StageData_fullyAuto hR hZ
        (recursivePreviousLevelFactorData hR hZ n)
        (frobeniusDegreeOneData' hR hZ n) := by
  cases n <;> rfl

theorem recursive_successor_factor_cast
    (n i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    cast (congrArg (fun q => q.P i)
      (recursiveSuccessor_prev_level hR hZ n))
      ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x) =
      (algebraFinalQuotHom hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i x := by
  apply cast_level_eq_of_heq (recursiveSuccessor_prev_level hR hZ n)
  cases n <;> rfl

theorem recursiveData_prev_level (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ n).prev.level =
      recursivePreviousLevel hR hZ n := by
  cases n with
  | zero => rfl
  | succ n => exact recursiveSuccessor_prev_level hR hZ n

theorem recursive_previous_factor_cast
    (n i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    cast (congrArg (fun q => q.P i)
      (recursiveData_prev_level hR hZ n).symm)
      ((recursivePreviousFactor hR hZ n).toFun i x) =
      (recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i x := by
  cases n with
  | zero => rfl
  | succ n =>
      have h := recursive_successor_factor_cast hR hZ n i x
      have hi := cast_level_symm_of_eq
        (recursiveSuccessor_prev_level hR hZ n)
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x)
        ((algebraFinalQuotHom hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i x) h
      change cast (congrArg (fun q => q.P i)
        (recursiveSuccessor_prev_level hR hZ n).symm)
          ((algebraFinalQuotHom hR hZ n
            (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i x) = _
      exact hi

end
end DRW

