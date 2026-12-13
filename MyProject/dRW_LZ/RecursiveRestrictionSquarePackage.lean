import MyProject.dRW_LZ.RecursiveRestrictionSquareNaturality

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

structure DegreeOneRestrictionSquarePackage
    {n : ℕ}
    (sq : HeterogeneousRestrictionSquare hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1))
      (recursiveDegreeOneSuccessorData hR hZ n)
      (algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage)
      (recursivePreviousLevel hR hZ n)) where
  map : LevelDGA.CrossLevelHom
    (algebraFinalLevelAt hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage)
    (algebraFinalLevelAt hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage)
  comp : ∀ i (x : (rawPDLevel p hR hZ (n + 2)).P i),
    map.toFun i
      ((algebraFinalQuotHom hR hZ (n + 1)
        (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage).toFun i x) =
    (algebraFinalQuotHom hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i
      ((rawRestrictionCross p hR hZ (n + 1)).toFun i x)

noncomputable def degreeOneRestrictionSquarePackage
    {n : ℕ}
    (sq : HeterogeneousRestrictionSquare hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1))
      (recursiveDegreeOneSuccessorData hR hZ n)
      (algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage)
      (recursivePreviousLevel hR hZ n)) :
    DegreeOneRestrictionSquarePackage hR hZ sq := by
  let rPrev := HeterogeneousRestrictionSquare.mapAtPreviousEndpoints hR hZ sq
  let hfactor := fun i x =>
    HeterogeneousRestrictionSquare.mapAtPreviousEndpoints_comp_factor hR hZ sq i x
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev
    (recursiveDegreeOneSuccessorData hR hZ n).prev rPrev hfactor
  let hIStage : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1)
        (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev k →
      (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
        (stageVerschiebungIdeal p hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage.prev).carrier k := by
    simpa [DegreeOneSuccessorData.stage_prev_eq,
      PreviousLevelFactorData.toPreviousLevelData, previousLevelDataOfFactor] using hI
  let rOver := stageOverlineRestriction p hR hZ
    (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
    (by
      exact hIStage)
  let rStage := HeterogeneousRestrictionSquare.mapAtStageEndpoints hR hZ sq
  have hV : ∀ i (x : (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev.level.P i),
      rOver.toFun i
          (stageVerschiebungMap p hR hZ (n + 1)
            (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev i x) =
        stageVerschiebungMap p hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage.prev i
          (rStage.toFun i x) := by
    intro i x
    have hv0 := degreeOne_stageV_expected hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1))
      (recursiveDegreeOneSuccessorData hR hZ n) rPrev hfactor i x
    simpa [rOver, rPrev, HeterogeneousRestrictionSquare.mapAtPreviousEndpoints,
      rStage, HeterogeneousRestrictionSquare.mapAtStageEndpoints,
      HeterogeneousRestrictionSquare.transportCrossLevelHom] using hv0
  have hFraw := recursive_stageFraw_naturality hR hZ
    (r := rPrev) (hfactor := hfactor)
  have hF : ∀ i (x : (stageOverlineLevel p hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev).P i),
      rStage.toFun i
        ((stageFrobeniusAlgebraOverline p hR hZ
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I).toFun i x) =
      (stageFrobeniusAlgebraOverline p hR hZ
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
        (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
        (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun i
        (rOver.toFun i x) := by
    intro i x
    exact stageFrobeniusOverlineRestriction_naturality
      hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev rStage
      hIStage
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw.map
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw.map
      (by
        intro i y
        have hFraw' := hFraw i y
        rw [crossLevelHom_cast_toFun
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ)
          ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ)
          rPrev i] at hFraw'
        simpa [rPrev, HeterogeneousRestrictionSquare.mapAtPreviousEndpoints,
          rStage, HeterogeneousRestrictionSquare.mapAtStageEndpoints,
          HeterogeneousRestrictionSquare.transportCrossLevelHom] using hFraw')
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_sub
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_sub
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I
      i x
  let hJseed := crossLevel_maps_projection_seed_of_intertwining
    (stageVerschiebungMap p hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun
    rOver rStage hV hF
  let finalMap := finalRestriction p
    (stageVerschiebungMap p hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun
    rOver hJseed
  refine { map := finalMap, comp := ?_ }
  intro i x
  have h1 := finalRestriction_comp_mk (p := p)
    (stageVerschiebungMap p hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun
    rOver hJseed
    ((stageOverlineQuotHom p hR hZ (n + 1)
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev).toFun i x)
  have h2 := stageOverlineRestriction_comp_mk
    (p := p) (hR := hR) (hZ := hZ)
    (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev hIStage x
  change finalMap.toFun i
      ((algebraFinalQuotHom hR hZ (n + 1)
        (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage).toFun i x) = _
  change finalMap.toFun i
      ((finalQuotHom p
        (stageOverlineLevel p hR hZ (n + 1)
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev)
        (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1)
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw
          (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw_kills_I).toFun).toFun i
      ((stageOverlineQuotHom p hR hZ (n + 1)
        (recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.prev).toFun i x)) = _
  rw [h1, h2]
  rfl

end
end DRW
