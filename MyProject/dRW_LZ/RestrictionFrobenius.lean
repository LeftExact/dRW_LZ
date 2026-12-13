import MyProject.dRW_LZ.RecursiveRestriction

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem degreeOneFinalRestriction_frobenius_naturality
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hJseed : ∀ k (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P k),
      x ∈ projRelSeeds p
        (stageOverlineLevel p hR hZ (n + 1) next.stage.prev)
        next.stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
          next.stage.Fraw next.stage.Fraw_kills_I).toFun k →
      (stageOverlineRestriction p hR hZ next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun k x ∈
        (projectionFormulaIdeal p
          (stageOverlineLevel p hR hZ n prev.stage.prev)
          prev.stage.prev.level
          (stageVerschiebungMap p hR hZ n prev.stage.prev)
          (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
            prev.stage.Fraw prev.stage.Fraw_kills_I).toFun).carrier k)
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
          ((stageOverlineRestriction p hR hZ next.stage.prev prev.stage.prev
            (by
              simpa [next.stage_prev_eq, prev.stage_prev_eq] using
                rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
                  hR hZ next.prev prev.prev r hfactor)).toFun i x)))
    (i : ℕ) (x : (algebraFinalLevelAt hR hZ (n + 1) next.stage).P i) :
    r.toFun i
        (cast (congrArg (fun q => q.P i)
          (next.stage_prev_level_eq hR hZ))
          ((algebraFrobeniusAt hR hZ (n + 1) next.stage).toFun i x)) =
      cast (congrArg (fun q => q.P i)
        (prev.stage_prev_level_eq hR hZ))
        ((algebraFrobeniusAt hR hZ n prev.stage).toFun i
          ((degreeOneFinalRestriction hR hZ next prev r hfactor hJseed).toFun i x)) := by
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let rOver := stageOverlineRestriction p hR hZ
    next.stage.prev prev.stage.prev
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hI)
  let overNext := stageOverlineLevel p hR hZ (n + 1) next.stage.prev
  let overPrev := stageOverlineLevel p hR hZ n prev.stage.prev
  let FbarNext := stageFrobeniusAlgebraOverline p hR hZ
    next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I
  let FbarPrev := stageFrobeniusAlgebraOverline p hR hZ
    prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I
  let qNext := finalQuotHom p overNext next.stage.prev.level
    (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev) FbarNext.toFun
  let qPrev := finalQuotHom p overPrev prev.stage.prev.level
    (stageVerschiebungMap p hR hZ n prev.stage.prev) FbarPrev.toFun
  refine Quotient.inductionOn x ?_
  intro a
  change r.toFun i
      (cast (congrArg (fun q => q.P i)
        (next.stage_prev_level_eq hR hZ))
        ((algebraFrobeniusAt hR hZ (n + 1) next.stage).toFun i
          (qNext.toFun i a))) = _
  dsimp [qNext, algebraFrobeniusAt]
  rw [frobeniusFinalAlgebraCross_comp_mk]
  change r.toFun i (cast (congrArg (fun q => q.P i)
      (next.stage_prev_level_eq hR hZ)) (FbarNext.toFun i a)) = _
  have hfinal := finalRestriction_comp_mk (p := p)
    (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
    FbarNext.toFun
    (stageVerschiebungMap p hR hZ n prev.stage.prev)
    FbarPrev.toFun rOver hJseed
    a
  change r.toFun i
      (cast (congrArg (fun q => q.P i)
        (next.stage_prev_level_eq hR hZ)) (FbarNext.toFun i a)) =
    cast (congrArg (fun q => q.P i)
      (prev.stage_prev_level_eq hR hZ))
      ((frobeniusFinalAlgebraCross p overPrev prev.stage.prev.level
        (stageVerschiebungMap p hR hZ n prev.stage.prev)
        FbarPrev.toFun FbarPrev
        (by
          exact prev.stage.Fbar_kills_J)).toFun i
        ((finalRestriction p
          (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
          FbarNext.toFun
          (stageVerschiebungMap p hR hZ n prev.stage.prev)
          FbarPrev.toFun rOver hJseed).toFun i
          (qNext.toFun i a)))
  rw [hfinal]
  rw [frobeniusFinalAlgebraCross_comp_mk]
  exact hF i a

/-- Restriction commutes with Verschiebung on the final quotient level:
`R (V x) = V (R x)`.  Both sides are computed on the representative
`V x` in the overline level, where the identity is
`degreeOne_stageV_expected`. -/
theorem degreeOneFinalRestriction_verschiebung_naturality
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hJseed : ∀ k (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P k),
      x ∈ projRelSeeds p
        (stageOverlineLevel p hR hZ (n + 1) next.stage.prev)
        next.stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
          next.stage.Fraw next.stage.Fraw_kills_I).toFun k →
      (stageOverlineRestriction p hR hZ next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun k x ∈
        (projectionFormulaIdeal p
          (stageOverlineLevel p hR hZ n prev.stage.prev)
          prev.stage.prev.level
          (stageVerschiebungMap p hR hZ n prev.stage.prev)
          (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
            prev.stage.Fraw prev.stage.Fraw_kills_I).toFun).carrier k)
    (i : ℕ) (x : next.stage.prev.level.P i) :
    (degreeOneFinalRestriction hR hZ next prev r hfactor hJseed).toFun i
        (algebraFinalVAt hR hZ next.stage i x) =
      algebraFinalVAt hR hZ prev.stage i
        (cast (congrArg (fun q => q.P i)
          (prev.stage_prev_level_eq hR hZ).symm)
          (r.toFun i
            (cast (congrArg (fun q => q.P i)
              (next.stage_prev_level_eq hR hZ)) x))) := by
  have hV := degreeOne_stageV_expected hR hZ next prev r hfactor i x
  unfold algebraFinalVAt verschiebungFinal degreeOneFinalRestriction
  dsimp only
  rw [finalRestriction_comp_mk, hV]

end
end DRW
