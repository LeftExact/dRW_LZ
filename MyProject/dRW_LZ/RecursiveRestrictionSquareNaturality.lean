import MyProject.dRW_LZ.RecursiveRestrictionSquareIdeal

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem heterogeneous_stageV_naturality
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D)
    (i : ℕ)
    (x : (next.prev.toPreviousLevelData.level).P i) :
    (heterogeneousStageOverlineRestriction hR hZ sq).toFun i
        (stageVerschiebungMap p hR hZ (n + 1)
          next.prev.toPreviousLevelData i x) =
      stageVerschiebungMap p hR hZ n
        prev.prev.toPreviousLevelData i
        (cast (congrArg (fun q => q.P i)
          (HeterogeneousRestrictionSquare.target_eq_toPreviousLevel hR hZ sq).symm)
          (sq.map.toFun i
            (cast (congrArg (fun q => q.P i)
              (HeterogeneousRestrictionSquare.source_eq_toPreviousLevel hR hZ sq)) x))) := by
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_heterogeneous_square
    hR hZ sq
  let rOver := heterogeneousStageOverlineRestriction hR hZ sq
  let e := stageChooseExpr p hR hZ (n + 1) i
    next.prev.toPreviousLevelData x
  have he : next.prev.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ (n + 1) i
      next.prev.toPreviousLevelData x
  have hres : prev.prev.toPreviousLevelData.eval i
      (restrictRawExpr hR hZ e) =
      cast (congrArg (fun q => q.P i)
        (HeterogeneousRestrictionSquare.target_eq_toPreviousLevel hR hZ sq).symm)
        (sq.map.toFun i
          (cast (congrArg (fun q => q.P i)
            (HeterogeneousRestrictionSquare.source_eq_toPreviousLevel hR hZ sq)) x)) := by
    have hcompat := heterogeneous_previousLevel_eval_restriction_compat
      hR hZ sq i e
    rw [he] at hcompat
    have hcompat' := congrArg
      (fun z : D.P i =>
        cast (congrArg (fun q => q.P i) sq.target_eq.symm) z)
      hcompat.symm
    rw [level_cast_roundtrip sq.target_eq.symm i
      (prev.prev.toPreviousLevelData.eval i
        (restrictRawExpr hR hZ e))] at hcompat'
    exact hcompat'
  rw [stageVerschiebungMap_eq p hR hZ (n + 1) i
    next.prev.toPreviousLevelData e x he]
  unfold stageVgenClass
  change (stageOverlineQuotHom p hR hZ n
      prev.prev.toPreviousLevelData).toFun i
    ((rawRestrictionCross p hR hZ (n + 1)).toFun i
      (evalRawLevel p hR hZ (n + 2) i (Vexpr p i e))) = _
  rw [rawRestrictionCross_Vexpr]
  rw [stageVerschiebungMap_eq p hR hZ n i
    prev.prev.toPreviousLevelData (restrictRawExpr hR hZ e)
      (cast (congrArg (fun q => q.P i)
        (HeterogeneousRestrictionSquare.target_eq_toPreviousLevel hR hZ sq).symm)
        (sq.map.toFun i
          (cast (congrArg (fun q => q.P i)
            (HeterogeneousRestrictionSquare.source_eq_toPreviousLevel hR hZ sq)) x))) hres]
  rfl

theorem recursive_stageFraw_naturality_of_square
    {n : ℕ}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1))
      (recursiveDegreeOneSuccessorData hR hZ n) C D)
    (j : ℕ) (y : (rawPDLevel p hR hZ (n + 2)).P j) :
    sq.map.toFun j
        (cast (congrArg (fun q => q.P j)
          (((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ).trans
            sq.source_eq))
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw.map j y)) =
      cast (congrArg (fun q => q.P j)
        (((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ).trans
          sq.target_eq))
        ((recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw.map j
          ((rawRestrictionCross p hR hZ (n + 1)).toFun j y)) := by
  rcases sq with ⟨map, source_eq, target_eq, comp⟩
  cases source_eq
  cases target_eq
  have hFraw := recursive_stageFraw_naturality hR hZ
    (r := map)
    (hfactor := fun i x => comp i x) j y
  have hcast := crossLevelHom_cast_toFun
    ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ)
    ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ)
    map j
    ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw.map j y)
  have hh := hcast.symm.trans hFraw
  have hh' := congrArg
    (fun z => cast (congrArg (fun q => q.P j)
      ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ)) z) hh
  rw [level_cast_roundtrip
    ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ) j
    (map.toFun j
      (cast (congrArg (fun q => q.P j)
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage_prev_level_eq hR hZ))
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).stage.Fraw.map j y)))] at hh'
  exact hh'

end
end DRW
