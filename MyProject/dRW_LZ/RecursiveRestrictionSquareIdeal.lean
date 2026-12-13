import MyProject.dRW_LZ.RecursiveRestrictionSquare

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/--
Evaluation compatibility for a heterogeneous restriction square.  The
statement is deliberately made after transporting the two evaluations to the
actual endpoints of `sq.map`; it is the form needed by the generator proof for
the first Verschiebung ideal.
-/
theorem heterogeneous_previousLevel_eval_restriction_compat
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D)
    (i : ℕ) (e : RawFormExpr p R S (n + 1) i) :
    sq.map.toFun i
        (cast (congrArg (fun q => q.P i) sq.source_eq)
          (next.prev.toPreviousLevelData.eval i e)) =
      cast (congrArg (fun q => q.P i) sq.target_eq)
        (prev.prev.toPreviousLevelData.eval i
          (restrictRawExpr hR hZ e)) := by
  change sq.map.toFun i
      (cast (congrArg (fun q => q.P i) sq.source_eq)
        (next.prev.factor.toFun i
          (evalRawLevel p hR hZ (n + 1) i e))) =
    cast (congrArg (fun q => q.P i) sq.target_eq)
      (prev.prev.factor.toFun i
        (evalRawLevel p hR hZ n i (restrictRawExpr hR hZ e)))
  rw [← rawRestrictionCross_evalRaw hR hZ e]
  exact sq.comp i (evalRawLevel p hR hZ (n + 1) i e)

/-- The raw restriction sends the genuine first ideal at stage `n+1` into the
first ideal at stage `n`, using only the heterogeneous square compatibility. -/
theorem rawRestriction_maps_stageVerschiebungSeeds_of_heterogeneous_square
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    ∀ (k : ℕ) (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1)
        next.prev.toPreviousLevelData k →
      (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
        (stageVerschiebungIdeal p hR hZ n
          prev.prev.toPreviousLevelData).carrier k := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      have he : prev.prev.toPreviousLevelData.eval k
          (restrictRawExpr hR hZ e.val) = 0 := by
        have he_factor :
            next.prev.factor.toFun k
                (evalRawLevel p hR hZ (n + 1) k e.val) = 0 := by
          have he_prop := e.property
          change next.prev.factor.toFun k
              (evalRawLevel p hR hZ (n + 1) k e.val) = 0 at he_prop
          exact he_prop
        have hcompat := sq.comp k
          (evalRawLevel p hR hZ (n + 1) k e.val)
        rw [he_factor, level_cast_zero sq.source_eq k] at hcompat
        rw [crossLevelHom_map_zero sq.map k] at hcompat
        have hfactor := (level_cast_eq_zero_iff sq.target_eq k _).mp
          hcompat.symm
        rw [rawRestrictionCross_evalRaw hR hZ e.val] at hfactor
        change prev.prev.factor.toFun k
            (evalRawLevel p hR hZ n k (restrictRawExpr hR hZ e.val)) = 0
        exact hfactor
      change (rawRestrictionCross p hR hZ (n + 1)).toFun k
        (evalRawLevel p hR hZ (n + 2) k (Vexpr p k e.val)) ∈
        (stageVerschiebungIdeal p hR hZ n
          prev.prev.toPreviousLevelData).carrier k
      rw [rawRestrictionCross_Vexpr]
      exact stageVerschiebungSeeds_mem p hR hZ n k
        prev.prev.toPreviousLevelData (restrictRawExpr hR hZ e.val) he
  | zero =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_zero]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.prev.toPreviousLevelData).carrier k |>.zero_mem
  | add x y _ _ hx hy =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_add]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.prev.toPreviousLevelData).carrier k |>.add_mem hx hy
  | smul c x _ hx =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_smul]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.prev.toPreviousLevelData).carrier k |>.smul_mem _ hx

/-- The actual first-quotient restriction induced by the heterogeneous square. -/
noncomputable def heterogeneousStageOverlineRestriction
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ (n + 1)
        next.prev.toPreviousLevelData)
      (stageOverlineLevel p hR hZ n
        prev.prev.toPreviousLevelData) :=
  stageOverlineRestriction p hR hZ
    next.prev.toPreviousLevelData prev.prev.toPreviousLevelData
    (rawRestriction_maps_stageVerschiebungSeeds_of_heterogeneous_square
      hR hZ sq)

theorem heterogeneousStageOverlineRestriction_comp_mk
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D)
    {i : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P i) :
    (heterogeneousStageOverlineRestriction hR hZ sq).toFun i
        ((stageOverlineQuotHom p hR hZ (n + 1)
          next.prev.toPreviousLevelData).toFun i x) =
      (stageOverlineQuotHom p hR hZ n
        prev.prev.toPreviousLevelData).toFun i
        ((rawRestrictionCross p hR hZ (n + 1)).toFun i x) := by
  exact stageOverlineRestriction_comp_mk p hR hZ
    next.prev.toPreviousLevelData prev.prev.toPreviousLevelData
    (rawRestriction_maps_stageVerschiebungSeeds_of_heterogeneous_square
      hR hZ sq) x

end
end DRW
