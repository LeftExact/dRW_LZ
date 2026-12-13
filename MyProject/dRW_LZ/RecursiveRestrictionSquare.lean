import MyProject.dRW_LZ.RecursiveRestrictionSuccessorFactor

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem level_cast_roundtrip
    {n : ℕ} {C D : LevelDGA p S n} (h : C = D) (i : ℕ)
    (x : D.P i) :
    cast (congrArg (fun q => q.P i) h)
      (cast (congrArg (fun q => q.P i) h.symm) x) = x := by
  cases h
  rfl

theorem level_cast_zero
    {n : ℕ} {C D : LevelDGA p S n} (h : C = D) (i : ℕ) :
    cast (congrArg (fun q => q.P i) h) (0 : C.P i) = (0 : D.P i) := by
  cases h
  rfl

theorem level_cast_eq_zero_iff
    {n : ℕ} {C D : LevelDGA p S n} (h : C = D) (i : ℕ)
    (x : C.P i) :
    cast (congrArg (fun q => q.P i) h) x = (0 : D.P i) ↔ x = 0 := by
  cases h
  rfl

theorem crossLevelHom_map_zero
    {n : ℕ} {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : LevelDGA.CrossLevelHom C D) (i : ℕ) :
    f.toFun i (0 : C.P i) = 0 := by
  have h1 : f.toFun i (0 : C.P i) + f.toFun i (0 : C.P i) =
      f.toFun i (0 : C.P i) := by
    simpa using (f.map_add (i := i) (0 : C.P i) 0).symm
  have h2 : f.toFun i (0 : C.P i) + f.toFun i (0 : C.P i) -
      f.toFun i (0 : C.P i) =
      f.toFun i (0 : C.P i) - f.toFun i (0 : C.P i) := by
    rw [h1]
  simpa using h2

/--
An induction square whose horizontal map is kept at its original endpoints.

The endpoint equalities are deliberately fields of the square rather than being
used to cast the whole `CrossLevelHom`.  This is the interface needed by the
two quotient descent steps: all transports happen on individual homogeneous
elements, while `map` retains the structure and algebra laws it was built with.
-/
structure HeterogeneousRestrictionSquare
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (C : LevelDGA p S (n + 1))
    (D : LevelDGA p S n) where
  map : LevelDGA.CrossLevelHom C D
  source_eq : next.prev.level = C
  target_eq : prev.prev.level = D
  comp : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
    map.toFun i
        (cast (congrArg (fun q => q.P i) source_eq)
          (next.prev.factor.toFun i x)) =
      cast (congrArg (fun q => q.P i) target_eq)
        (prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))

namespace HeterogeneousRestrictionSquare

theorem source_eq_toPreviousLevel
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    next.prev.toPreviousLevelData.level = C := by
  change next.prev.level = C
  exact sq.source_eq

theorem target_eq_toPreviousLevel
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    prev.prev.toPreviousLevelData.level = D := by
  change prev.prev.level = D
  exact sq.target_eq

theorem comp_map_factor
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    sq.map.toFun i
        (cast (congrArg (fun q => q.P i) sq.source_eq)
          (next.prev.factor.toFun i x)) =
      cast (congrArg (fun q => q.P i) sq.target_eq)
        (prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x)) :=
  sq.comp i x

noncomputable def mapAtPreviousEndpoints
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    LevelDGA.CrossLevelHom next.prev.level prev.prev.level := by
  refine
    { toFun := fun i x =>
        cast (congrArg (fun q => q.P i) sq.target_eq.symm)
          (sq.map.toFun i
            (cast (congrArg (fun q => q.P i) sq.source_eq) x))
      map_add := ?_
      map_mul := ?_
      map_one := ?_
      map_d := ?_
      map_scalar := ?_ }
  · intro i x y
    cases sq.source_eq
    cases sq.target_eq
    exact sq.map.map_add x y
  · intro i j x y
    cases sq.source_eq
    cases sq.target_eq
    exact sq.map.map_mul x y
  · cases sq.source_eq
    cases sq.target_eq
    exact sq.map.map_one
  · intro i x
    cases sq.source_eq
    cases sq.target_eq
    exact sq.map.map_d x
  · intro x
    cases sq.source_eq
    cases sq.target_eq
    exact sq.map.map_scalar x

theorem mapAtPreviousEndpoints_comp_factor
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (mapAtPreviousEndpoints hR hZ sq).toFun i
        (next.prev.factor.toFun i x) =
      prev.prev.factor.toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) := by
  dsimp [mapAtPreviousEndpoints]
  rw [sq.comp i x]
  rw [level_cast_roundtrip sq.target_eq.symm i
    (prev.prev.factor.toFun i
      ((rawRestrictionCross p hR hZ n).toFun i x))]

noncomputable def transportCrossLevelHom
    {n : ℕ}
    {A C : LevelDGA p S (n + 1)}
    {B D : LevelDGA p S n}
    (f : LevelDGA.CrossLevelHom C D)
    (hA : A = C) (hB : B = D) :
    LevelDGA.CrossLevelHom A B := by
  refine
    { toFun := fun i x =>
        cast (congrArg (fun q => q.P i) hB.symm)
          (f.toFun i (cast (congrArg (fun q => q.P i) hA) x))
      map_add := ?_
      map_mul := ?_
      map_one := ?_
      map_d := ?_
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
  · intro i x
    cases hA
    cases hB
    exact f.map_d x
  · intro x
    cases hA
    cases hB
    exact f.map_scalar x

noncomputable def mapAtStageEndpoints
    {n : ℕ}
    {next : DegreeOneSuccessorData hR hZ (n + 1)}
    {prev : DegreeOneSuccessorData hR hZ n}
    {C : LevelDGA p S (n + 1)}
    {D : LevelDGA p S n}
    (sq : HeterogeneousRestrictionSquare hR hZ next prev C D) :
    LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
  transportCrossLevelHom sq.map
    ((next.stage_prev_level_eq hR hZ).trans sq.source_eq)
    ((prev.stage_prev_level_eq hR hZ).trans sq.target_eq)

end HeterogeneousRestrictionSquare

/--
The canonical square associated to an already constructed recursive
restriction step.  Notice that `prior.map` is used directly; no equality of
`CrossLevelHom` types is formed here.
-/
noncomputable def recursiveCanonicalRestrictionSquare
    (n : ℕ) (prior : RecursiveRestrictionStep hR hZ n) :
    HeterogeneousRestrictionSquare hR hZ
      (recursiveDegreeOneSuccessorData hR hZ (n + 1))
      (recursiveDegreeOneSuccessorData hR hZ n)
      (algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage)
      (recursivePreviousLevel hR hZ n) where
  map := prior.map
  source_eq := recursiveCanonicalRestriction_hC hR hZ n
  target_eq := recursiveData_prev_level hR hZ n
  comp := by
    intro i x
    rw [recursiveRestrictionStep_successor_factor_left hR hZ n i x]
    rw [prior.comp i x]
    have hright := recursiveRestrictionStep_successor_factor_right
      (p := p) hR hZ n i x
    have htarget :
        cast (congrArg (fun q => q.P i)
          (recursiveData_prev_level hR hZ n))
          ((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
            ((rawRestrictionCross p hR hZ n).toFun i x)) =
          (recursivePreviousFactor hR hZ n).toFun i
            ((rawRestrictionCross p hR hZ n).toFun i x) := by
      have hright' := congrArg
        (fun z : (recursiveDegreeOneSuccessorData hR hZ n).prev.level.P i =>
          cast (congrArg (fun q => q.P i)
            (recursiveData_prev_level hR hZ n)) z) hright
      rw [level_cast_roundtrip (recursiveData_prev_level hR hZ n) i
        ((recursivePreviousFactor hR hZ n).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))] at hright'
      exact hright'.symm
    exact htarget.symm

theorem recursiveCanonicalRestrictionSquare_comp
    (n : ℕ) (prior : RecursiveRestrictionStep hR hZ n)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (recursiveCanonicalRestrictionSquare hR hZ n prior).map.toFun i
        (cast (congrArg (fun q => q.P i)
          (recursiveCanonicalRestrictionSquare hR hZ n prior).source_eq)
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x)) =
      cast (congrArg (fun q => q.P i)
        (recursiveCanonicalRestrictionSquare hR hZ n prior).target_eq)
        ((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x)) :=
  (recursiveCanonicalRestrictionSquare hR hZ n prior).comp i x

end
end DRW
