import MyProject.dRW_LZ.RecursiveRestrictionCore

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem recursiveCanonicalRestriction_hC (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level =
      algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage := by
  simpa [recursivePreviousLevel] using
    (recursiveSuccessor_prev_level hR hZ n)

noncomputable def recursiveCanonicalRestrictionMap
    (n : ℕ) (prior : RecursiveRestrictionStep hR hZ n) :
    LevelDGA.CrossLevelHom
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level
      (recursiveDegreeOneSuccessorData hR hZ n).prev.level :=
  cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
    (recursiveCanonicalRestriction_hC hR hZ n).symm
    (recursiveData_prev_level hR hZ n).symm) prior.map

theorem recursiveRestrictionStep_successor_factor_left
    (n : ℕ) (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    cast (congrArg (fun q => q.P i)
      (recursiveCanonicalRestriction_hC hR hZ n))
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x) =
      (algebraFinalQuotHom hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i x := by
  let nextData := recursiveDegreeOneSuccessorData hR hZ (n + 1)
  let prevData := recursiveDegreeOneSuccessorData hR hZ n
  have hS : recursivePreviousLevel hR hZ (n + 1) =
      algebraFinalLevelAt hR hZ n prevData.stage := by
    rfl
  have hC' : recursiveCanonicalRestriction_hC hR hZ n =
      (recursiveSuccessor_prev_level hR hZ n).trans hS := by
    apply Subsingleton.elim
  have hfac := recursive_successor_factor_cast hR hZ n i x
  rw [hC']
  exact hfac

theorem recursiveRestrictionStep_successor_factor_right
    (n : ℕ) (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    cast (congrArg (fun q => q.P i)
      (recursiveData_prev_level hR hZ n).symm)
        ((recursivePreviousFactor hR hZ n).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x)) =
      (recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) := by
  let prevData := recursiveDegreeOneSuccessorData hR hZ n
  exact recursive_previous_factor_cast hR hZ n i
    ((rawRestrictionCross p hR hZ n).toFun i x)

end
end DRW
