import MyProject.dRW_LZ.RecursiveRestrictionBase

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

structure RecursiveRestrictionStep (n : ℕ) where
  map : LevelDGA.CrossLevelHom
    (algebraFinalLevelAt hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage)
    (recursivePreviousLevel hR hZ n)
  comp : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
    map.toFun i
        ((algebraFinalQuotHom hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i x) =
      (recursivePreviousFactor hR hZ n).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x)

noncomputable def recursiveRestrictionStep_castMap
    (n : ℕ) (prior : RecursiveRestrictionStep hR hZ n)
    (hC : (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level =
      algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage)
    (hD : (recursiveDegreeOneSuccessorData hR hZ n).prev.level =
      recursivePreviousLevel hR hZ n) :
    LevelDGA.CrossLevelHom
      (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.level
      (recursiveDegreeOneSuccessorData hR hZ n).prev.level := by
  exact cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
    hC.symm hD.symm) prior.map

end
end DRW
