import MyProject.dRW_LZ.RecursiveRestrictionSquarePackage

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

set_option maxHeartbeats 1000000 in
noncomputable def recursiveRestrictionStep_succ
    (n : ℕ) (prior : RecursiveRestrictionStep hR hZ n) :
    RecursiveRestrictionStep hR hZ (n + 1) := by
      let sq := recursiveCanonicalRestrictionSquare hR hZ n prior
      let pkg := degreeOneRestrictionSquarePackage hR hZ sq
      exact { map := pkg.map, comp := pkg.comp }

set_option maxHeartbeats 1000000 in
noncomputable def recursiveRestrictionStep : (n : ℕ) →
    RecursiveRestrictionStep hR hZ n
  | 0 => by
      refine { map := baseFinalRestriction hR hZ, comp := ?_ }
      intro i x
      simpa [recursivePreviousFactor, recursivePreviousLevel,
        LevelDGA.Hom.id] using
        (baseFinalRestriction_comp_factor hR hZ (i := i) x)
  | n + 1 => recursiveRestrictionStep_succ hR hZ n
      (recursiveRestrictionStep n)
termination_by n => n
decreasing_by omega


end
end DRW
