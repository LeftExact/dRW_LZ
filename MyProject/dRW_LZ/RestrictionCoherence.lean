import MyProject.dRW_LZ.BaseRestriction

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

theorem stageVerschiebungMap_cast
    {n : ℕ} {A A' : PreviousLevelData p hR hZ n}
    (hA : A = A') (i : ℕ) (x : A.level.P i) :
    stageVerschiebungMap p hR hZ n A' i
        (cast (congrArg (fun q => q.level.P i) hA) x) =
      cast (congrArg (fun q =>
        (stageOverlineLevel p hR hZ n q).P i) hA)
        (stageVerschiebungMap p hR hZ n A i x) := by
  cases hA
  rfl

theorem stageOverlineRestriction_cast
    {n : ℕ}
    {A A' : PreviousLevelData p hR hZ (n + 1)}
    {B B' : PreviousLevelData p hR hZ n}
    (hA : A = A') (hB : B = B')
    (hseed : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) A k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n B).carrier k)
    (hseed' : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) A' k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n B').carrier k)
    (i : ℕ) (x : (stageOverlineLevel p hR hZ (n + 1) A).P i) :
    (stageOverlineRestriction p hR hZ A' B' hseed').toFun i
        (cast (congrArg (fun q => (stageOverlineLevel p hR hZ (n + 1) q).P i) hA) x) =
      cast (congrArg (fun q => (stageOverlineLevel p hR hZ n q).P i) hB)
        ((stageOverlineRestriction p hR hZ A B hseed).toFun i x) := by
  cases hA
  cases hB
  rfl

theorem stageVerschiebungRestriction_naturality_cast
    {n : ℕ}
    (next : PreviousLevelFactorData p hR hZ (n + 1))
    (prev : PreviousLevelFactorData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.factor.toFun i x) =
        prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    {A : PreviousLevelData p hR hZ (n + 1)}
    {B : PreviousLevelData p hR hZ n}
    (hA : next.toPreviousLevelData = A)
    (hB : prev.toPreviousLevelData = B)
    (hseed : ∀ k (y : (rawPDLevel p hR hZ (n + 2)).P k),
      y ∈ stageVerschiebungSeeds p hR hZ (n + 1) A k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k y ∈
          (stageVerschiebungIdeal p hR hZ n B).carrier k)
    (i : ℕ) (x : A.level.P i) :
    (stageOverlineRestriction p hR hZ
      A B hseed).toFun i
      (stageVerschiebungMap p hR hZ (n + 1) A i x) =
      stageVerschiebungMap p hR hZ n B i
        (cast (congrArg (fun q => q.level.P i) hB)
          (r.toFun i
            (cast (congrArg (fun q => q.level.P i) hA.symm)
              x))) := by
  cases hA
  cases hB
  convert stageVerschiebungRestriction_naturality
    hR hZ next prev r hfactor i x using 1 <;> rfl

end
end DRW
