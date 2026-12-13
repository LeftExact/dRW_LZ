import MyProject.dRW_LZ.RestrictionLevelZero

noncomputable section

namespace DRW

universe u

theorem restrictionTransport_pdOmegaCast
    {p : ℕ} [Fact p.Prime]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : A))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : B))
    (n : ℕ) {i j : ℕ} (h : i + 1 = j + 1)
    (x : @PDOmega (TruncatedWittVector p (n + 1) A)
      (TruncatedWittVector p (n + 1) B) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (i + 1)) :
    restrictionTransport p hR hZ n j
      (@pdOmegaCast (TruncatedWittVector p (n + 1) A)
        (TruncatedWittVector p (n + 1) B) _ _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) (i + 1) (j + 1) h x) =
      @pdOmegaCast (TruncatedWittVector p n A)
        (TruncatedWittVector p n B) _ _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) (i + 1) (j + 1) h
        (restrictionTransport p hR hZ n i x) := by
  cases h
  rfl

end DRW
