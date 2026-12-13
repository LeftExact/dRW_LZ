import MyProject.dRW_LZ.PDFunct

noncomputable section

namespace DRW

universe u

/-- The graded PD map commutes with the explicit degree casts used by the
cast-carrying multiplication law. -/
theorem pdOmegaMap_pdOmegaCast
    {A B B' : Type u}
    [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B']
    {I : Ideal B} {I' : Ideal B'}
    {γ : PDStructure I} {γ' : PDStructure I'}
    (f : PDMap A B B' γ γ')
    {i j : ℕ} (h : i = j) (x : PDOmega A B γ i) :
    pdOmegaMap f j (pdOmegaCast A B γ h x) =
      pdOmegaCast A B' γ' h (pdOmegaMap f i x) := by
  cases h
  rfl

end DRW
