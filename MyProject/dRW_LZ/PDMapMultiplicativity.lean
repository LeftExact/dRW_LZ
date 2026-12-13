import MyProject.dRW_LZ.PDMapDegreeCast

noncomputable section

namespace DRW

universe u

theorem pdOmegaMap_mul_pos_pos_cast
    {A B B' : Type u}
    [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B']
    {I : Ideal B} {I' : Ideal B'}
    {γ : PDStructure I} {γ' : PDStructure I'}
    (f : PDMap A B B' γ γ')
    {i j : ℕ} (x : PDOmega A B γ (i + 1))
    (y : PDOmega A B γ (j + 1)) :
    let h : (j + 1) + (i + 1) = (j + 1 + i) + 1 := by omega
    pdOmegaMap f ((j + 1 + i) + 1)
        (pdOmegaCast A B γ h (pdOmegaMul A B γ x y)) =
      pdOmegaCast A B' γ' h
        (pdOmegaMul A B' γ'
          (pdOmegaMap f (i + 1) x) (pdOmegaMap f (j + 1) y)) := by
  dsimp
  apply Subtype.ext
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f (j + 1 + i)]
  rw [pdOmegaCast_coe_succ, pdOmegaCast_coe_succ]
  rw [pdOmegaMul_coe]
  rw [pdOmegaMul_coe]
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f i x]
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f j y]
  rw [pdOmegaMapExt_map_mul]

end DRW
