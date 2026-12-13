import MyProject.dRW_LZ.RelativeDRWInitialConstruction

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
variable (i : ℕ)

instance truncZeroSubsingleton : Subsingleton (TruncatedWittVector p 0 S) := by
  constructor
  intro x y
  apply TruncatedWittVector.ext
  intro i
  exact Fin.elim0 i

theorem raw_zero_subsingleton : Subsingleton ((rawPDLevel p hR hZ 0).P i) := by
  let B := TruncatedWittVector p 0 S
  let A := TruncatedWittVector p 0 R
  letI : Algebra A B := truncatedWittAlg p hR hZ 0
  have hB : Subsingleton B := inferInstance
  have hM : Subsingleton (PDDifferential A
      (truncVerschiebungIdealPD 0 hZ)) := by
    constructor
    intro x y
    have hone : (1 : B) = 0 := Subsingleton.elim _ _
    calc
      x = (1 : B) • x := (one_smul B x).symm
      _ = (0 : B) • x := by rw [hone]
      _ = 0 := zero_smul B x
      _ = (0 : B) • y := (zero_smul B y).symm
      _ = (1 : B) • y := by rw [hone]
      _ = y := one_smul B y
  cases i with
  | zero => exact hB
  | succ q =>
      letI : Subsingleton (PDDifferential A
          (truncVerschiebungIdealPD 0 hZ)) := hM
      cases q with
      | zero =>
          let h := exteriorPower.oneEquiv B
            (PDDifferential A (truncVerschiebungIdealPD 0 hZ))
          exact ⟨fun x y => h.injective (Subsingleton.elim (h x) (h y))⟩
      | succ q =>
          have hspan : Submodule.span B
              (Set.range (fun _ : Fin 1 =>
                (0 : PDDifferential A (truncVerschiebungIdealPD 0 hZ)))) = ⊤ := by
            ext x
            constructor
            · intro _; exact trivial
            · intro _
              rw [Subsingleton.elim x 0]
              exact Submodule.subset_span (Set.mem_range_self (0 : Fin 1))
          exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt
            (fun _ => (0 : PDDifferential A (truncVerschiebungIdealPD 0 hZ)))
            hspan
            (q + 2) (by
              have : Nat.card (Fin 1) = 1 := Nat.card_fin _
              omega)

noncomputable def baseFinalRestriction :
    LevelDGA.CrossLevelHom
      (algebraFinalLevelAt hR hZ 0
        (recursiveDegreeOneSuccessorData hR hZ 0).stage)
      (rawPDLevel p hR hZ 0) := by
  let data := recursiveDegreeOneSuccessorData hR hZ 0
  let rawR := rawRestrictionCross p hR hZ 0
  have hI : ∀ {i : ℕ} (x : (rawPDLevel p hR hZ 1).P i),
      x ∈ (stageVerschiebungIdeal p hR hZ 0 data.stage.prev).carrier i →
        rawR.toFun i x = 0 := by
    intro i x hx
    letI : Subsingleton ((rawPDLevel p hR hZ 0).P i) := raw_zero_subsingleton hR hZ i
    exact Subsingleton.elim _ _
  let qI := LevelDGA.HomogeneousDGAIdeal.quotientFactorCross
    (p := p) (S := S) (n := 0)
    (stageVerschiebungIdeal p hR hZ 0 data.stage.prev) rawR hI
  let qOver : LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ 0 data.stage.prev)
      (rawPDLevel p hR hZ 0) := qI
  let over := stageOverlineLevel p hR hZ 0 data.stage.prev
  let raw := data.stage.prev.level
  let V := stageVerschiebungMap p hR hZ 0 data.stage.prev
  let F := (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I).toFun
  have hJ : ∀ {i : ℕ} (x : over.P i),
      x ∈ (projectionFormulaIdeal p over raw V F).carrier i →
        qOver.toFun i x = 0 := by
    intro i x hx
    letI : Subsingleton ((rawPDLevel p hR hZ 0).P i) := raw_zero_subsingleton hR hZ i
    exact Subsingleton.elim _ _
  let qJ := LevelDGA.HomogeneousDGAIdeal.quotientFactorCross
    (p := p) (S := S) (n := 0)
    (projectionFormulaIdeal p over raw V F) qOver hJ
  exact qJ

theorem baseFinalRestriction_comp_factor
    {i : ℕ} (x : (rawPDLevel p hR hZ 1).P i) :
    (baseFinalRestriction hR hZ).toFun i
        ((algebraFinalQuotHom hR hZ 0
          (recursiveDegreeOneSuccessorData hR hZ 0).stage).toFun i x) =
      (rawRestrictionCross p hR hZ 0).toFun i x := by
  rfl

end
end DRW
