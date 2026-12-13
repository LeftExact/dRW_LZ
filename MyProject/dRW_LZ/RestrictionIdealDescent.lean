import MyProject.dRW_LZ.InductionStage
import MyProject.dRW_LZ.RestrictionRawLevel
import MyProject.dRW_LZ.CrossLevelDescent

noncomputable section

namespace DRW

universe v

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- Seed-to-seed restriction is enough to transport the entire first
Verschiebung ideal to the preceding stage. -/
theorem rawRestriction_maps_stageVerschiebungIdeal
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) next k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k) :
    ∀ {k : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ (stageVerschiebungIdeal p hR hZ (n + 1) next).carrier k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k := by
  intro k x hx
  exact crossLevel_DGAIdeal_descent p
    (stageVerschiebungSeeds p hR hZ (n + 1) next)
    (stageVerschiebungIdeal p hR hZ n prev)
    (rawRestrictionCross p hR hZ (n + 1)).toFun
    (σ := fun c => TruncatedWittVector.truncate (p := p) (n := n + 1)
      (m := n + 2) (Nat.le_succ (n + 1)) c)
    (fun a b => (rawRestrictionCross p hR hZ (n + 1)).map_add a b)
    (fun c a => (rawRestrictionCross p hR hZ (n + 1)).map_smul c a)
    (fun a b => (rawRestrictionCross p hR hZ (n + 1)).map_mul b a)
    (fun a => (rawRestrictionCross p hR hZ (n + 1)).map_d a)
    hseeds x hx

/- The restriction induced on the first quotient levels.  The raw map is
    first post-composed with the preceding quotient map, then factored through
    the next Verschiebung ideal. -/
noncomputable def stageOverlineRestriction
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) next k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k) :
    LevelDGA.CrossLevelHom
      (stageOverlineLevel p hR hZ (n + 1) next)
      (stageOverlineLevel p hR hZ n prev) := by
  let r := rawRestrictionCross p hR hZ (n + 1)
  let q := stageOverlineQuotHom p hR hZ n prev
  let f : LevelDGA.CrossLevelHom
      (rawPDLevel p hR hZ (n + 2))
      (stageOverlineLevel p hR hZ n prev) := {
    toFun := fun i x => q.toFun i (r.toFun i x)
    map_add := by
      intro i x y
      rw [r.map_add, q.map_add]
    map_mul := by
      intro i j x y
      rw [r.map_mul, q.map_mul]
    map_one := by
      rw [r.map_one, q.map_one]
    map_d := by
      intro i x
      rw [r.map_d, q.map_d]
    map_scalar := by
      intro c
      rw [r.map_scalar, q.map_scalar]
      }
  apply LevelDGA.HomogeneousDGAIdeal.quotientFactorCross
    (p := p) (S := S)
    (stageVerschiebungIdeal p hR hZ (n + 1) next)
    f
  intro i x hx
  change (stageVerschiebungIdeal p hR hZ n prev).quotientHom.toFun i
    (r.toFun i x) = 0
  exact LevelDGA.HomogeneousDGAIdeal.quotientHom_kills
    (p := p) (S := S) (n := n + 1)
    (C := rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n prev) (r.toFun i x)
    (rawRestriction_maps_stageVerschiebungIdeal p hR hZ next prev hseeds x hx)

theorem stageOverlineRestriction_comp_mk
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) next k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k)
    {i : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P i) :
    (stageOverlineRestriction p hR hZ next prev hseeds).toFun i
      ((stageOverlineQuotHom p hR hZ (n + 1) next).toFun i x) =
      (stageOverlineQuotHom p hR hZ n prev).toFun i
        ((rawRestrictionCross p hR hZ (n + 1)).toFun i x) := rfl

/- The second quotient has the same closure reduction.  The only genuinely
   stage-specific input is that the induced restriction sends each projection
   relation seed to the preceding projection ideal. -/
theorem crossLevel_maps_projectionFormulaIdeal
    {n : ℕ}
    {C : LevelDGA p S (n + 2)}
    {D : LevelDGA p S (n + 1)}
    {rawC : LevelDGA p S (n + 1)}
    {rawD : LevelDGA p S n}
    (VC : ∀ i, rawC.P i → C.P i)
    (FC : ∀ i, C.P i → rawC.P i)
    (VD : ∀ i, rawD.P i → D.P i)
    (FD : ∀ i, D.P i → rawD.P i)
    (r : LevelDGA.CrossLevelHom C D)
    (hseeds : ∀ k (x : C.P k),
      x ∈ projRelSeeds p C rawC VC FC k →
        r.toFun k x ∈ (projectionFormulaIdeal p D rawD VD FD).carrier k) :
    ∀ {k : ℕ} (x : C.P k),
      x ∈ (projectionFormulaIdeal p C rawC VC FC).carrier k →
        r.toFun k x ∈ (projectionFormulaIdeal p D rawD VD FD).carrier k := by
  intro k x hx
  exact crossLevel_DGAIdeal_descent p
    (projRelSeeds p C rawC VC FC)
    (projectionFormulaIdeal p D rawD VD FD)
    r.toFun
    (σ := fun c => TruncatedWittVector.truncate (p := p) (n := n + 1)
      (m := n + 2) (Nat.le_succ (n + 1)) c)
    (fun a b => r.map_add a b)
    (fun c a => r.map_smul c a)
    (fun a b => r.map_mul b a)
    (fun a => r.map_d a)
    hseeds x hx

/- Once the projection seeds are transported, the restriction factors through
   the second quotient as well. -/
noncomputable def finalRestriction
    {n : ℕ}
    {C : LevelDGA p S (n + 2)}
    {D : LevelDGA p S (n + 1)}
    {rawC : LevelDGA p S (n + 1)}
    {rawD : LevelDGA p S n}
    (VC : ∀ i, rawC.P i → C.P i)
    (FC : ∀ i, C.P i → rawC.P i)
    (VD : ∀ i, rawD.P i → D.P i)
    (FD : ∀ i, D.P i → rawD.P i)
    (r : LevelDGA.CrossLevelHom C D)
    (hseeds : ∀ k (x : C.P k),
      x ∈ projRelSeeds p C rawC VC FC k →
        r.toFun k x ∈ (projectionFormulaIdeal p D rawD VD FD).carrier k) :
    LevelDGA.CrossLevelHom
      (finalLevel p C rawC VC FC)
      (finalLevel p D rawD VD FD) := by
  let q := finalQuotHom p D rawD VD FD
  let f : LevelDGA.CrossLevelHom C (finalLevel p D rawD VD FD) := {
    toFun := fun i x => q.toFun i (r.toFun i x)
    map_add := by
      intro i x y
      rw [r.map_add, q.map_add]
    map_mul := by
      intro i j x y
      rw [r.map_mul, q.map_mul]
    map_one := by
      rw [r.map_one, q.map_one]
    map_d := by
      intro i x
      rw [r.map_d, q.map_d]
    map_scalar := by
      intro c
      rw [r.map_scalar, q.map_scalar] }
  let hkill : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n + 1)
      (projectionFormulaIdeal p C rawC VC FC) f := by
    intro i x hx
    change q.toFun i (r.toFun i x) = 0
    apply LevelDGA.HomogeneousDGAIdeal.quotientHom_kills
      (p := p) (S := S) (n := n + 1)
      (C := D) (projectionFormulaIdeal p D rawD VD FD)
    exact crossLevel_maps_projectionFormulaIdeal p VC FC VD FD r hseeds x hx
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactorCross
    (p := p) (S := S) (n := n + 1)
    (projectionFormulaIdeal p C rawC VC FC) f hkill

theorem finalRestriction_comp_mk
    {n : ℕ}
    {C : LevelDGA p S (n + 2)}
    {D : LevelDGA p S (n + 1)}
    {rawC : LevelDGA p S (n + 1)}
    {rawD : LevelDGA p S n}
    (VC : ∀ i, rawC.P i → C.P i)
    (FC : ∀ i, C.P i → rawC.P i)
    (VD : ∀ i, rawD.P i → D.P i)
    (FD : ∀ i, D.P i → rawD.P i)
    (r : LevelDGA.CrossLevelHom C D)
    (hseeds : ∀ k (x : C.P k),
      x ∈ projRelSeeds p C rawC VC FC k →
        r.toFun k x ∈ (projectionFormulaIdeal p D rawD VD FD).carrier k)
    {i : ℕ} (x : C.P i) :
    (finalRestriction p VC FC VD FD r hseeds).toFun i
      ((finalQuotHom p C rawC VC FC).toFun i x) =
      (finalQuotHom p D rawD VD FD).toFun i (r.toFun i x) := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactorCross_comp
    (p := p) (S := S) (n := n + 1)
    (projectionFormulaIdeal p C rawC VC FC)
    (let q := finalQuotHom p D rawD VD FD
     { toFun := fun j y => q.toFun j (r.toFun j y)
       map_add := by intro j a b; rw [r.map_add, q.map_add]
       map_mul := by intro j k a b; rw [r.map_mul, q.map_mul]
       map_one := by rw [r.map_one, q.map_one]
       map_d := by intro j a; rw [r.map_d, q.map_d]
       map_scalar := by intro c; rw [r.map_scalar, q.map_scalar] })
    (by
      intro j y hy
      apply LevelDGA.HomogeneousDGAIdeal.quotientHom_kills
        (p := p) (S := S) (n := n + 1)
        (C := D) (projectionFormulaIdeal p D rawD VD FD)
      exact crossLevel_maps_projectionFormulaIdeal p VC FC VD FD r hseeds y hy)
    x

end DRW
