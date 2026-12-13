import MyProject.dRW_LZ.LevelQuotient
import MyProject.dRW_LZ.CrossLevelDescent

/-!
# Second ideal J and final level (M7)
-/

open DRW DRWWittVector WittVector

noncomputable section

universe u v

namespace DRW

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- The projection formula relation seeds for the J ideal. -/
noncomputable def projRelSeeds
    {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (i : ℕ) :
    Submodule (TruncatedWittVector p (n + 1) S) (overline.P i) :=
  Submodule.span _
    {x : overline.P i | ∃ (j : ℕ) (hj : j ≤ i)
      (ω : raw.P (i - j)) (η : overline.P j),
      x = cast (congrArg overline.P (by omega : j + (i - j) = i))
            (Vmap (j + (i - j)) (raw.mul ω (Fmap j η))) -
          cast (congrArg overline.P (by omega : j + (i - j) = i))
            (overline.mul (Vmap (i - j) ω) η)}

/-- The second ideal J in the overline level, using `fromSeeds`. -/
noncomputable def projectionFormulaIdeal
    {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j) :
    LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n + 1) overline :=
  LevelDGA.HomogeneousDGAIdeal.fromSeeds overline
    (projRelSeeds p overline raw Vmap Fmap)

/-- The final level: overline quotiented by J. -/
noncomputable def finalLevel
    {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j) : LevelDGA p S (n + 1) :=
  LevelDGA.HomogeneousDGAIdeal.quotientLevel p overline
    (projectionFormulaIdeal p overline raw Vmap Fmap)

/-- The quotient map from overline to the final level. -/
noncomputable def finalQuotHom
    {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j) :
    LevelDGA.Hom overline (finalLevel p overline raw Vmap Fmap) :=
  LevelDGA.HomogeneousDGAIdeal.quotientHom p overline
    (projectionFormulaIdeal p overline raw Vmap Fmap)

/-! Bundle the second quotient descent when the overline Frobenius already
preserves the cross-level DGA structure. -/

noncomputable def frobeniusFinalCross {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.CrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross) :
    LevelDGA.CrossLevelHom (finalLevel p overline raw Vmap Fmap) raw :=
  LevelDGA.HomogeneousDGAIdeal.quotientFactorCross
    (p := p) (S := S) (n := n)
    (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross hkill

theorem frobeniusFinalCross_comp_mk {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.CrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross)
    {i : ℕ} (x : overline.P i) :
    (frobeniusFinalCross (p := p) overline raw Vmap Fmap Fcross hkill).toFun i
      ((finalQuotHom p overline raw Vmap Fmap).toFun i x) =
    Fcross.toFun i x := rfl

/- The correctly typed Frobenius descent.  The older `frobeniusFinalCross`
API is retained for restriction-style experiments; this version enforces the
Frobenius scalar map at the type level. -/
noncomputable def frobeniusFinalFrobCross {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross) :
    LevelDGA.FrobeniusCrossLevelHom (finalLevel p overline raw Vmap Fmap) raw :=
  LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusCross
    (p := p) (S := S) (n := n)
    (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross hkill

theorem frobeniusFinalFrobCross_comp_mk {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross)
    {i : ℕ} (x : overline.P i) :
    (frobeniusFinalFrobCross (p := p) overline raw Vmap Fmap Fcross hkill).toFun i
      ((finalQuotHom p overline raw Vmap Fmap).toFun i x) = Fcross.toFun i x := rfl

/-! Correctly typed algebra-only Frobenius descent.  The final quotient is a
DGA quotient, but the Frobenius itself is not a chain map; its differential
identities are proved from the FV/FdV and Teichmuller relations instead. -/

noncomputable def frobeniusFinalAlgebraCross {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (finalLevel p overline raw Vmap Fmap) raw :=
  LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross
    (p := p) (S := S) (n := n)
    (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross hkill

theorem frobeniusFinalAlgebraCross_comp_mk {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross)
    {i : ℕ} (x : overline.P i) :
    (frobeniusFinalAlgebraCross (p := p) overline raw Vmap Fmap Fcross hkill).toFun i
      ((finalQuotHom p overline raw Vmap Fmap).toFun i x) = Fcross.toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross_comp
    (p := p) (S := S) (n := n)
    (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross hkill x

/-- The descended V map: compose with the final quotient. -/
noncomputable def verschiebungFinal {n : ℕ} (i : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Vmap' : raw.P i → overline.P i) :
    raw.P i → (finalLevel p overline raw Vmap Fmap).P i :=
  fun x => (finalQuotHom p overline raw Vmap Fmap).toFun i (Vmap' x)

/-- The cross-level hypothesis saying that `Fmap` kills the second ideal `J`.
This is the exact well-definedness condition for descending Frobenius through
the final quotient. -/
def FrobeniusKillsProjectionIdeal {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j) : Prop :=
  ∀ {j : ℕ} (x : overline.P j),
      x ∈ (projectionFormulaIdeal p overline raw Vmap Fmap).carrier j →
      Fmap j x = 0

theorem FrobeniusKillsProjectionIdeal.ofSeeds {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_add : ∀ {i : ℕ} (a b : overline.P i),
      Fmap i (a + b) = Fmap i a + Fmap i b)
    (Fmap_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
      (a : overline.P i),
      Fmap i (c • a) = TruncatedWittVector.truncFrobenius n c • Fmap i a)
    (Fmap_mul : ∀ {i j : ℕ} (x : overline.P i) (y : overline.P j),
      Fmap (j + i) (overline.mul x y) = raw.mul (Fmap i x) (Fmap j y))
    (Fmap_d : ∀ {i : ℕ} (x : overline.P i),
      Fmap (i + 1) (overline.d x) = raw.d (Fmap i x))
    (hseeds : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap k → Fmap k x = 0) :
    FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap := by
  intro i x hx
  exact crossLevel_kills_fromSeeds p overline raw
    (projRelSeeds p overline raw Vmap Fmap) Fmap
    (fun a b => Fmap_add a b)
    (fun c a => Fmap_smul c a)
    (fun x y => Fmap_mul y x)
    (fun x => Fmap_d x)
    hseeds x hx

/- The corresponding correct interface for an algebra-only Frobenius.  The
ordinary seed images and the images of differentials of generated members
are supplied separately; no `Fmap_d` chain-map law is assumed. -/
theorem FrobeniusAlgebraKillsProjectionIdeal.ofSeeds {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hseeds : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k → Fmap.toFun k x = 0)
     (d_seed : ∀ k (x : overline.P k),
       x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
       Fmap.toFun (k + 1) (overline.d x) = 0) :
    LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap.toFun) Fmap := by
  unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
  intro i x hx
  change LevelDGA.DGAIdealMember overline
    (projRelSeeds p overline raw Vmap Fmap.toFun) i x at hx
  exact (LevelDGA.frobeniusAlgebraCross_kills_and_d_fromSeeds overline raw
    (projRelSeeds p overline raw Vmap Fmap.toFun) Fmap hseeds d_seed x hx).1

theorem FrobeniusAlgebraKillsProjectionIdeal.of_FV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hFV : ∀ i (x : raw.P i),
      Fmap.toFun i (Vmap i x) = (p : TruncatedWittVector p n S) • x)
     (d_seed : ∀ k (x : overline.P k),
       x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
       Fmap.toFun (k + 1) (overline.d x) = 0) :
    LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap.toFun) Fmap := by
  have hseed : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
        Fmap.toFun k x = 0 := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, hj, ω, η, rfl⟩
        have hjk : j + (k - j) = k := by omega
        have h₁ := hFV (j + (k - j))
          (raw.mul ω (Fmap.toFun j η))
        have h₂ := hFV (k - j) ω
        have hmul := Fmap.map_mul (Vmap (k - j) ω) η
        have hsub : ∀ (a b : overline.P k),
            Fmap.toFun k (a - b) = Fmap.toFun k a - Fmap.toFun k b := by
          intro a b
          rw [sub_eq_add_neg, Fmap.map_add]
          have hz := Fmap.map_add (i := k) (-b) b
          have hzero : Fmap.toFun k (0 : overline.P k) = 0 :=
            LevelDGA.FrobeniusCrossAlgebraMap.map_zero Fmap
          rw [neg_add_cancel, hzero] at hz
          have hneg : Fmap.toFun k (-b) = -Fmap.toFun k b := by
            exact eq_neg_of_add_eq_zero_left hz.symm
          rw [hneg, sub_eq_add_neg]
        rw [hsub]
        have hmap_cast {a b : ℕ} (h : a = b) (z : overline.P a) :
            Fmap.toFun b (cast (congrArg overline.P h) z) =
              cast (congrArg raw.P h) (Fmap.toFun a z) := by
          cases h
          rfl
        have hfirst : Fmap.toFun k
            (cast (congrArg overline.P hjk)
              (Vmap (j + (k - j)) (raw.mul ω (Fmap.toFun j η)))) =
            cast (congrArg raw.P hjk)
              ((p : TruncatedWittVector p n S) •
                raw.mul ω (Fmap.toFun j η)) := by
          rw [hmap_cast hjk]
          exact congrArg (cast (congrArg raw.P hjk)) h₁
        have hsecond : Fmap.toFun k
            (cast (congrArg overline.P hjk)
              (overline.mul (Vmap (k - j) ω) η)) =
            cast (congrArg raw.P hjk)
              (raw.mul ((p : TruncatedWittVector p n S) • ω)
                (Fmap.toFun j η)) := by
          rw [hmap_cast hjk, hmul, h₂]
        rw [hfirst, hsecond]
        have hscalar :
            (p : TruncatedWittVector p n S) • raw.mul ω (Fmap.toFun j η) =
              raw.mul ((p : TruncatedWittVector p n S) • ω)
                (Fmap.toFun j η) := by
          rw [← raw.scalar_mul' (p : TruncatedWittVector p n S) ω]
          rw [← raw.scalar_mul' (p : TruncatedWittVector p n S)
            (raw.mul ω (Fmap.toFun j η))]
          exact (raw.mul_assoc (i := 0) (j := k - j) (k := j)
            (raw.scalar (p : TruncatedWittVector p n S)) ω
            (Fmap.toFun j η)).symm
        rw [hscalar]
        exact sub_self _
    | zero => exact LevelDGA.FrobeniusCrossAlgebraMap.map_zero Fmap
    | add x y _ _ hx hy => rw [Fmap.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Fmap.map_smul, hx, smul_zero]
  unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
  intro i x hx
  exact FrobeniusAlgebraKillsProjectionIdeal.ofSeeds p overline raw Vmap
    Fmap hseed d_seed x hx

/- The fixed-generator differential calculation underlying the second
quotient.  It isolates the normalized `FdV` and `dF` identities from the
span/ideal closure argument.  The scalar-centrality hypothesis is explicit
because `LevelDGA` records left scalar multiplication, while the Leibniz
calculation also moves a scalar through a right factor. -/
theorem projectionSeed_differential_of_FdV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ i, raw.P i → overline.P i)
    (Fmap : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hFV : ∀ i (x : raw.P i), Fmap.toFun i (Vmap i x) =
      (p : TruncatedWittVector p n S) • x)
    (hFdV : ∀ i (x : raw.P i),
      Fmap.toFun (i + 1) (overline.d (Vmap i x)) = raw.d x)
    (hdF : ∀ i (x : overline.P i),
      raw.d (Fmap.toFun i x) =
        (p : TruncatedWittVector p n S) •
          Fmap.toFun (i + 1) (overline.d x))
    (hcentral : ∀ {i j : ℕ} (x : raw.P i)
      (a : TruncatedWittVector p n S) (y : raw.P j),
      raw.mul x (a • y) = a • raw.mul x y)
    (j m : ℕ) (ω : raw.P m) (η : overline.P j) :
    Fmap.toFun (j + m + 1)
        (overline.d
          (Vmap (j + m) (raw.mul ω (Fmap.toFun j η)) -
            overline.mul (Vmap m ω) η)) = 0 := by
  have hdneg {i : ℕ} (x : overline.P i) :
      overline.d (-x) = -overline.d x := by
    have h := overline.d_add x (-x)
    rw [add_neg_cancel, LevelDGA.d_zero] at h
    have h' : overline.d (-x) + overline.d x = 0 := by
      simpa [add_comm] using h.symm
    exact eq_neg_of_add_eq_zero_left h'
  rw [sub_eq_add_neg, overline.d_add, hdneg, Fmap.map_add, Fmap.map_neg]
  rw [hFdV]
  rw [overline.d_mul]
  rw [Fmap.map_add]
  let hdVω : overline.P (m + 1) := overline.d (Vmap m ω)
  have hmul1 :
      Fmap.toFun (j + m + 1)
          (overline.mul (i := m + 1) (j := j) hdVω η) =
        cast (congrArg raw.P (by omega : j + (m + 1) = j + m + 1))
          (raw.mul (raw.d ω) (Fmap.toFun j η)) := by
    exact Fmap.map_mul_cast (by omega : j + (m + 1) = j + m + 1)
      hdVω η |>.trans (by dsimp [hdVω]; rw [hFdV])
  rw [hmul1]
  have hcast2 : (j + 1) + m = j + m + 1 := by omega
  have hmul2 :
      Fmap.toFun (j + m + 1)
          (cast (congrArg overline.P hcast2)
            ((-1 : ℤ) ^ m • overline.mul (Vmap m ω) (overline.d η))) =
        cast (congrArg raw.P hcast2)
          ((-1 : ℤ) ^ m •
            raw.mul (Fmap.toFun m (Vmap m ω))
              (Fmap.toFun (j + 1) (overline.d η))) := by
    rw [Fmap.map_cast hcast2, Fmap.map_zsmul, Fmap.map_mul]
  have hmul2' :
      Fmap.toFun (j + m + 1)
          (Eq.mp (congrArg overline.P hcast2) ((-1 : ℤ) ^ m •
            overline.mul (Vmap m ω) (overline.d η))) =
        cast (congrArg raw.P hcast2)
          ((-1 : ℤ) ^ m •
            raw.mul (Fmap.toFun m (Vmap m ω))
              (Fmap.toFun (j + 1) (overline.d η))) := by
    simpa using hmul2
  rw [hmul2']
  rw [raw.d_mul]
  rw [hFV, hdF]
  rw [hcentral]
  have hscalar :
      (p : TruncatedWittVector p n S) • raw.mul ω
          (Fmap.toFun (j + 1) (overline.d η)) =
        raw.mul ((p : TruncatedWittVector p n S) • ω)
          (Fmap.toFun (j + 1) (overline.d η)) := by
    rw [← raw.scalar_mul' (p : TruncatedWittVector p n S) ω]
    rw [← raw.scalar_mul' (p : TruncatedWittVector p n S)
      (raw.mul ω (Fmap.toFun (j + 1) (overline.d η)))]
    exact (raw.mul_assoc (i := 0) (j := m) (k := j + 1)
      (raw.scalar (p : TruncatedWittVector p n S)) ω
      (Fmap.toFun (j + 1) (overline.d η))).symm
  rw [← hscalar]
  simp [smul_smul]

/- The generator calculation extends through the span operations.  This is
   kept separate from the quotient descent so the only non-formal input is
   the fixed-generator cancellation above. -/
theorem projectionSeeds_differential_of_FdV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ i, raw.P i → overline.P i)
    (Fmap : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hFV : ∀ i (x : raw.P i), Fmap.toFun i (Vmap i x) =
      (p : TruncatedWittVector p n S) • x)
    (hFdV : ∀ i (x : raw.P i),
      Fmap.toFun (i + 1) (overline.d (Vmap i x)) = raw.d x)
    (hdF : ∀ i (x : overline.P i),
      raw.d (Fmap.toFun i x) =
        (p : TruncatedWittVector p n S) •
          Fmap.toFun (i + 1) (overline.d x))
    (hcentral : ∀ {i j : ℕ} (x : raw.P i)
      (a : TruncatedWittVector p n S) (y : raw.P j),
      raw.mul x (a • y) = a • raw.mul x y)
    (hseed : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
        Fmap.toFun k x = 0) :
    ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
        Fmap.toFun (k + 1) (overline.d x) = 0 := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, ω, η, rfl⟩
      let hdeg : j + (k - j) = k := by omega
      let A : overline.P (j + (k - j)) :=
        Vmap (j + (k - j)) (raw.mul ω (Fmap.toFun j η))
      let B : overline.P (j + (k - j)) :=
        overline.mul (Vmap (k - j) ω) η
      have hfixed := projectionSeed_differential_of_FdV p overline raw Vmap Fmap
        hFV hFdV hdF hcentral j (k - j) ω η
      have hdneg {i : ℕ} (z : overline.P i) :
          overline.d (-z) = -overline.d z := by
        have h := overline.d_add z (-z)
        rw [add_neg_cancel, LevelDGA.d_zero] at h
        exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)
      have dcast {a b : ℕ} (h : a = b) (z : overline.P a) :
          overline.d (cast (congrArg overline.P h) z) =
            cast (congrArg overline.P (congrArg Nat.succ h))
              (overline.d z) := by
        cases h
        rfl
      have cast_sub {a b : ℕ} (h : a = b) (u v : overline.P a) :
          cast (congrArg overline.P h) (u - v) =
            cast (congrArg overline.P h) u -
              cast (congrArg overline.P h) v := by
        cases h
        rfl
      have cast_add {a b : ℕ} (h : a = b) (u v : overline.P a) :
          cast (congrArg overline.P h) (u + v) =
            cast (congrArg overline.P h) u +
              cast (congrArg overline.P h) v := by
        cases h
        rfl
      have cast_neg {a b : ℕ} (h : a = b) (u : overline.P a) :
          cast (congrArg overline.P h) (-u) =
            -cast (congrArg overline.P h) u := by
        cases h
        rfl
      have hsucc : j + (k - j) + 1 = k + 1 := by omega
      have hdiff :
          overline.d (cast (congrArg overline.P hdeg) A -
            cast (congrArg overline.P hdeg) B) =
          cast (congrArg overline.P (congrArg Nat.succ hdeg))
            (overline.d (A - B)) := by
        rw [sub_eq_add_neg, overline.d_add, hdneg]
        rw [dcast hdeg, dcast hdeg]
        conv_rhs =>
          rw [sub_eq_add_neg, overline.d_add, hdneg]
        rw [cast_add, cast_neg] <;> omega
      rw [hdiff, Fmap.map_cast hsucc]
      exact (congrArg (cast (congrArg raw.P hsucc)) hfixed).trans
        (LevelDGA.cast_zero (D := raw) hsucc)
  | zero =>
      simp [LevelDGA.d_zero, LevelDGA.FrobeniusCrossAlgebraMap.map_zero]
  | add x y _ _ hx hy =>
      rw [overline.d_add, Fmap.map_add, hx, hy, add_zero]
  | smul c x hxm hx =>
      rw [← overline.scalar_mul' c x, overline.d_mul, Fmap.map_add]
      have hfirst := Fmap.map_mul (i := 1) (j := k)
        (overline.d (overline.scalar c)) x
      have hsecond := Fmap.map_mul (i := 0) (j := k + 1)
        (overline.scalar c) (overline.d x)
      have hfirst_zero :
          Fmap.toFun (k + 1)
              (overline.mul (overline.d (overline.scalar c)) x) = 0 := by
        calc
          _ = raw.mul
                (Fmap.toFun 1 (overline.d (overline.scalar c)))
                (Fmap.toFun k x) := by simpa using hfirst
          _ = 0 := by rw [hseed k x hxm, LevelDGA.mul_zero]
      have hsecond_zero :
          Fmap.toFun (k + 1)
              (overline.mul (i := 0) (j := k + 1)
                (overline.scalar c) (overline.d x)) = 0 := by
        calc
          _ = raw.mul (Fmap.toFun 0 (overline.scalar c))
                (Fmap.toFun (k + 1) (overline.d x)) := by
                  simpa [Nat.add_zero] using hsecond
          _ = 0 := by rw [hx, LevelDGA.mul_zero]
      simpa [hfirst_zero, hsecond_zero]

/- A normalized projection-ideal descent interface.  This packages the
   generator/span calculation above with the ordinary FV, FdV, and dF laws;
   callers no longer need to prove a differential law separately for every
   element of the seed span. -/
theorem FrobeniusAlgebraKillsProjectionIdeal.of_FV_FdV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ i, raw.P i → overline.P i)
    (Fmap : LevelDGA.FrobeniusCrossAlgebraMap overline raw)
    (hFV : ∀ i (x : raw.P i), Fmap.toFun i (Vmap i x) =
      (p : TruncatedWittVector p n S) • x)
    (hFdV : ∀ i (x : raw.P i),
      Fmap.toFun (i + 1) (overline.d (Vmap i x)) = raw.d x)
    (hdF : ∀ i (x : overline.P i),
      raw.d (Fmap.toFun i x) =
        (p : TruncatedWittVector p n S) •
          Fmap.toFun (i + 1) (overline.d x))
    (hcentral : ∀ {i j : ℕ} (x : raw.P i)
      (a : TruncatedWittVector p n S) (y : raw.P j),
      raw.mul x (a • y) = a • raw.mul x y) :
    LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap.toFun) Fmap := by
  have hseed : ∀ k (x : overline.P k),
      x ∈ projRelSeeds p overline raw Vmap Fmap.toFun k →
        Fmap.toFun k x = 0 := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨j, hj, ω, η, rfl⟩
        have hjk : j + (k - j) = k := by omega
        have h₁ := hFV (j + (k - j))
          (raw.mul ω (Fmap.toFun j η))
        have h₂ := hFV (k - j) ω
        have hmul := Fmap.map_mul (Vmap (k - j) ω) η
        have hsub : ∀ (a b : overline.P k),
            Fmap.toFun k (a - b) = Fmap.toFun k a - Fmap.toFun k b := by
          intro a b
          exact Fmap.map_sub a b
        rw [hsub]
        have hfirst : Fmap.toFun k
            (cast (congrArg overline.P hjk)
              (Vmap (j + (k - j)) (raw.mul ω (Fmap.toFun j η)))) =
            cast (congrArg raw.P hjk)
              ((p : TruncatedWittVector p n S) •
                raw.mul ω (Fmap.toFun j η)) := by
          rw [Fmap.map_cast hjk]
          exact congrArg (cast (congrArg raw.P hjk)) h₁
        have hsecond : Fmap.toFun k
            (cast (congrArg overline.P hjk)
              (overline.mul (Vmap (k - j) ω) η)) =
            cast (congrArg raw.P hjk)
              (raw.mul ((p : TruncatedWittVector p n S) • ω)
                (Fmap.toFun j η)) := by
          rw [Fmap.map_cast hjk, hmul, h₂]
        rw [hfirst, hsecond]
        have hscalar :
            (p : TruncatedWittVector p n S) • raw.mul ω
                (Fmap.toFun j η) =
              raw.mul ((p : TruncatedWittVector p n S) • ω)
                (Fmap.toFun j η) := by
          rw [← raw.scalar_mul' (p : TruncatedWittVector p n S) ω]
          rw [← raw.scalar_mul' (p : TruncatedWittVector p n S)
            (raw.mul ω (Fmap.toFun j η))]
          exact (raw.mul_assoc (i := 0) (j := k - j) (k := j)
            (raw.scalar (p : TruncatedWittVector p n S)) ω
            (Fmap.toFun j η)).symm
        rw [hscalar]
        exact sub_self _
    | zero => exact Fmap.map_zero
    | add x y _ _ hx hy => rw [Fmap.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Fmap.map_smul, hx, smul_zero]
  unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
  intro i x hx
  change LevelDGA.DGAIdealMember overline
    (projRelSeeds p overline raw Vmap Fmap.toFun) i x at hx
  exact (LevelDGA.frobeniusAlgebraCross_kills_and_d_fromSeeds overline raw
    (projRelSeeds p overline raw Vmap Fmap.toFun) Fmap hseed
    (projectionSeeds_differential_of_FdV p overline raw Vmap Fmap
      hFV hFdV hdF hcentral hseed) x hx).1

/-!
The projection seeds are killed whenever the cross-level map satisfies the
Frobenius--Verschiebung identity.  The order of the two factors in the seed
is important: it matches `F(V ω) = p • ω` without invoking graded
commutativity.
-/
theorem frobeniusKillsProjectionIdeal_of_FV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_add : ∀ {i : ℕ} (a b : overline.P i),
      Fmap i (a + b) = Fmap i a + Fmap i b)
    (Fmap_smul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
      (a : overline.P i),
      Fmap i (c • a) = TruncatedWittVector.truncFrobenius n c • Fmap i a)
    (Fmap_mul : ∀ {i j : ℕ} (x : overline.P i) (y : overline.P j),
      Fmap (j + i) (overline.mul x y) = raw.mul (Fmap i x) (Fmap j y))
    (Fmap_d : ∀ {i : ℕ} (x : overline.P i),
      Fmap (i + 1) (overline.d x) = raw.d (Fmap i x))
    (hFV : ∀ i (x : raw.P i),
      Fmap i (Vmap i x) = (p : TruncatedWittVector p n S) • x) :
    FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap := by
  apply FrobeniusKillsProjectionIdeal.ofSeeds p overline raw Vmap Fmap
    Fmap_add Fmap_smul Fmap_mul Fmap_d
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, ω, η, rfl⟩
      have hjk : j + (k - j) = k := by omega
      have h₁ := hFV (j + (k - j))
        (raw.mul ω (Fmap j η))
      have h₂ := hFV (k - j) ω
      have hmul := Fmap_mul (Vmap (k - j) ω) η
      have hsub : ∀ (a b : overline.P k),
          Fmap k (a - b) = Fmap k a - Fmap k b := by
        intro a b
        rw [sub_eq_add_neg, Fmap_add]
        have hz := Fmap_add (i := k) (-b) b
        have hzero : Fmap k (0 : overline.P k) = 0 := by
          exact LevelDGA.addMap_zero (Fmap k) (fun a b => Fmap_add a b)
        rw [neg_add_cancel, hzero] at hz
        have hneg : Fmap k (-b) = -Fmap k b := by
          exact eq_neg_of_add_eq_zero_left hz.symm
        rw [hneg, sub_eq_add_neg]
      rw [hsub]
      have hmap_cast {a b : ℕ} (h : a = b) (z : overline.P a) :
          Fmap b (cast (congrArg overline.P h) z) =
            cast (congrArg raw.P h) (Fmap a z) := by
        cases h
        rfl
      have hfirst : Fmap k
          (cast (congrArg overline.P hjk)
            (Vmap (j + (k - j)) (raw.mul ω (Fmap j η)))) =
          cast (congrArg raw.P hjk)
            ((p : TruncatedWittVector p n S) • raw.mul ω (Fmap j η)) := by
        rw [hmap_cast hjk]
        exact congrArg (cast (congrArg raw.P hjk)) h₁
      have hsecond : Fmap k
          (cast (congrArg overline.P hjk)
            (overline.mul (Vmap (k - j) ω) η)) =
          cast (congrArg raw.P hjk)
            (raw.mul ((p : TruncatedWittVector p n S) • ω) (Fmap j η)) := by
        rw [hmap_cast hjk, hmul, h₂]
      rw [hfirst, hsecond]
      have hscalar :
          (p : TruncatedWittVector p n S) • raw.mul ω (Fmap j η) =
            raw.mul ((p : TruncatedWittVector p n S) • ω) (Fmap j η) := by
        rw [← raw.scalar_mul' (p : TruncatedWittVector p n S) ω]
        rw [← raw.scalar_mul' (p : TruncatedWittVector p n S)
          (raw.mul ω (Fmap j η))]
        exact (raw.mul_assoc (i := 0) (j := k - j) (k := j)
          (raw.scalar (p : TruncatedWittVector p n S)) ω (Fmap j η)).symm
      rw [hscalar]
      exact sub_self _
  | zero =>
      exact LevelDGA.addMap_zero (Fmap k) (fun a b => Fmap_add a b)
  | add x y _ _ hx hy =>
      rw [Fmap_add, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [Fmap_smul, hx, smul_zero]

theorem frobeniusKillsProjectionIdeal_of_cross_FV {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom overline raw)
    (hFV : ∀ i (x : raw.P i),
      Fcross.toFun i (Vmap i x) =
      (p : TruncatedWittVector p n S) • x) :
    FrobeniusKillsProjectionIdeal p overline raw Vmap
      (fun i x => Fcross.toFun i x) := by
  let Fmap : ∀ i, overline.P i → raw.P i := fun i x => Fcross.toFun i x
  change FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap
  have hadd : ∀ {i : ℕ} (x y : overline.P i),
      Fmap i (x + y) = Fmap i x + Fmap i y := by
    intro i x y
    exact Fcross.map_add x y
  have hsmul : ∀ {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
      (x : overline.P i),
      Fmap i (c • x) = TruncatedWittVector.truncFrobenius n c • Fmap i x := by
    intro i c x
    change Fcross.toFun i (c • x) =
      TruncatedWittVector.truncFrobenius n c • Fcross.toFun i x
    rw [← overline.scalar_mul' c x]
    have h : Fcross.toFun i
        (overline.mul (overline.scalar c) x) =
        raw.mul (Fcross.toFun 0 (overline.scalar c))
          (Fcross.toFun i x) := by
      convert Fcross.map_mul (overline.scalar c) x using 1 <;> simp
    rw [h, Fcross.map_scalar, raw.scalar_mul']
  have hmul : ∀ {i j : ℕ} (x : overline.P i) (y : overline.P j),
      Fmap (j + i) (overline.mul x y) = raw.mul (Fmap i x) (Fmap j y) := by
    intro i j x y
    exact Fcross.map_mul x y
  have hd : ∀ {i : ℕ} (x : overline.P i),
      Fmap (i + 1) (overline.d x) = raw.d (Fmap i x) := by
    intro i x
    exact Fcross.map_d x
  have hkill : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap :=
    frobeniusKillsProjectionIdeal_of_FV p overline raw Vmap Fmap
      hadd hsmul hmul hd (by simpa [Fmap] using hFV)
  intro i x hx
  simpa [Fmap] using hkill (j := i) x hx

/-- Degreewise descent of Frobenius through the second quotient by `J`.

The codomain is level `n`, while the quotient source is level `n + 1`; hence
this is intentionally not packaged as a same-level `LevelDGA.Hom`. -/
noncomputable def frobeniusFinal {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap) :
    (finalLevel p overline raw Vmap Fmap).P j → raw.P j :=
  Quotient.lift (Fmap j)
    (fun a b (h : (Submodule.quotientRel
        (p := (projectionFormulaIdeal p overline raw Vmap Fmap).carrier j)) a b) => by
      have hab : a - b ∈ (projectionFormulaIdeal p overline raw Vmap Fmap).carrier j :=
        (Submodule.quotientRel_def
          (p := (projectionFormulaIdeal p overline raw Vmap Fmap).carrier j)).mp h
      have hkill : Fmap j (a - b) = 0 := Fmap_kills_J (a - b) hab
      have hsub : Fmap j (a - b) = Fmap j a - Fmap j b := Fmap_sub j a b
      rw [hkill] at hsub
      exact sub_eq_zero.mp hsub.symm)

/-- The descended Frobenius agrees with the original representative-level
Frobenius after the final quotient map. -/
theorem frobeniusFinal_comp_mk {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap)
    (x : overline.P j) :
      frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J
      ((finalQuotHom p overline raw Vmap Fmap).toFun j x) = Fmap j x := rfl

theorem frobeniusFinalFrobCross_eq_degreewise {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross)
    (hsub : ∀ i (x : overline.P i), Fcross.toFun i x = Fmap i x) :
    ∀ i (x : (finalLevel p overline raw Vmap Fmap).P i),
      (frobeniusFinalFrobCross (p := p) overline raw Vmap Fmap Fcross hkill).toFun i x =
        frobeniusFinal p i overline raw Vmap Fmap
          (fun j a b => by
            calc
              Fmap j (a - b) = Fcross.toFun j (a - b) := (hsub j (a - b)).symm
              _ = Fcross.toFun j a - Fcross.toFun j b := Fcross.map_sub a b
              _ = Fmap j a - Fmap j b := by rw [hsub j a, hsub j b])
          (fun {j} y hy => by
            rw [← hsub j y]
            exact hkill y hy) x := by
  intro i x
  refine Quotient.inductionOn x ?_
  intro a
  change Fcross.toFun i a = Fmap i a
  exact hsub i a

theorem frobeniusFinalCross_eq_degreewise {n : ℕ}
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fcross : LevelDGA.CrossLevelHom overline raw)
    (hkill : LevelDGA.HomogeneousDGAIdeal.CrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p overline raw Vmap Fmap) Fcross)
    (hsub : ∀ i (x : overline.P i), Fcross.toFun i x = Fmap i x)
    (Fmap_sub : ∀ i (a b : overline.P i),
      Fmap i (a - b) = Fmap i a - Fmap i b) :
    ∀ i (x : (finalLevel p overline raw Vmap Fmap).P i),
      (frobeniusFinalCross (p := p) overline raw Vmap Fmap Fcross hkill).toFun i x =
        frobeniusFinal p i overline raw Vmap Fmap Fmap_sub
          (fun {j} y hy => by
            rw [← hsub j y]
            exact hkill y hy) x := by
  intro i x
  refine Quotient.inductionOn x ?_
  intro a
  simp only [frobeniusFinalCross, LevelDGA.HomogeneousDGAIdeal.quotientFactorCross,
    frobeniusFinal, Quotient.lift_mk]
  exact hsub i a

/-! The quotient lift inherits the additive-group laws of the map it
descends.  Keeping these as explicit lemmas is useful in the induction step:
the final quotient is only a level DGA, so the descended Frobenius is
deliberately represented degreewise rather than bundled as a `LevelDGA.Hom`.
-/

theorem frobeniusFinal_zero {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap) :
    frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J
      (0 : (finalLevel p overline raw Vmap Fmap).P j) = 0 := by
  change Fmap j 0 = 0
  have h := Fmap_sub j 0 0
  simpa using h

theorem frobeniusFinal_add {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap)
    (a b : (finalLevel p overline raw Vmap Fmap).P j) :
    frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J (a + b) =
      frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J a +
        frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change Fmap j (x + y) = Fmap j x + Fmap j y
  have hzero : Fmap j 0 = 0 := by
    have h := Fmap_sub j 0 0
    simpa using h
  have hneg : Fmap j (-y) = -Fmap j y := by
    have h := Fmap_sub j 0 y
    simpa [hzero] using h
  have h := Fmap_sub j x (-y)
  simpa [sub_neg_eq_add, hneg] using h

theorem frobeniusFinal_neg {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap)
    (a : (finalLevel p overline raw Vmap Fmap).P j) :
    frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J (-a) =
      -frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J a := by
  refine Quotient.inductionOn a ?_
  intro x
  change Fmap j (-x) = -Fmap j x
  have h := Fmap_sub j 0 x
  have hzero : Fmap j 0 = 0 := by
    have hz := Fmap_sub j 0 0
    simpa using hz
  simpa [hzero] using h

theorem frobeniusFinal_sub {n : ℕ} (j : ℕ)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (Fmap_sub : ∀ j (a b : overline.P j),
      Fmap j (a - b) = Fmap j a - Fmap j b)
    (Fmap_kills_J : FrobeniusKillsProjectionIdeal p overline raw Vmap Fmap)
    (a b : (finalLevel p overline raw Vmap Fmap).P j) :
    frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J (a - b) =
      frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J a -
        frobeniusFinal p j overline raw Vmap Fmap Fmap_sub Fmap_kills_J b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change Fmap j (x - y) = Fmap j x - Fmap j y
  exact Fmap_sub j x y

/-- The projection formula holds in the final level for representatives from
`overline`. -/
theorem projectionFormulaFinal_mk {n : ℕ} (k j : ℕ) (hj : j ≤ k)
    (overline : LevelDGA p S (n + 1))
    (raw : LevelDGA p S n)
    (Vmap : ∀ k, raw.P k → overline.P k)
    (Fmap : ∀ j, overline.P j → raw.P j)
    (ω : raw.P (k - j))
    (η : overline.P j) :
    (finalQuotHom p overline raw Vmap Fmap).toFun k
      (cast (congrArg overline.P (by omega : j + (k - j) = k))
        (Vmap (j + (k - j)) (raw.mul ω (Fmap j η)))) =
    (finalQuotHom p overline raw Vmap Fmap).toFun k
      (cast (congrArg overline.P (by omega : j + (k - j) = k))
        (overline.mul (Vmap (k - j) ω) η)) := by
  change Submodule.Quotient.mk
      (p := (projectionFormulaIdeal p overline raw Vmap Fmap).carrier k)
      (cast (congrArg overline.P (by omega : j + (k - j) = k))
        (Vmap (j + (k - j)) (raw.mul ω (Fmap j η)))) =
    Submodule.Quotient.mk
      (p := (projectionFormulaIdeal p overline raw Vmap Fmap).carrier k)
      (cast (congrArg overline.P (by omega : j + (k - j) = k))
        (overline.mul (Vmap (k - j) ω) η))
  rw [Submodule.Quotient.eq]
  have hseed :
      cast (congrArg overline.P (by omega : j + (k - j) = k))
          (Vmap (j + (k - j)) (raw.mul ω (Fmap j η))) -
        cast (congrArg overline.P (by omega : j + (k - j) = k))
          (overline.mul (Vmap (k - j) ω) η)
        ∈ projRelSeeds p overline raw Vmap Fmap k := by
    refine Submodule.subset_span ?_
    exact ⟨j, hj, ω, η, rfl⟩
  exact LevelDGA.mem_fromSeeds_of_mem overline
    (projRelSeeds p overline raw Vmap Fmap) k
    (cast (congrArg overline.P (by omega : j + (k - j) = k))
    (Vmap (j + (k - j)) (raw.mul ω (Fmap j η))) -
      cast (congrArg overline.P (by omega : j + (k - j) = k))
        (overline.mul (Vmap (k - j) ω) η)) hseed

end DRW

end
