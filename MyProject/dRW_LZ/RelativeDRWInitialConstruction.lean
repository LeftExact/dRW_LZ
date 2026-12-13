import MyProject.dRW_LZ.LevelDGA
import MyProject.dRW_LZ.LevelQuotient
import MyProject.dRW_LZ.RawPDLevel
import MyProject.dRW_LZ.VerschiebungMap
import MyProject.dRW_LZ.VerschiebungQuotient
import MyProject.dRW_LZ.ProjectionFormula
import MyProject.dRW_LZ.InductionStage
import MyProject.dRW_LZ.FrobeniusDegreeOneData
import MyProject.dRW_LZ.FrobeniusTrunc
import MyProject.dRW_LZ.DegreeOneRestrictionNaturality
import MyProject.dRW_LZ.RestrictionIdealDescent

/-!
# Theorem 5.6: pre-M8 assembly of the standard construction

The eventual final level at each step is produced by the two-fold quotient:
1. `rawPDLevel(n+1)` — raw PD de Rham DGA
2. First quotient by I_{n+1} (verschiebung relations) → `overlineLevel`
3. Second quotient by J_{n+1} (projection formula) → final level

This file assembles the checked pre-M8 objects and deliberately keeps the
remaining previous-level-valued ideal-killing hypotheses explicit.  It does
not pretend that the full initial-object theorem is proved before those
obligations are supplied.
-/

open DRW DRWWittVector WittVector

universe v

namespace DRW

/- The degree-one contract is now strong enough to discharge the only
   non-formal input of the exterior-power differential argument.  Keeping
   this bridge here avoids introducing a dependency cycle between the
   contract construction and the transport definitions. -/
set_option maxHeartbeats 2000000 in
theorem degreeOneFrobeniusTransport_dF
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : FrobeniusDegreeOneData p hR hZ n)
    (ω : frobOmega p hR hZ (n + 1) (q + 1)) :
    (p : TruncatedWittVector p n S) •
        frobeniusTransport p hR hZ n (q + 1) φ.map
          (frobD p hR hZ (n + 1) (q + 1) ω) =
      frobD p hR hZ n (q + 1)
        (frobeniusTransport p hR hZ n q φ.map ω) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  let P : frobOmega p hR hZ (n + 1) (q + 1) → Prop := fun u =>
    (p : TruncatedWittVector p n S) •
        frobeniusTransport p hR hZ n (q + 1) φ.map
          (frobD p hR hZ (n + 1) (q + 1) u) =
      frobD p hR hZ n (q + 1)
        (frobeniusTransport p hR hZ n q φ.map u)
  have hgen : ∀ g : Fin (q + 1) → TruncatedWittVector p (n + 1) S,
      P (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun k => frobUD p hR hZ (n + 1) (g k))) := by
    intro g
    unfold P frobD frobUD
    rw [pdDeRhamDifferential_exact_iMulti
      (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (γ := truncVerschiebungIdealPD (n + 1) hZ) q g]
    rw [frobeniusTransport_zero]
    unfold frobeniusTransport
    rw [@exteriorPowerCrossMap_ιMulti
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _ _
      (frobPDiff p hR hZ n) _ _
      (frobPDiff p hR hZ (n + 1)) _ _ (q + 1)
      (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map]
    simp only [smul_zero]
    symm
    apply pdDeRhamDifferential_ιMulti_closed
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) q
      (fun k => φ.map (frobUD p hR hZ (n + 1) (g k)))
    intro i
    exact frobenius_degree_one_image_closed (p := p) (hR := hR) (hZ := hZ)
      φ (g i)
  have hzero : P 0 := by
    unfold P frobD
    rw [pdDeRhamDifferential_zero_of_zero
      (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (n := q + 1)]
    rw [frobeniusTransport_zero, frobeniusTransport_zero]
    simp [pdDeRhamDifferential_zero_of_zero
      (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD n hZ) (n := q + 1)]
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P frobD at hu hv ⊢
    rw [pdDeRhamDifferential_add
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u v]
    rw [frobeniusTransport_add, frobeniusTransport_add]
    rw [pdDeRhamDifferential_add
      (γ := truncVerschiebungIdealPD n hZ) (q + 1)]
    rw [smul_add, hu, hv]
  have hsmul : ∀ b : TruncatedWittVector p (n + 1) S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P frobD at hu ⊢
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) b u]
    rw [frobeniusTransport_add, frobeniusTransport_smul, smul_add]
    rw [frobeniusTransport_smul]
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD n hZ) (q + 1)
      (TruncatedWittVector.truncFrobenius n b)
      (frobeniusTransport p hR hZ n q φ.map u)]
    have hu2 :
        (p : TruncatedWittVector p n S) •
            (TruncatedWittVector.truncFrobenius n b •
              frobeniusTransport p hR hZ n (q + 1) φ.map
                (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
                  (TruncatedWittVector p (n + 1) S) _ _
                  (truncatedWittAlg p hR hZ (n + 1))
                  (truncVerschiebungIdeal (n + 1) hZ)
                  (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u)) =
          TruncatedWittVector.truncFrobenius n b •
            (@pdDeRhamDifferential (TruncatedWittVector p n R)
              (TruncatedWittVector p n S) _ _
              (truncatedWittAlg p hR hZ n)
              (truncVerschiebungIdeal n hZ)
              (truncVerschiebungIdealPD n hZ) (q + 1)
              (frobeniusTransport p hR hZ n q φ.map u)) := by
      calc
        _ = (p * TruncatedWittVector.truncFrobenius n b) •
            frobeniusTransport p hR hZ n (q + 1) φ.map
              (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
                (TruncatedWittVector p (n + 1) S) _ _
                (truncatedWittAlg p hR hZ (n + 1))
                (truncVerschiebungIdeal (n + 1) hZ)
                (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u) := by
          rw [smul_smul]
        _ = (TruncatedWittVector.truncFrobenius n b * p) •
            frobeniusTransport p hR hZ n (q + 1) φ.map
              (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
                (TruncatedWittVector p (n + 1) S) _ _
                (truncatedWittAlg p hR hZ (n + 1))
                (truncVerschiebungIdeal (n + 1) hZ)
                (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u) := by
          rw [mul_comm]
        _ = TruncatedWittVector.truncFrobenius n b •
            ((p : TruncatedWittVector p n S) •
              frobeniusTransport p hR hZ n (q + 1) φ.map
                (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
                  (TruncatedWittVector p (n + 1) S) _ _
                  (truncatedWittAlg p hR hZ (n + 1))
                  (truncVerschiebungIdeal (n + 1) hZ)
                  (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u)) := by
          rw [smul_smul]
        _ = _ := by rw [hu]
    rw [frobeniusTransport_mul p hR hZ n 0 q φ.map
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) 0 b) u]
    have hdb :
        @pdDeRhamDifferential (TruncatedWittVector p n R)
            (TruncatedWittVector p n S) _ _
            (truncatedWittAlg p hR hZ n)
            (truncVerschiebungIdeal n hZ)
            (truncVerschiebungIdealPD n hZ) 0
            (TruncatedWittVector.truncFrobenius n b) =
        (p : TruncatedWittVector p n S) •
          frobeniusTransport p hR hZ n 0 φ.map
            (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
              (TruncatedWittVector p (n + 1) S) _ _
              (truncatedWittAlg p hR hZ (n + 1))
              (truncVerschiebungIdeal (n + 1) hZ)
              (truncVerschiebungIdealPD (n + 1) hZ) 0 b) := by
      unfold frobeniusTransport
      rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero]
      rw [@exteriorPowerCrossMap_ιMulti
        (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p n S) _ _
        (frobPDiff p hR hZ n) _ _
        (frobPDiff p hR hZ (n + 1)) _ _ 1
        (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map]
      calc
        _ = exteriorPower.ιMulti (TruncatedWittVector p n S) 1
            (fun _ : Fin 1 =>
              (p : TruncatedWittVector p n S) •
                φ.map (frobUD p hR hZ (n + 1) b)) := by
          congr 1
          funext k
          simpa [frobUD] using
            (frobenius_degree_one_dF_zero (p := p) (hR := hR) (hZ := hZ) φ b)
        _ = _ := by
          have hfun :
              (fun _ : Fin 1 =>
                (p : TruncatedWittVector p n S) •
                  φ.map (frobUD p hR hZ (n + 1) b)) =
              (p : TruncatedWittVector p n S) •
                (fun _ : Fin 1 => φ.map (frobUD p hR hZ (n + 1) b)) := by
            funext k
            rfl
          rw [hfun, ιMulti_one_smul]
    rw [hdb, hu2]
    rw [pdOmegaMul_smul_left]
  have hspan : Submodule.span (TruncatedWittVector p (n + 1) S)
      (Set.range fun g : Fin (q + 1) → TruncatedWittVector p (n + 1) S =>
        exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun k => frobUD p hR hZ (n + 1) (g k))) = ⊤ :=
    span_pdOmega_exact_eq_top
      (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (truncVerschiebungIdealPD (n + 1) hZ) q
  have htop : ω ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      (frobOmega p hR hZ (n + 1) (q + 1))) := trivial
  rw [← hspan] at htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ _) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro c u _ hu; exact hsmul c u hu)
    htop

set_option maxHeartbeats 2000000 in
theorem degreeZeroFrobeniusAlgebraCross_dF
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P 0) :
    (rawPDLevel p hR hZ n).d
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun 0 x) =
      (p : TruncatedWittVector p n S) •
        (rawFrobeniusAlgebraCross p hR hZ n φ).toFun 1
          ((rawPDLevel p hR hZ (n + 1)).d x) := by
  change TruncatedWittVector p (n + 1) S at x
  dsimp [rawPDLevel, rawFrobeniusAlgebraCross, frobeniusCross, frobD]
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero]
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  unfold frobeniusTransport
  rw [@exteriorPowerCrossMap_ιMulti
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _
    (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ 1
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ.map]
  have h := frobenius_degree_one_dF_zero
    (p := p) (hR := hR) (hZ := hZ) φ x
  have h' := congrArg
    (fun z : frobPDiff p hR hZ n =>
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ : Fin 1 => z) : (rawPDLevel p hR hZ n).P 1)) h
  have hs := ιMulti_one_smul
    (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ)
    (p : TruncatedWittVector p n S)
    (fun _ : Fin 1 => φ.map (frobUD p hR hZ (n + 1) x))
  have hfun :
      (fun _ : Fin 1 => (p : TruncatedWittVector p n S) •
        φ.map (frobUD p hR hZ (n + 1) x)) =
        (p : TruncatedWittVector p n S) •
          (fun _ : Fin 1 => φ.map (frobUD p hR hZ (n + 1) x)) := by
    funext k
    rfl
  rw [hfun, hs] at h'
  exact h'

set_option maxHeartbeats 2000000 in
theorem stageFrobeniusAlgebraDataOfDegreeOne_dF
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) (i : ℕ)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    D.level.d ((stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
      D.toPreviousLevelData { map := D.factor } φ).map i x) =
    (p : TruncatedWittVector p n S) •
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ).map (i + 1)
          ((rawPDLevel p hR hZ (n + 1)).d x) := by
  dsimp [stageFrobeniusAlgebraDataOfDegreeOne,
    StageFrobeniusAlgebraData.ofRawCross]
  rw [← D.factor.map_d]
  have hraw :
      (rawPDLevel p hR hZ n).d
          ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i x) =
        (p : TruncatedWittVector p n S) •
          (rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
            ((rawPDLevel p hR hZ (n + 1)).d x) := by
    cases i with
    | zero => exact degreeZeroFrobeniusAlgebraCross_dF hR hZ φ x
    | succ i =>
        exact (degreeOneFrobeniusTransport_dF
          (p := p) (R := R) (S := S) hR hZ φ (q := i) x).symm
  have hfactor := congrArg (D.factor.toFun (i + 1)) hraw
  rw [D.factor.map_smul] at hfactor
  exact hfactor

theorem stageFrobeniusAlgebraOverline_dF_ofDegreeOne
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map) :
    ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      D.level.d
          ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ) hI).toFun i x) =
        (p : TruncatedWittVector p n S) •
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ) hI).toFun (i + 1)
            ((stageOverlineLevel p hR hZ n D.toPreviousLevelData).d x) := by
  intro i x
  refine Quotient.inductionOn x ?_
  intro a
  change D.level.d
      (D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i a)) = _
  change D.level.d
      (D.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i a)) =
    (p : TruncatedWittVector p n S) •
      D.factor.toFun (i + 1)
        ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
          ((rawPDLevel p hR hZ (n + 1)).d a))
  rw [← D.factor.map_d]
  have hraw :
      (rawPDLevel p hR hZ n).d
          ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun i a) =
        (p : TruncatedWittVector p n S) •
          (rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
            ((rawPDLevel p hR hZ (n + 1)).d a) := by
    cases i with
    | zero => exact degreeZeroFrobeniusAlgebraCross_dF hR hZ φ a
    | succ i =>
        exact (degreeOneFrobeniusTransport_dF
          (p := p) (R := R) (S := S) hR hZ φ (q := i) a).symm
  rw [hraw, D.factor.map_smul]

theorem stageFrobeniusAlgebraDataOfDegreeOne_kills_I
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hdseed : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map (i + 1)
        ((rawPDLevel p hR hZ (n + 1)).d x) = 0) :
    StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map := by
  let F := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let f := StageFrobeniusAlgebraData.rawCross p hR hZ F
  have hseed : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
        f.toFun i x = 0 := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨e, rfl⟩
        exact stageFrobeniusAlgebraDataOfDegreeOne_rawV_zero
          (p := p) (hR := hR) (hZ := hZ) D φ i e.val e.property
    | zero => exact LevelDGA.FrobeniusCrossAlgebraMap.map_zero f
    | add x y _ _ hx hy => rw [f.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [f.map_smul, hx, smul_zero]
  intro i x hx
  exact (LevelDGA.frobeniusAlgebraCross_kills_and_d_fromSeeds
    (rawPDLevel p hR hZ (n + 1)) D.level
    (stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData) f hseed hdseed
    x hx).1

theorem stageFrobeniusAlgebraDataOfDegreeOne_FdVexprAcc
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (c : TruncatedWittVector p n S)
    (e : RawFormExpr p R S n i) :
    D.factor.toFun (i + 1)
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
        ((rawPDLevel p hR hZ (n + 1)).d
          (evalRawLevel p hR hZ (n + 1) i
            (VexprAcc p i c e)))) =
      D.level.d (c • D.factor.toFun i
        (evalRawLevel p hR hZ n i e)) := by
  induction e generalizing c with
  | zero =>
      rw [show VexprAcc p _ c (.zero : RawFormExpr p R S n _) =
        (.zero : RawFormExpr p R S (n + 1) _) by rfl,
        evalRawLevel_zero, evalRawLevel_zero]
      rw [LevelDGA.d_zero, LevelDGA.FrobeniusCrossAlgebraMap.map_zero]
      simp only [LevelDGA.Hom.map_zero, smul_zero, D.level.d_zero]
  | add a b iha ihb =>
      simp only [VexprAcc]
      rw [evalRawLevel_add, (rawPDLevel p hR hZ (n + 1)).d_add,
        (rawFrobeniusAlgebraCross p hR hZ n φ).map_add,
        D.factor.map_add, evalRawLevel_add, D.factor.map_add,
        smul_add, D.level.d_add, iha, ihb]
  | neg a iha =>
      rw [show VexprAcc p _ c (.neg a) =
        .neg (VexprAcc p _ c a) by rfl,
        evalRawLevel_neg, evalRawLevel_neg]
      rw [LevelDGA.d_neg p, (rawFrobeniusAlgebraCross p hR hZ n φ).map_neg,
        D.factor.map_neg, D.factor.map_neg]
      have harg : c • (-D.factor.toFun _
          (evalRawLevel p hR hZ n _ a)) =
          -(c • D.factor.toFun _ (evalRawLevel p hR hZ n _ a)) := by
        module
      rw [harg]
      rw [LevelDGA.d_neg p, iha]
  | smul d a iha =>
      rw [show VexprAcc p _ c (.smul d a) =
        VexprAcc p _ (c * d) a by rfl,
        evalRawLevel_smul]
      rw [D.factor.map_smul]
      rw [smul_smul]
      exact iha (c := c * d)
  | coeff b =>
      simp only [VexprAcc]
      have hv : evalRawLevel p hR hZ (n + 1) 0
          (.coeff (TruncatedWittVector.truncVerschiebung n (c * b))) =
          evalRawLevel p hR hZ (n + 1) 0
            (Vexpr p 0 (.coeff (c * b))) := by
        simp [Vexpr, VexprAcc]
      rw [hv]
      rw [PreviousLevelFactorData.frobeniusAlgebra_dV_coeff
        (p := p) (hR := hR) (hZ := hZ) D φ (c * b)]
      rw [D.factor.map_d]
      rw [show evalRawLevel p hR hZ n 0 (.coeff (c * b)) =
          c • evalRawLevel p hR hZ n 0 (.coeff b) by rfl,
        D.factor.map_smul]
  | @gen k g =>
      let raw := rawPDLevel p hR hZ (n + 1)
      let cross := rawFrobeniusAlgebraCross p hR hZ n φ
      let gv := evalRawLevel p hR hZ (n + 1) (k + 1)
        (.gen (fun j => TruncatedWittVector.truncVerschiebung n (g j)))
      have hgen : cross.toFun (k + 2) (raw.d gv) = 0 := by
        exact frobeniusCross_dV_gen_zero p hR hZ n k φ g
      have hcoeff := PreviousLevelFactorData.frobeniusAlgebra_dV_coeff
        (p := p) (hR := hR) (hZ := hZ) D φ c
      change D.factor.toFun (k + 2)
        (cross.toFun (k + 2)
          (raw.d ((TruncatedWittVector.truncVerschiebung n c) • gv))) = _
      rw [← raw.scalar_mul', raw.d_mul, cross.map_add, D.factor.map_add]
      let dvc : raw.P 1 :=
        cast (congrArg raw.P (by omega : 0 + 1 = 1))
          (raw.d (i := 0)
            (raw.scalar (TruncatedWittVector.truncVerschiebung n c)))
      have hmul := cross.map_mul_cast
        (i := 1) (j := k + 1) (k := k + 2) (h := by omega)
        dvc gv
      have hmul' : cross.toFun (k + 2)
          (cast (congrArg raw.P (by omega : (k + 1) + 1 = k + 2))
            (raw.mul (i := 1) (j := k + 1) dvc gv)) =
          (rawPDLevel p hR hZ n).mul
            (cross.toFun 1 dvc)
            (cross.toFun (k + 1) gv) := by
        simpa using hmul
      change D.factor.toFun (k + 2)
          (cross.toFun (k + 2)
            (cast (congrArg raw.P (by omega : (k + 1) + 1 = k + 2))
              (raw.mul (i := 1) (j := k + 1) dvc gv))) + _ = _
      rw [hmul']
      have hfactor : D.factor.toFun (k + 2)
          (cast (congrArg (rawPDLevel p hR hZ n).P
              (by omega : (k + 1) + 1 = k + 2))
            ((rawPDLevel p hR hZ n).mul (i := 1) (j := k + 1)
              (cross.toFun 1 dvc) (cross.toFun (k + 1) gv))) =
          cast (congrArg D.level.P (by omega : (k + 1) + 1 = k + 2))
            (D.level.mul
              (D.factor.toFun 1 (cross.toFun 1 dvc))
              (D.factor.toFun (k + 1) (cross.toFun (k + 1) gv))) := by
        convert D.factor.map_mul (i := 1) (j := k + 1)
          (cross.toFun 1 dvc) (cross.toFun (k + 1) gv) using 1 <;> simp
      change D.factor.toFun (k + 2)
          (cast (congrArg (rawPDLevel p hR hZ n).P
              (by omega : (k + 1) + 1 = k + 2))
            ((rawPDLevel p hR hZ n).mul (i := 1) (j := k + 1)
              (cross.toFun 1 dvc) (cross.toFun (k + 1) gv))) + _ = _
      rw [hfactor]
      have hzero : cross.toFun (k + 2)
          (cast (congrArg raw.P (by omega : (k + 2) + 0 = k + 2))
            (raw.mul (i := 0) (j := k + 2)
              (raw.scalar (TruncatedWittVector.truncVerschiebung n c))
              (raw.d gv))) = 0 := by
        have hm := cross.map_mul_cast
          (i := 0) (j := k + 2) (k := k + 2) (h := by omega)
          (raw.scalar (TruncatedWittVector.truncVerschiebung n c)) (raw.d gv)
        rw [cross.map_scalar, hgen] at hm
        convert hm using 1 <;> simp [LevelDGA.mul_zero]
      have hzero' : cross.toFun (k + 2)
          (raw.mul (i := 0) (j := k + 2)
            (raw.scalar (TruncatedWittVector.truncVerschiebung n c))
            (raw.d gv)) = 0 := by
        convert hzero using 1 <;> simp
      have hzero2 : cross.toFun (k + 2)
          (Eq.mp (congrArg raw.P (by omega : (k + 2) + 0 = k + 2))
            (((-1 : ℤ) ^ 0) •
              raw.mul (i := 0) (j := k + 2)
                (raw.scalar (TruncatedWittVector.truncVerschiebung n c))
                (raw.d gv))) = 0 := by
        simpa using hzero
      rw [hzero2]
      simp only [D.level.mul_zero, D.factor.map_zero, add_zero]
      dsimp [dvc]
      rw [show raw.scalar (TruncatedWittVector.truncVerschiebung n c) =
          evalRawLevel p hR hZ (n + 1) 0
            (Vexpr p 0 (.coeff c)) by
              simp [raw, rawPDLevel, evalRaw, evalRawLevel, Vexpr, VexprAcc]]
      rw [hcoeff]
      have hv : cross.toFun (k + 1) gv =
          evalRawLevel p hR hZ n (k + 1) (.gen g) := by
        exact frobeniusCross_rawGen_dV p hR hZ n k φ g
      rw [hv]
      rw [← D.level.scalar_mul', D.level.d_mul]
      have hdgen : (rawPDLevel p hR hZ n).d
          (evalRawLevel p hR hZ n (k + 1) (.gen g)) = 0 := by
        letI : Algebra (TruncatedWittVector p n R)
            (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
        unfold evalRawLevel evalRaw rawGen
        exact pdDeRhamDifferential_exact_iMulti
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          (truncVerschiebungIdealPD n hZ) k g
      have hclosed' : D.level.d
          (D.factor.toFun (k + 1)
            (evalRawLevel p hR hZ n (k + 1) (.gen g))) = 0 := by
        rw [← D.factor.map_d, hdgen, D.factor.map_zero]
      rw [hclosed']
      have hdc : D.factor.toFun 1
          ((rawPDLevel p hR hZ n).d
            (evalRawLevel p hR hZ n 0 (.coeff c))) =
          D.level.d (D.level.scalar c) := by
        rw [D.factor.map_d]
        rw [show evalRawLevel p hR hZ n 0 (.coeff c) =
            (rawPDLevel p hR hZ n).scalar c by rfl]
        rw [D.factor.map_scalar]
      rw [hdc]
      simp
      exact D.level.mul_zero _

theorem stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map := by
  let F := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let f := StageFrobeniusAlgebraData.rawCross p hR hZ F
  have hseed : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
        f.toFun i x = 0 := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨e, rfl⟩
        exact stageFrobeniusAlgebraDataOfDegreeOne_rawV_zero
          (p := p) (hR := hR) (hZ := hZ) D φ i e.val e.property
    | zero => exact LevelDGA.FrobeniusCrossAlgebraMap.map_zero f
    | add x y _ _ hx hy => rw [f.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [f.map_smul, hx, smul_zero]
  have hdseed : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
      f.toFun (i + 1) ((rawPDLevel p hR hZ (n + 1)).d x) = 0 := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨e, rfl⟩
        have h := stageFrobeniusAlgebraDataOfDegreeOne_FdVexprAcc
          (p := p) (hR := hR) (hZ := hZ) D φ i 1 e.val
        change D.factor.toFun (i + 1)
          ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
            ((rawPDLevel p hR hZ (n + 1)).d
              (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e.val)))) = 0
        rw [show VexprAcc p i 1 e.val = Vexpr p i e.val by
          simp [VexprAcc, Vexpr]] at h
        have heval : D.factor.toFun i
            (evalRawLevel p hR hZ n i e.val) = 0 := by
          exact e.property
        rw [heval] at h
        simpa [F, f, D.level.d_zero, smul_zero] using h
    | zero =>
        change f.toFun (i + 1)
          ((rawPDLevel p hR hZ (n + 1)).d 0) = 0
        rw [(rawPDLevel p hR hZ (n + 1)).d_zero]
        exact f.map_zero
    | add x y _ _ hx hy =>
        rw [(rawPDLevel p hR hZ (n + 1)).d_add, f.map_add, hx, hy, add_zero]
    | smul c x hxm hx =>
        rw [← (rawPDLevel p hR hZ (n + 1)).scalar_mul' c x,
          (rawPDLevel p hR hZ (n + 1)).d_mul, f.map_add]
        have hzero := hseed i x hxm
        have hmul₁ : f.toFun (i + 1)
            (@(rawPDLevel p hR hZ (n + 1)).mul 1 i
              ((rawPDLevel p hR hZ (n + 1)).d
                ((rawPDLevel p hR hZ (n + 1)).scalar c)) x) =
            ((D.toPreviousLevelData).level.mul (f.toFun 1
              ((rawPDLevel p hR hZ (n + 1)).d
                ((rawPDLevel p hR hZ (n + 1)).scalar c)))
              (f.toFun i x)) := by
          convert f.map_mul
            ((rawPDLevel p hR hZ (n + 1)).d
              ((rawPDLevel p hR hZ (n + 1)).scalar c)) x using 1 <;> simp
        rw [hmul₁]
        simp only [hzero, (D.toPreviousLevelData).level.mul_zero, zero_add]
        have hmul₂ : f.toFun (i + 1)
            (@(rawPDLevel p hR hZ (n + 1)).mul 0 (i + 1)
              ((rawPDLevel p hR hZ (n + 1)).scalar c)
              ((rawPDLevel p hR hZ (n + 1)).d x)) =
            ((D.toPreviousLevelData).level.mul (f.toFun 0
              ((rawPDLevel p hR hZ (n + 1)).scalar c))
              (f.toFun (i + 1)
                ((rawPDLevel p hR hZ (n + 1)).d x))) := by
          convert f.map_mul
            ((rawPDLevel p hR hZ (n + 1)).scalar c)
            ((rawPDLevel p hR hZ (n + 1)).d x) using 1 <;> simp
        rw [show ((-1 : ℤ) ^ 0) •
            (rawPDLevel p hR hZ (n + 1)).mul
              ((rawPDLevel p hR hZ (n + 1)).scalar c)
              ((rawPDLevel p hR hZ (n + 1)).d x) =
            (rawPDLevel p hR hZ (n + 1)).mul
              ((rawPDLevel p hR hZ (n + 1)).scalar c)
              ((rawPDLevel p hR hZ (n + 1)).d x) by simp]
        have hcast : f.toFun (i + 1)
            (Eq.mp (by rfl)
              (@(rawPDLevel p hR hZ (n + 1)).mul 0 (i + 1)
                ((rawPDLevel p hR hZ (n + 1)).scalar c)
                ((rawPDLevel p hR hZ (n + 1)).d x))) =
            f.toFun (i + 1)
              (@(rawPDLevel p hR hZ (n + 1)).mul 0 (i + 1)
                ((rawPDLevel p hR hZ (n + 1)).scalar c)
                ((rawPDLevel p hR hZ (n + 1)).d x)) := by rfl
        rw [hcast, hmul₂, hx]
        exact (D.toPreviousLevelData).level.mul_zero _
  intro i x hx
  exact (LevelDGA.frobeniusAlgebraCross_kills_and_d_fromSeeds
    (rawPDLevel p hR hZ (n + 1)) D.level
    (stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData) f hseed hdseed
    x hx).1

theorem stageFrobeniusAlgebraOverline_FdV_ofDegreeOne
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map) :
    ∀ i (x : D.level.P i),
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ) hI).toFun (i + 1)
        ((stageOverlineLevel p hR hZ n D.toPreviousLevelData).d
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)) =
      D.level.d x := by
  intro i x
  let e := stageChooseExpr p hR hZ n i D.toPreviousLevelData x
  have he : D.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ n i D.toPreviousLevelData x
  rw [stageVerschiebungMap_eq p hR hZ n i D.toPreviousLevelData e x he]
  unfold stageVgenClass
  change D.factor.toFun (i + 1)
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun (i + 1)
        ((rawPDLevel p hR hZ (n + 1)).d
          (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)))) = _
  have h := stageFrobeniusAlgebraDataOfDegreeOne_FdVexprAcc
    (p := p) (hR := hR) (hZ := hZ) D φ i 1 e
  rw [← he, D.eval_eq]
  simpa [VexprAcc, Vexpr] using h

/-- Build the raw (unquotiented) level at index k. -/
noncomputable def rawLevelAt {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (k : ℕ) : LevelDGA p S k :=
  rawPDLevel p hR hZ k

/-- The first quotient stage `U_{n+1}/I_{n+1}`.  This is not yet the final
extension level; the second quotient by `J` is `finalLevelAt`. -/
noncomputable def extendLevel {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : LevelDGA p S (n + 1) :=
  overlineLevel p hR hZ n

/-- The checked data still needed before entering M8 for one honest induction
stage.  The raw Frobenius now targets the already-constructed previous level,
not the raw level `n`. -/
structure PreM8StageData {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) where
  prev : PreviousLevelData p hR hZ n
  Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j
  Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
    Fraw j (a - b) = Fraw j a - Fraw j b
  Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw
  Fbar_kills_J : FrobeniusKillsProjectionIdeal p
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev)
    (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I)
  /-- The cross-level DGA structure of the representative Frobenius on the
  first quotient.  Keeping this as data records the actual M6/M7 obligation
  instead of silently treating a degreewise family as a morphism. -/
  Fcross : LevelDGA.FrobeniusCrossLevelHom
    (stageOverlineLevel p hR hZ n prev) prev.level
  Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
    (p := p) (S := S) (n := n)
    (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
      prev.level (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub Fraw_kills_I))
    Fcross
  Fcross_eq_Fbar : ∀ i (x : (stageOverlineLevel p hR hZ n prev).P i),
    Fcross.toFun i x =
      stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub Fraw_kills_I x

/-! A corrected M6--M7 stage contract.  This parallel contract is the one
used by the genuine de Rham--Witt Frobenius: its algebra laws are bundled,
while differential compatibility is supplied only through the FV/FdV and
Teichmuller-specific obligations. -/
structure PreM8AlgebraStageData {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) where
  prev : PreviousLevelData p hR hZ n
  Fraw : StageFrobeniusAlgebraData p hR hZ n prev
  Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
    Fraw.map j (a - b) = Fraw.map j a - Fraw.map j b
  Fraw_kills_I : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw.map
  Fbar_kills_J :
    LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusAlgebraOverline p hR hZ prev Fraw Fraw_kills_I).toFun)
      (stageFrobeniusAlgebraOverline p hR hZ prev Fraw Fraw_kills_I)

noncomputable def algebraFinalLevelAt {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8AlgebraStageData hR hZ n) :
    LevelDGA p S (n + 1) :=
  stageFinalLevel p hR hZ n data.prev data.Fraw.map data.Fraw_sub
    data.Fraw_kills_I

noncomputable def algebraFrobeniusAt {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8AlgebraStageData hR hZ n) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (algebraFinalLevelAt hR hZ n data) data.prev.level :=
  frobeniusFinalAlgebraCross p
    (stageOverlineLevel p hR hZ n data.prev)
    data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.prev data.Fraw
      data.Fraw_kills_I).toFun
    (stageFrobeniusAlgebraOverline p hR hZ data.prev data.Fraw
      data.Fraw_kills_I)
    data.Fbar_kills_J

noncomputable def PreM8AlgebraStageData.ofFraw {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (Fraw : StageFrobeniusAlgebraData p hR hZ n prev)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw.map j (a - b) = Fraw.map j a - Fraw.map j b)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw.map)
     (hFV : ∀ k (x : prev.level.P k),
       (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun k
           (stageVerschiebungMap p hR hZ n prev k x) =
         (p : TruncatedWittVector p n S) • x)
     (hdiff : ∀ k (x : (stageOverlineLevel p hR hZ n prev).P k),
       x ∈ projRelSeeds p (stageOverlineLevel p hR hZ n prev) prev.level
         (stageVerschiebungMap p hR hZ n prev)
         (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun k →
       (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun (k + 1)
         ((stageOverlineLevel p hR hZ n prev).d x) = 0) :
    PreM8AlgebraStageData hR hZ n := by
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI
  have hJ :
      LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
        (p := p) (S := S) (n := n)
        (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
          prev.level (stageVerschiebungMap p hR hZ n prev) Fbar.toFun) Fbar := by
     exact FrobeniusAlgebraKillsProjectionIdeal.of_FV p
       (stageOverlineLevel p hR hZ n prev) prev.level
       (stageVerschiebungMap p hR hZ n prev) Fbar hFV hdiff
  exact { prev := prev, Fraw := Fraw, Fraw_sub := Fraw_sub, Fraw_kills_I := hI, Fbar_kills_J := hJ }

/- The normalized M7 constructor.  Its differential inputs are the
   generator-level FV/FdV/dF identities used by the projection formula
   calculation, rather than a separately quantified law over the entire seed
   span. -/
noncomputable def PreM8AlgebraStageData.ofFraw_FdV {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (Fraw : StageFrobeniusAlgebraData p hR hZ n prev)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw.map j (a - b) = Fraw.map j a - Fraw.map j b)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw.map)
    (hFV : ∀ k (x : prev.level.P k),
      (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun k
          (stageVerschiebungMap p hR hZ n prev k x) =
        (p : TruncatedWittVector p n S) • x)
    (hFdV : ∀ k (x : prev.level.P k),
      (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun (k + 1)
          ((stageOverlineLevel p hR hZ n prev).d
            (stageVerschiebungMap p hR hZ n prev k x)) = prev.level.d x)
    (hdF : ∀ k (x : (stageOverlineLevel p hR hZ n prev).P k),
      prev.level.d
          ((stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun k x) =
        (p : TruncatedWittVector p n S) •
          (stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI).toFun (k + 1)
            ((stageOverlineLevel p hR hZ n prev).d x))
    (hcentral : ∀ {i j : ℕ} (x : prev.level.P i)
      (a : TruncatedWittVector p n S) (y : prev.level.P j),
      prev.level.mul x (a • y) = a • prev.level.mul x y) :
    PreM8AlgebraStageData hR hZ n := by
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ prev Fraw hI
  refine { prev := prev, Fraw := Fraw, Fraw_sub := Fraw_sub, Fraw_kills_I := hI, Fbar_kills_J := ?_ }
  exact FrobeniusAlgebraKillsProjectionIdeal.of_FV_FdV (p := p) (n := n)
    (stageOverlineLevel p hR hZ n prev) prev.level
    (stageVerschiebungMap p hR hZ n prev) Fbar
    hFV hFdV hdF hcentral

/- Specialization to the genuine degree-one Frobenius.  The ordinary
   Frobenius--Verschiebung seed law is proved from the raw `Vexpr` formula;
   the only remaining M7 input is the differential seed law. -/
noncomputable def PreM8AlgebraStageData.ofDegreeOne
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map)
    (hdiff : ∀ k (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P k),
      x ∈ projRelSeeds p (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ) hI).toFun k →
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ) hI).toFun (k + 1)
        ((stageOverlineLevel p hR hZ n D.toPreviousLevelData).d x) = 0) :
    PreM8AlgebraStageData hR hZ n := by
  let F := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ
    D.toPreviousLevelData F hI
  apply PreM8AlgebraStageData.ofFraw hR hZ D.toPreviousLevelData F
    (fun j a b => LevelDGA.FrobeniusCrossAlgebraMap.map_sub
      (StageFrobeniusAlgebraData.rawCross p hR hZ F) a b) hI
  · exact stageFrobeniusAlgebraOverline_frobenius_V_ofDegreeOne
      p hR hZ D φ hI
  · exact hdiff

noncomputable def PreM8AlgebraStageData.ofDegreeOne_FdV
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map)
    (hFdV : ∀ k (x : D.level.P k),
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ) hI).toFun (k + 1)
        ((stageOverlineLevel p hR hZ n D.toPreviousLevelData).d
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData k x)) =
      D.level.d x)
    (hcentral : ∀ {i j : ℕ} (x : D.level.P i)
      (a : TruncatedWittVector p n S) (y : D.level.P j),
      D.level.mul x (a • y) = a • D.level.mul x y) :
    PreM8AlgebraStageData hR hZ n := by
  let F := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  apply PreM8AlgebraStageData.ofFraw_FdV hR hZ D.toPreviousLevelData F
    (fun j a b => LevelDGA.FrobeniusCrossAlgebraMap.map_sub
      (StageFrobeniusAlgebraData.rawCross p hR hZ F) a b) hI
  · exact stageFrobeniusAlgebraOverline_frobenius_V_ofDegreeOne
      p hR hZ D φ hI
  · exact hFdV
  · intro k x
    exact stageFrobeniusAlgebraOverline_dF_ofDegreeOne
      hR hZ D φ hI k x
  · intro i j x a y
    exact hcentral x a y

/- Package the two quotient descents from a proved stage-level Frobenius.
The first quotient data are derived from `F`; only the second quotient's
seed-killing and cross-map compatibility remain explicit hypotheses. -/
noncomputable def PreM8StageData.ofStageFrobenius {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map)
    (hJ : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev F.map
        (fun (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j) =>
          StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ) F (i := j) a b) hI))
    (Fcross : LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (Fcross_kills_J : LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev F.map
          (fun (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j) =>
            StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ) F (i := j) a b) hI)) Fcross)
    (Fcross_eq_Fbar : ∀ i
      (x : (stageOverlineLevel p hR hZ n prev).P i),
      Fcross.toFun i x =
        stageFrobeniusOverline p hR hZ n i prev F.map
          (fun (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j) =>
            StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ) F (i := j) a b) hI x) :
    PreM8StageData hR hZ n :=
  { prev := prev
    Fraw := F.map
    Fraw_sub := fun j (a b : (rawPDLevel p hR hZ (n + 1)).P j) =>
      StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ) F (i := j) a b
    Fraw_kills_I := hI
    Fbar_kills_J := hJ
    Fcross := Fcross
    Fcross_kills_J := Fcross_kills_J
    Fcross_eq_Fbar := Fcross_eq_Fbar }

theorem preM8FrobeniusCross_kills_J_of_eq {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (hJ : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub hI))
    (Fcross : LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (hEq : ∀ i (x : (stageOverlineLevel p hR hZ n prev).P i),
      Fcross.toFun i x =
        stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub hI x) :
    LevelDGA.HomogeneousDGAIdeal.FrobeniusCrossKillsIdeal
      (p := p) (S := S) (n := n)
      (projectionFormulaIdeal p (stageOverlineLevel p hR hZ n prev)
        prev.level (stageVerschiebungMap p hR hZ n prev)
        (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub hI)) Fcross := by
  intro i x hx
  rw [hEq i x]
  exact hJ x hx

theorem preM8ProjectionIdeal_kills_of_cross_FV {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (Fraw : ∀ j, (rawPDLevel p hR hZ (n + 1)).P j → prev.level.P j)
    (Fraw_sub : ∀ j (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      Fraw j (a - b) = Fraw j a - Fraw j b)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fraw)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (hFV : ∀ i (x : prev.level.P i),
      Fcross.toFun i (stageVerschiebungMap p hR hZ n prev i x) =
        (p : TruncatedWittVector p n S) • x)
    (hEq : ∀ i (x : (stageOverlineLevel p hR hZ n prev).P i),
      Fcross.toFun i x =
        stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub hI x) :
    FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev Fraw Fraw_sub hI) := by
  have hcross :
      FrobeniusKillsProjectionIdeal p
        (stageOverlineLevel p hR hZ n prev) prev.level
        (stageVerschiebungMap p hR hZ n prev)
        (fun i x => Fcross.toFun i x) :=
    frobeniusKillsProjectionIdeal_of_cross_FV p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev) Fcross hFV
  have hfun :
      (fun i x => Fcross.toFun i x) =
        (fun i x => stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub hI x) := by
    funext i x
    exact hEq i x
  intro i x hx
  have hx' := hx
  rw [← hfun] at hx'
  have h := hcross (j := i) x hx'
  change Fcross.toFun i x = 0 at h
  rw [hEq i x] at h
  change stageFrobeniusOverline p hR hZ n i prev Fraw Fraw_sub hI x = 0
  exact h

/- The complete M5--M7 package: after the raw seed condition is supplied,
the first ideal is killed automatically; the cross-level FV law then kills
the projection ideal, and equality with the descended representative gives
the final cross-map killing witness. -/
noncomputable def PreM8StageData.ofStageFrobenius_of_rawV_zero
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (F : StageFrobeniusData p hR hZ n prev)
    (hVzero : ∀ i (e : RawFormExpr p R S n i),
      prev.eval i e = 0 →
        F.map i (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) = 0)
    (Fcross : LevelDGA.FrobeniusCrossLevelHom
      (stageOverlineLevel p hR hZ n prev) prev.level)
    (hFV : ∀ i (x : prev.level.P i),
      Fcross.toFun i (stageVerschiebungMap p hR hZ n prev i x) =
        (p : TruncatedWittVector p n S) • x)
    (hEq : ∀ i (x : (stageOverlineLevel p hR hZ n prev).P i),
      Fcross.toFun i x =
        stageFrobeniusOverline p hR hZ n i prev F.map
          (fun (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j) =>
            StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ)
              F (i := j) a b)
          (StageFrobeniusData.kills_I_of_rawV_zero p hR hZ F hVzero) x) :
    PreM8StageData hR hZ n := by
  have hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev F.map :=
    StageFrobeniusData.kills_I_of_rawV_zero p hR hZ F hVzero
  let hsub : ∀ (j : ℕ) (a b : (rawPDLevel p hR hZ (n + 1)).P j),
      F.map j (a - b) = F.map j a - F.map j b :=
    fun j a b => StageFrobeniusData.map_sub (p := p) (hR := hR) (hZ := hZ) F a b
  have hJ : FrobeniusKillsProjectionIdeal p
      (stageOverlineLevel p hR hZ n prev) prev.level
      (stageVerschiebungMap p hR hZ n prev)
      (stageFrobeniusOverline p hR hZ n · prev F.map hsub hI) :=
    preM8ProjectionIdeal_kills_of_cross_FV (p := p) hR hZ prev F.map hsub hI
      Fcross hFV hEq
  exact PreM8StageData.ofStageFrobenius (p := p) hR hZ prev F hI hJ Fcross
    (preM8FrobeniusCross_kills_J_of_eq (p := p) hR hZ prev F.map hsub hI hJ Fcross hEq) hEq

/-- The actual second-quotient level at stage `n+1`, built over the
already-constructed previous level. -/
noncomputable def finalLevelAt {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n) :
    LevelDGA p S (n + 1) :=
  stageFinalLevel p hR hZ n data.prev data.Fraw data.Fraw_sub data.Fraw_kills_I

/-- The fully descended Frobenius at stage `n+1`, after the first quotient by
`I` and second quotient by `J`. -/
noncomputable def finalFrobeniusAt {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n j : ℕ) (data : PreM8StageData hR hZ n) :
    (finalLevelAt hR hZ n data).P j → data.prev.level.P j :=
  stageFrobeniusDescended p hR hZ n j data.prev data.Fraw data.Fraw_sub
    data.Fraw_kills_I data.Fbar_kills_J

/-- The pre-M8 final level obtained from the checked stage data. -/
noncomputable def preM8FinalLevel {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n) :
    LevelDGA p S (n + 1) :=
  finalLevelAt hR hZ n data

/-- The pre-M8 descended Frobenius obtained from the checked stage data. -/
noncomputable def preM8Frobenius {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n j : ℕ) (data : PreM8StageData hR hZ n) :
    (preM8FinalLevel hR hZ n data).P j → data.prev.level.P j :=
  finalFrobeniusAt hR hZ n j data

/-- The final quotient map associated to checked pre-M8 stage data. -/
noncomputable def preM8FinalQuotHom {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n) :
    LevelDGA.Hom (stageOverlineLevel p hR hZ n data.prev)
      (preM8FinalLevel hR hZ n data) :=
  stageFinalQuotHom p hR hZ n data.prev data.Fraw data.Fraw_sub
    data.Fraw_kills_I

/-- The pre-M8 descended Frobenius agrees with the overline representative
Frobenius after quotienting by `J`. -/
theorem preM8Frobenius_comp_mk {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n j : ℕ) (data : PreM8StageData hR hZ n)
    (x : (stageOverlineLevel p hR hZ n data.prev).P j) :
    preM8Frobenius hR hZ n j data
      ((preM8FinalQuotHom hR hZ n data).toFun j x) =
      stageFrobeniusOverline p hR hZ n j data.prev data.Fraw data.Fraw_sub
        data.Fraw_kills_I x := by
  rfl

/- The two quotient descents preserve the cross-level DGA structure once the
representative cross map and its ideal-killing proof have been supplied. -/
noncomputable def preM8FrobeniusCross {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n) :
    LevelDGA.FrobeniusCrossLevelHom (preM8FinalLevel hR hZ n data) data.prev.level :=
  stageFrobeniusFinalFrobCross p hR hZ n data.prev data.Fraw data.Fraw_sub
    data.Fraw_kills_I data.Fcross data.Fcross_kills_J

theorem preM8FrobeniusCross_comp_mk {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n)
    {i : ℕ} (x : (stageOverlineLevel p hR hZ n data.prev).P i) :
    (preM8FrobeniusCross hR hZ n data).toFun i
      ((preM8FinalQuotHom hR hZ n data).toFun i x) =
      data.Fcross.toFun i x := by
  exact frobeniusFinalFrobCross_comp_mk p
    (stageOverlineLevel p hR hZ n data.prev) data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusOverline p hR hZ n · data.prev data.Fraw data.Fraw_sub
      data.Fraw_kills_I) data.Fcross data.Fcross_kills_J x

theorem preM8FrobeniusCross_eq_preM8Frobenius {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8StageData hR hZ n)
    (i : ℕ) (x : (preM8FinalLevel hR hZ n data).P i) :
    (preM8FrobeniusCross hR hZ n data).toFun i x =
      preM8Frobenius hR hZ n i data x := by
  exact frobeniusFinalFrobCross_eq_degreewise p
    (stageOverlineLevel p hR hZ n data.prev) data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusOverline p hR hZ n · data.prev data.Fraw data.Fraw_sub
      data.Fraw_kills_I)
    data.Fcross data.Fcross_kills_J data.Fcross_eq_Fbar i x

/-- The projection formula in the final pre-M8 level. -/
theorem preM8ProjectionFormula {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n k j : ℕ) (hj : j ≤ k) (data : PreM8StageData hR hZ n)
    (ω : data.prev.level.P (k - j))
    (η : (stageOverlineLevel p hR hZ n data.prev).P j) :
    (preM8FinalQuotHom hR hZ n data).toFun k
      (cast (congrArg (stageOverlineLevel p hR hZ n data.prev).P
          (by omega : j + (k - j) = k))
        ((stageVerschiebungMap p hR hZ n data.prev) (j + (k - j))
          (data.prev.level.mul ω
            (stageFrobeniusOverline p hR hZ n j data.prev data.Fraw
              data.Fraw_sub data.Fraw_kills_I η)))) =
    (preM8FinalQuotHom hR hZ n data).toFun k
      (cast (congrArg (stageOverlineLevel p hR hZ n data.prev).P
          (by omega : j + (k - j) = k))
        ((stageOverlineLevel p hR hZ n data.prev).mul
          ((stageVerschiebungMap p hR hZ n data.prev) (k - j) ω) η)) := by
  exact projectionFormulaFinal_mk p k j hj
    (stageOverlineLevel p hR hZ n data.prev) data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusOverline p hR hZ n · data.prev data.Fraw data.Fraw_sub
      data.Fraw_kills_I)
    ω η

/- A single honest quotient stage, viewed as a factor from the raw
   presentation.  This is the bridge needed by the finite-stage recursion:
   the next factor is the composite of the two genuine quotient maps. -/
noncomputable def algebraFinalQuotHom {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (data : PreM8AlgebraStageData hR hZ n) :
    LevelDGA.Hom (rawPDLevel p hR hZ (n + 1))
      (algebraFinalLevelAt hR hZ n data) := by
  let qI := stageOverlineQuotHom p hR hZ n data.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.prev
    data.Fraw data.Fraw_kills_I
  let qJ := finalQuotHom p (stageOverlineLevel p hR hZ n data.prev)
    data.prev.level (stageVerschiebungMap p hR hZ n data.prev) Fbar.toFun
  exact qJ.comp qI

theorem algebraFinalQuotHom_surjective {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) (data : PreM8AlgebraStageData hR hZ n) :
    Function.Surjective
      ((algebraFinalQuotHom hR hZ n data).toFun i) := by
  let I := stageVerschiebungIdeal p hR hZ n data.prev
  let overline := stageOverlineLevel p hR hZ n data.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.prev
    data.Fraw data.Fraw_kills_I
  let J := projectionFormulaIdeal p overline data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev) Fbar.toFun
  let qI := I.quotientHom
  let qJ := J.quotientHom
  intro y
  rcases LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
    (p := p) (C := overline) J i y with ⟨x, hx⟩
  rcases LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
    (p := p) (C := rawPDLevel p hR hZ (n + 1)) I i x with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hcomp : qJ.toFun i (qI.toFun i z) = y :=
    (congrArg (qJ.toFun i) hz).trans hx
  change qJ.toFun i (qI.toFun i z) = y
  exact hcomp

/- The finite-stage successor carrier.  The only nonformal hypotheses are the
   first-ideal killing proof and scalar centrality on the old level; all
   quotient data and the successor factor are constructed here. -/
noncomputable def degreeOnePreM8StageData {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map)
    (hcentral : ∀ {i j : ℕ} (x : D.level.P i)
      (a : TruncatedWittVector p n S) (y : D.level.P j),
      D.level.mul x (a • y) = a • D.level.mul x y) :
    PreM8AlgebraStageData hR hZ n := by
  exact PreM8AlgebraStageData.ofDegreeOne_FdV hR hZ D φ hI
    (stageFrobeniusAlgebraOverline_FdV_ofDegreeOne hR hZ D φ hI)
    hcentral

noncomputable def nextPreviousLevelFactorData {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : PreM8AlgebraStageData hR hZ n) :
    PreviousLevelFactorData p hR hZ (n + 1) where
  level := algebraFinalLevelAt hR hZ n data
  factor := algebraFinalQuotHom hR hZ n data
  factor_surjective := fun i =>
      algebraFinalQuotHom_surjective hR hZ n i data

def ScalarCentral {p : ℕ} [Fact p.Prime] {S : Type v} [CommRing S] {n : ℕ}
    (C : LevelDGA p S n) : Prop :=
  ∀ {i j : ℕ} (x : C.P i) (a : TruncatedWittVector p n S) (y : C.P j),
    C.mul x (a • y) = a • C.mul x y

theorem rawPDLevel_scalarCentral
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} :
    ScalarCentral (rawPDLevel p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  intro i j x a y
  change pdOmegaMul (TruncatedWittVector p n R)
      (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) x (a • y) =
    a • pdOmegaMul (TruncatedWittVector p n R)
      (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) x y
  exact pdOmegaMul_smul_right x a y

theorem scalarCentral_of_surjective_factor
    {p : ℕ} [Fact p.Prime] {S : Type v} [CommRing S] {n : ℕ}
    {C D : LevelDGA p S n} (f : LevelDGA.Hom C D)
    (hsurj : ∀ i, Function.Surjective (f.toFun i))
    (hC : ScalarCentral C) :
    ScalarCentral D := by
  intro i j x a y
  obtain ⟨x₀, hx₀⟩ := hsurj i x
  obtain ⟨y₀, hy₀⟩ := hsurj j y
  rw [← hx₀, ← hy₀]
  rw [← f.map_smul]
  rw [← f.map_mul]
  rw [hC]
  rw [f.map_smul, f.map_mul]

theorem previousLevelFactorData_scalarCentral
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n) :
    ScalarCentral D.level := by
  apply scalarCentral_of_surjective_factor D.factor D.factor_surjective
  exact rawPDLevel_scalarCentral hR hZ

theorem previousLevelFactorData_scalarCentral_early
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n) :
    ScalarCentral D.level := by
  exact previousLevelFactorData_scalarCentral hR hZ D

noncomputable def degreeOnePreM8StageData_auto
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hcentral : ScalarCentral D.level) :
    PreM8AlgebraStageData hR hZ n := by
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
      hR hZ D φ
  exact degreeOnePreM8StageData hR hZ D φ hI hcentral

noncomputable def degreeOnePreM8StageData_fullyAuto
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    PreM8AlgebraStageData hR hZ n :=
  degreeOnePreM8StageData_auto hR hZ D φ
    (previousLevelFactorData_scalarCentral_early hR hZ D)

theorem degreeOnePreM8StageData_prev
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map)
    (hcentral : ∀ {i j : ℕ} (x : D.level.P i)
      (a : TruncatedWittVector p n S) (y : D.level.P j),
      D.level.mul x (a • y) = a • D.level.mul x y) :
    (degreeOnePreM8StageData hR hZ D φ hI hcentral).prev =
      D.toPreviousLevelData := by
  rfl

noncomputable def nextPreviousLevelFactorData_fullyAuto
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    PreviousLevelFactorData p hR hZ (n + 1) :=
  nextPreviousLevelFactorData hR hZ
    (degreeOnePreM8StageData_fullyAuto hR hZ D φ)

noncomputable def basePreviousLevelFactorData
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    PreviousLevelFactorData p hR hZ 0 where
  level := rawPDLevel p hR hZ 0
  factor := LevelDGA.Hom.id (rawPDLevel p hR hZ 0)
  factor_surjective := fun _ => Function.surjective_id

noncomputable def recursivePreviousLevelFactorData
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    (n : ℕ) → PreviousLevelFactorData p hR hZ n
  | 0 => basePreviousLevelFactorData hR hZ
  | n + 1 =>
      nextPreviousLevelFactorData_fullyAuto hR hZ
        (recursivePreviousLevelFactorData hR hZ n)
        (frobeniusDegreeOneData' hR hZ n)

noncomputable def algebraFinalVAt
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : PreM8AlgebraStageData hR hZ n) (i : ℕ) :
    data.prev.level.P i → (algebraFinalLevelAt hR hZ n data).P i :=
  verschiebungFinal p i
    (stageOverlineLevel p hR hZ n data.prev)
    data.prev.level
    (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.prev data.Fraw
      data.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n data.prev i)

/- A successor package retaining the identities used to descend the final
quotient.  `PreM8AlgebraStageData` deliberately stores only the quotient
objects; this wrapper keeps the actual degree-one Frobenius/Verschiebung
witnesses alongside them for the tower assembly. -/
structure DegreeOneSuccessorData
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) where
  prev : PreviousLevelFactorData p hR hZ n
  φ : FrobeniusDegreeOneData p hR hZ n
  hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
    prev.toPreviousLevelData
    (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
      prev.toPreviousLevelData { map := prev.factor } φ).map
  stage : PreM8AlgebraStageData hR hZ n
  hFV : ∀ i (x : stage.prev.level.P i),
    (stageFrobeniusAlgebraOverline p hR hZ stage.prev
      stage.Fraw stage.Fraw_kills_I).toFun i
      (stageVerschiebungMap p hR hZ n stage.prev i x) =
      (p : TruncatedWittVector p n S) • x
  hFdV : ∀ i (x : stage.prev.level.P i),
    (stageFrobeniusAlgebraOverline p hR hZ stage.prev
      stage.Fraw stage.Fraw_kills_I).toFun (i + 1)
      ((stageOverlineLevel p hR hZ n stage.prev).d
        (stageVerschiebungMap p hR hZ n stage.prev i x)) =
       stage.prev.level.d x
  stage_prev_eq : stage.prev = prev.toPreviousLevelData

noncomputable def DegreeOneSuccessorData.mkAuto
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (prev : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    DegreeOneSuccessorData hR hZ n := by
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      prev.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        prev.toPreviousLevelData { map := prev.factor } φ).map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ prev φ
  let stage := degreeOnePreM8StageData hR hZ prev φ hI
    (previousLevelFactorData_scalarCentral hR hZ prev)
  exact
    { prev := prev
      φ := φ
      hI := hI
      stage := stage
      hFV := by
        dsimp [stage, degreeOnePreM8StageData,
          PreM8AlgebraStageData.ofDegreeOne,
          PreM8AlgebraStageData.ofDegreeOne_FdV,
          PreM8AlgebraStageData.ofFraw_FdV]
        exact stageFrobeniusAlgebraOverline_frobenius_V_ofDegreeOne
          p hR hZ prev φ hI
      hFdV := by
        dsimp [stage, degreeOnePreM8StageData,
          PreM8AlgebraStageData.ofDegreeOne,
          PreM8AlgebraStageData.ofDegreeOne_FdV,
          PreM8AlgebraStageData.ofFraw_FdV]
        exact stageFrobeniusAlgebraOverline_FdV_ofDegreeOne
          hR hZ prev φ hI
      stage_prev_eq := by
        dsimp [stage, degreeOnePreM8StageData,
          PreM8AlgebraStageData.ofDegreeOne,
          PreM8AlgebraStageData.ofDegreeOne_FdV,
          PreM8AlgebraStageData.ofFraw_FdV]
        }

theorem DegreeOneSuccessorData.frobenius_final_FV
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n) (i : ℕ)
    (x : data.stage.prev.level.P i) :
    (algebraFrobeniusAt hR hZ n data.stage).toFun i
      (algebraFinalVAt hR hZ data.stage i x) =
      (p : TruncatedWittVector p n S) • x := by
  have hcomp := frobeniusFinalAlgebraCross_comp_mk
    (p := p) (S := S)
    (stageOverlineLevel p hR hZ n data.stage.prev)
    data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I).toFun
     (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
       data.stage.Fraw data.stage.Fraw_kills_I)
    data.stage.Fbar_kills_J
    (stageVerschiebungMap p hR hZ n data.stage.prev i x)
  change (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I).toFun i
      (stageVerschiebungMap p hR hZ n data.stage.prev i x) = _
  exact hcomp.trans (data.hFV i x)

theorem DegreeOneSuccessorData.frobenius_final_FdV
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n) (i : ℕ)
    (x : data.stage.prev.level.P i) :
    (algebraFrobeniusAt hR hZ n data.stage).toFun (i + 1)
      ((algebraFinalLevelAt hR hZ n data.stage).d
        (algebraFinalVAt hR hZ data.stage i x)) =
      data.stage.prev.level.d x := by
  let overline := stageOverlineLevel p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let q := finalQuotHom p overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  have hcomp := frobeniusFinalAlgebraCross_comp_mk
    (p := p) (S := S) overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
     (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
       data.stage.Fraw data.stage.Fraw_kills_I) data.stage.Fbar_kills_J
    ((stageOverlineLevel p hR hZ n data.stage.prev).d
      (stageVerschiebungMap p hR hZ n data.stage.prev i x))
  change (algebraFrobeniusAt hR hZ n data.stage).toFun (i + 1)
      (q.toFun (i + 1)
        ((stageOverlineLevel p hR hZ n data.stage.prev).d
          (stageVerschiebungMap p hR hZ n data.stage.prev i x))) = _
  rw [q.map_d]
  change Fbar.toFun (i + 1)
      ((stageOverlineLevel p hR hZ n data.stage.prev).d
        (stageVerschiebungMap p hR hZ n data.stage.prev i x)) = _
  exact hcomp.trans (data.hFdV i x)

theorem DegreeOneSuccessorData.projection_final
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n)
    {i j : ℕ} (x : data.stage.prev.level.P i)
    (y : (algebraFinalLevelAt hR hZ n data.stage).P j) :
    algebraFinalVAt hR hZ data.stage (j + i)
      (data.stage.prev.level.mul x
        ((algebraFrobeniusAt hR hZ n data.stage).toFun j y)) =
      (algebraFinalLevelAt hR hZ n data.stage).mul
        (algebraFinalVAt hR hZ data.stage i x) y := by
  let overline := stageOverlineLevel p hR hZ n data.stage.prev
  let raw := data.stage.prev.level
  let Vbar := stageVerschiebungMap p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let q := finalQuotHom p overline raw Vbar Fbar.toFun
  refine Quotient.inductionOn y ?_
  intro a
  change q.toFun (j + i)
      (Vbar (j + i) (raw.mul x (Fbar.toFun j a))) =
    (finalLevel p overline raw Vbar Fbar.toFun).mul
      (q.toFun i (Vbar i x)) (q.toFun j a)
  rw [← q.map_mul]
  have hij : i = j + i - j := by omega
  have hproj := projectionFormulaFinal_mk p (j + i) j (by omega)
    overline raw Vbar Fbar.toFun
    (cast (congrArg raw.P hij) x) a
  convert hproj using 1
  · congr 1
    have houter : j + i = j + (j + i - j) :=
      congrArg (fun t => j + t) hij
    have hmul :
        cast (congrArg raw.P houter.symm)
          (raw.mul (cast (congrArg raw.P hij) x) (Fbar.toFun j a)) =
          raw.mul x (Fbar.toFun j a) := by
      have hmgen : ∀ {m n : ℕ} (h : m = n) (z : raw.P m),
          cast (congrArg raw.P (congrArg (fun t => j + t) h))
              (raw.mul z (Fbar.toFun j a)) =
            raw.mul (cast (congrArg raw.P h) z) (Fbar.toFun j a) := by
        intro m n h z
        cases h
        rfl
      have hm := hmgen hij x
      rw [← hm, cast_cast]
      rfl
    have htransport : ∀ {m n : ℕ} (h : m = n)
        (z : raw.P m),
        cast (congrArg overline.P h) (Vbar m z) =
          Vbar n (cast (congrArg raw.P h) z) := by
      intro m n h z
      cases h
      rfl
    rw [← hmul]
    exact (htransport houter.symm
      (raw.mul (cast (congrArg raw.P hij) x) (Fbar.toFun j a))).symm
  · change q.toFun (j + i) (overline.mul (Vbar i x) a) =
      q.toFun (j + i)
        (cast (congrArg (fun z => overline.P z)
          (by omega))
          (overline.mul
            (Vbar (j + i - j) (cast (congrArg raw.P hij) x)) a))
    congr 1
    have houter : j + i = j + (j + i - j) :=
      congrArg (fun t => j + t) hij
    have hmgen : ∀ {m n : ℕ} (h : m = n) (z : overline.P m),
        cast (congrArg overline.P (congrArg (fun t => j + t) h))
            (overline.mul z a) =
          overline.mul (cast (congrArg overline.P h) z) a := by
      intro m n h z
      cases h
      rfl
    have htransport' : ∀ {m n : ℕ} (h : m = n)
        (z : raw.P m),
        cast (congrArg overline.P h) (Vbar m z) =
          Vbar n (cast (congrArg raw.P h) z) := by
      intro m n h z
      cases h
      rfl
    have hv := htransport' hij x
    have hm := hmgen hij (Vbar i x)
    calc
      _ = cast (congrArg overline.P houter.symm)
          (cast (congrArg overline.P houter)
            (overline.mul (Vbar i x) a)) := by
            rw [cast_cast]
            rfl
      _ = cast (congrArg overline.P houter.symm)
          (overline.mul (cast (congrArg overline.P hij) (Vbar i x)) a) := by
            rw [hm]
      _ = cast (congrArg overline.P houter.symm)
          (overline.mul (Vbar (j + i - j)
            (cast (congrArg raw.P hij) x)) a) := by
            rw [hv]

/- A quotient-level induction extension.  This is the finite-stage object
   produced by one genuine I/J construction; it deliberately contains no
   infinite FVProComplex fields. -/
structure DegreeOneInductiveExtension
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n) where
  V : ∀ i, data.stage.prev.level.P i →
    (algebraFinalLevelAt hR hZ n data.stage).P i
  F : LevelDGA.FrobeniusCrossAlgebraMap
    (algebraFinalLevelAt hR hZ n data.stage) data.stage.prev.level
  V_add : ∀ i (x y : data.stage.prev.level.P i),
    V i (x + y) = V i x + V i y
  FV : ∀ i (x : data.stage.prev.level.P i),
    F.toFun i (V i x) = (p : TruncatedWittVector p n S) • x
  FdV : ∀ i (x : data.stage.prev.level.P i),
    F.toFun (i + 1)
      ((algebraFinalLevelAt hR hZ n data.stage).d (V i x)) =
      data.stage.prev.level.d x
  proj : ∀ {i j : ℕ} (x : data.stage.prev.level.P i)
      (y : (algebraFinalLevelAt hR hZ n data.stage).P j),
    V (j + i)
      (data.stage.prev.level.mul x (F.toFun j y)) =
      (algebraFinalLevelAt hR hZ n data.stage).mul (V i x) y

noncomputable def DegreeOneInductiveExtension.ofSuccessor
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n) :
    DegreeOneInductiveExtension hR hZ data where
  V := algebraFinalVAt hR hZ data.stage
  F := algebraFrobeniusAt hR hZ n data.stage
  V_add := by
    intro i x y
    unfold algebraFinalVAt verschiebungFinal
    rw [stageVerschiebungMap_add]
    exact (finalQuotHom p (stageOverlineLevel p hR hZ n data.stage.prev)
      data.stage.prev.level (stageVerschiebungMap p hR hZ n data.stage.prev)
      (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
        data.stage.Fraw data.stage.Fraw_kills_I).toFun).map_add _ _
  FV := by
    intro i x
    exact data.frobenius_final_FV hR hZ i x
  FdV := by
    intro i x
    exact data.frobenius_final_FdV hR hZ i x
  proj := by
    intro i j x y
    exact data.projection_final hR hZ x y

theorem algebraFinalVAt_add
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : PreM8AlgebraStageData hR hZ n) (i : ℕ)
    (x y : data.prev.level.P i) :
    algebraFinalVAt hR hZ data i (x + y) =
      algebraFinalVAt hR hZ data i x + algebraFinalVAt hR hZ data i y := by
  unfold algebraFinalVAt verschiebungFinal
  rw [stageVerschiebungMap_add]
  exact (finalQuotHom p (stageOverlineLevel p hR hZ n data.prev)
    data.prev.level (stageVerschiebungMap p hR hZ n data.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.prev data.Fraw
      data.Fraw_kills_I).toFun).map_add _ _

noncomputable def recursiveDegreeOneSuccessorData
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    : (n : ℕ) → DegreeOneSuccessorData hR hZ n
  | 0 =>
      DegreeOneSuccessorData.mkAuto hR hZ
        (basePreviousLevelFactorData hR hZ)
        (frobeniusDegreeOneData' hR hZ 0)
  | n + 1 =>
      DegreeOneSuccessorData.mkAuto hR hZ
        (nextPreviousLevelFactorData_fullyAuto hR hZ
          (recursivePreviousLevelFactorData hR hZ n)
          (frobeniusDegreeOneData' hR hZ n))
        (frobeniusDegreeOneData' hR hZ (n + 1))

/- The recursive successor data now yields a genuine single-step inductive
   extension at every finite Witt level.  Keeping this package separate from
   the eventual pro-complex is intentional: the latter still needs coherent
   restriction descent, while these local quotient-level operations are
   already fully proved. -/
noncomputable def recursiveDegreeOneInductiveExtension
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    DegreeOneInductiveExtension hR hZ
      (recursiveDegreeOneSuccessorData hR hZ n) :=
  DegreeOneInductiveExtension.ofSuccessor hR hZ
    (recursiveDegreeOneSuccessorData hR hZ n)

theorem recursiveDegreeOneSuccessorData_prev
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev =
      recursivePreviousLevelFactorData hR hZ (n + 1) := by
  rfl

theorem recursiveDegreeOneSuccessorData_stage_prev
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) :
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev =
      (recursiveDegreeOneSuccessorData hR hZ n).prev.toPreviousLevelData :=
  (recursiveDegreeOneSuccessorData hR hZ n).stage_prev_eq

theorem DegreeOneSuccessorData.stage_prev_level_eq
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : DegreeOneSuccessorData hR hZ n) :
    data.stage.prev.level = data.prev.level := by
  rw [data.stage_prev_eq]
  rfl

noncomputable def restrictRawExpr
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n i : ℕ} : RawFormExpr p R S (n + 1) i → RawFormExpr p R S n i
  | .zero => .zero
  | .add a b => .add (restrictRawExpr hR hZ a) (restrictRawExpr hR hZ b)
  | .neg a => .neg (restrictRawExpr hR hZ a)
  | .smul c a => .smul (truncSHom p n c) (restrictRawExpr hR hZ a)
  | .coeff c => .coeff (truncSHom p n c)
  | .gen e => .gen (fun j => truncSHom p n (e j))

theorem rawRestrictionCross_frobenius_zero_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (φNext : FrobeniusDegreeOneData p hR hZ (n + 1))
    (φPrev : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 2)).P 0) :
    (rawRestrictionCross p hR hZ n).toFun 0
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).toFun 0 x) =
      (rawFrobeniusAlgebraCross p hR hZ n φPrev).toFun 0
        ((rawRestrictionCross p hR hZ (n + 1)).toFun 0 x) := by
  change TruncatedWittVector p (n + 2) S at x
  change truncSHom p n
      (TruncatedWittVector.truncFrobenius (n + 1) x) =
    TruncatedWittVector.truncFrobenius n (truncSHom p (n + 1) x)
  change TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
      (Nat.le_succ n) (TruncatedWittVector.truncFrobenius (n + 1) x) =
    TruncatedWittVector.truncFrobenius n
      (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
        (Nat.le_succ (n + 1)) x)
  unfold TruncatedWittVector.truncFrobenius
  rw [TruncatedWittVector.truncate_wittVector_truncate]
  have hout :
      (TruncatedWittVector.truncate (p := p) (n := n + 1) (m := n + 2)
        (Nat.le_succ (n + 1)) x).out = WittVector.init (n + 1) x.out := by
    rw [truncate_out]
    change (WittVector.truncateFun (n + 1) x.out).out =
      WittVector.init (n + 1) x.out
    exact WittVector.out_truncateFun (n := n + 1) x.out
  rw [hout]
  exact (DRWWittVector.frobenius_init_truncate (p := p) (R := S) n x.out).symm

theorem rawRestrictionCross_evalRaw
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n i : ℕ} (e : RawFormExpr p R S (n + 1) i) :
    (rawRestrictionCross p hR hZ n).toFun i
        (evalRawLevel p hR hZ (n + 1) i e) =
      evalRawLevel p hR hZ n i (restrictRawExpr hR hZ e) := by
  induction e with
  | zero =>
      simpa only [evalRawLevel_zero, restrictRawExpr] using
        (rawRestrictionCross p hR hZ n).map_zero
  | add a b iha ihb =>
      rw [restrictRawExpr, evalRawLevel_add, evalRawLevel_add,
        (rawRestrictionCross p hR hZ n).map_add, iha, ihb]
  | neg a iha =>
      rw [restrictRawExpr, evalRawLevel_neg, evalRawLevel_neg,
        (rawRestrictionCross p hR hZ n).map_neg, iha]
  | smul c a iha =>
      rw [restrictRawExpr, evalRawLevel_smul, evalRawLevel_smul,
        (rawRestrictionCross p hR hZ n).map_smul, iha]
      rfl
  | coeff c =>
      change truncSHom p n c = truncSHom p n c
      rfl
  | @gen k e =>
      letI : Algebra (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S) :=
        truncatedWittAlg p hR hZ (n + 1)
      letI : Algebra (TruncatedWittVector p n R)
          (TruncatedWittVector p n S) :=
        truncatedWittAlg p hR hZ n
      unfold restrictRawExpr evalRawLevel
      change restrictionTransport p hR hZ n k
          (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
            (fun j => universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (n + 1) hZ) (e j))) = _
      rw [restrictionTransport_ιMulti]
      congr 1
      funext j
      exact restrictionOne_d p hR hZ n (e j)

theorem truncVerschiebung_truncSHom
    {p : ℕ} [Fact p.Prime] {S : Type v} [CommRing S]
    {n : ℕ} (x : TruncatedWittVector p (n + 1) S) :
    truncSHom p (n + 1)
        (TruncatedWittVector.truncVerschiebung (n + 1) x) =
      TruncatedWittVector.truncVerschiebung n (truncSHom p n x) := by
  apply TruncatedWittVector.ext
  rintro ⟨j, hj⟩
  cases j with
  | zero =>
      simp [truncSHom, TruncatedWittVector.truncVerschiebung]
  | succ j =>
      simp [truncSHom, TruncatedWittVector.truncVerschiebung,
        WittVector.verschiebung_coeff_succ]
      let jj : Fin n := ⟨j, by omega⟩
      let jj' : Fin (n + 1) := Fin.castLE (Nat.le_succ n) jj
      have h := TruncatedWittVector.coeff_truncate
        (p := p) (R := S) (n := n) (m := n + 1)
        (hm := Nat.le_succ n) jj x
      calc
        x.out.coeff j = x.coeff jj' := x.coeff_out jj'
        _ = (TruncatedWittVector.truncate (Nat.le_succ n) x).coeff jj := h.symm
        _ = (TruncatedWittVector.truncate (Nat.le_succ n) x).out.coeff j := by
          exact ((TruncatedWittVector.truncate (Nat.le_succ n) x).coeff_out jj).symm

theorem restrictRawExpr_Vexpr
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n i : ℕ} (e : RawFormExpr p R S (n + 1) i) :
    restrictRawExpr hR hZ (Vexpr p i e) =
      Vexpr p i (restrictRawExpr hR hZ e) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  have hacc : ∀ (i : ℕ) (e : RawFormExpr p R S (n + 1) i)
      (c : TruncatedWittVector p (n + 1) S),
      restrictRawExpr hR hZ (VexprAcc p i c e) =
        VexprAcc p i (truncSHom p n c)
          (restrictRawExpr hR hZ e) := by
    intro i e
    induction e with
    | zero => intro c; rfl
    | add a b iha ihb =>
        intro c
        change (restrictRawExpr hR hZ (VexprAcc p _ c a)).add
            (restrictRawExpr hR hZ (VexprAcc p _ c b)) =
          (VexprAcc p _ (truncSHom p n c) (restrictRawExpr hR hZ a)).add
            (VexprAcc p _ (truncSHom p n c) (restrictRawExpr hR hZ b))
        rw [iha c, ihb c]
    | neg a iha =>
        intro c
        change (restrictRawExpr hR hZ (VexprAcc p _ c a)).neg =
          (VexprAcc p _ (truncSHom p n c) (restrictRawExpr hR hZ a)).neg
        rw [iha c]
    | smul d a iha =>
        intro c
        simpa [VexprAcc, restrictRawExpr, map_mul] using iha (c * d)
    | coeff b =>
        intro c
        simp only [VexprAcc, restrictRawExpr]
        congr 1
        simpa [map_mul] using
          (truncVerschiebung_truncSHom (p := p) (n := n) (c * b))
    | @gen k g =>
        intro c
        simp only [VexprAcc, restrictRawExpr]
        apply congrArg₂ RawFormExpr.smul
        · exact truncVerschiebung_truncSHom (p := p) (n := n) c
        · apply congrArg RawFormExpr.gen
          funext j
          exact truncVerschiebung_truncSHom (p := p) (n := n) (g j)
  simpa [Vexpr] using hacc i e
    (1 : TruncatedWittVector p (n + 1) S)

theorem rawRestrictionCross_Vexpr
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n i : ℕ} (e : RawFormExpr p R S (n + 1) i) :
    (rawRestrictionCross p hR hZ (n + 1)).toFun i
        (evalRawLevel p hR hZ (n + 2) i (Vexpr p i e)) =
      evalRawLevel p hR hZ (n + 1) i
        (Vexpr p i (restrictRawExpr hR hZ e)) := by
  rw [rawRestrictionCross_evalRaw, restrictRawExpr_Vexpr]

theorem rawRestriction_maps_stageVerschiebungIdeal_of_generators
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (hgen : ∀ k (e : RawFormExpr p R S (n + 1) k),
      next.eval k e = 0 →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k
          (evalRaw p hR hZ (n + 2) k (Vexpr p k e)) ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k) :
    ∀ {k : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ (stageVerschiebungIdeal p hR hZ (n + 1) next).carrier k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k := by
  have hseeds : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) next k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨e, rfl⟩
        exact hgen k e.val e.property
    | zero =>
        rw [(rawRestrictionCross p hR hZ (n + 1)).map_zero]
        exact (stageVerschiebungIdeal p hR hZ n prev).carrier k |>.zero_mem
    | add x y _ _ hx hy =>
        rw [(rawRestrictionCross p hR hZ (n + 1)).map_add]
        exact (stageVerschiebungIdeal p hR hZ n prev).carrier k |>.add_mem hx hy
    | smul c x _ hx =>
        rw [(rawRestrictionCross p hR hZ (n + 1)).map_smul]
        exact (stageVerschiebungIdeal p hR hZ n prev).carrier k
          |>.smul_mem _ hx
  intro k x hx
  exact rawRestriction_maps_stageVerschiebungIdeal p hR hZ next prev hseeds x hx

theorem rawRestriction_generator_mem_of_eval_compat
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hcompat : ∀ k (e : RawFormExpr p R S (n + 1) k),
      prev.eval k (restrictRawExpr hR hZ e) = r.toFun k (next.eval k e))
    (k : ℕ) (e : RawFormExpr p R S (n + 1) k)
    (he : next.eval k e = 0) :
    (rawRestrictionCross p hR hZ (n + 1)).toFun k
        (evalRawLevel p hR hZ (n + 2) k (Vexpr p k e)) ∈
      (stageVerschiebungIdeal p hR hZ n prev).carrier k := by
  have hzero : prev.eval k (restrictRawExpr hR hZ e) = 0 := by
    rw [hcompat, he, r.map_zero]
  rw [rawRestrictionCross_Vexpr]
  exact stageVerschiebungSeeds_mem p hR hZ n k prev
    (restrictRawExpr hR hZ e) hzero

theorem rawRestriction_maps_stageVerschiebungIdeal_of_eval_compat
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hcompat : ∀ k (e : RawFormExpr p R S (n + 1) k),
      prev.eval k (restrictRawExpr hR hZ e) = r.toFun k (next.eval k e)) :
    ∀ {k : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ (stageVerschiebungIdeal p hR hZ (n + 1) next).carrier k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n prev).carrier k := by
  apply rawRestriction_maps_stageVerschiebungIdeal_of_generators
    hR hZ next prev
  intro k e he
  exact rawRestriction_generator_mem_of_eval_compat hR hZ next prev r
    hcompat k e he

theorem previousLevel_eval_restriction_compat_of_factor
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelFactorData p hR hZ (n + 1))
    (prev : PreviousLevelFactorData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.factor.toFun i x) =
        prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (i : ℕ) (e : RawFormExpr p R S (n + 1) i) :
    prev.toPreviousLevelData.eval i (restrictRawExpr hR hZ e) =
      r.toFun i (next.toPreviousLevelData.eval i e) := by
  change prev.factor.toFun i
      (evalRawLevel p hR hZ n i (restrictRawExpr hR hZ e)) =
    r.toFun i (next.factor.toFun i
      (evalRawLevel p hR hZ (n + 1) i e))
  rw [← rawRestrictionCross_evalRaw hR hZ e]
  exact (hfactor i (evalRawLevel p hR hZ (n + 1) i e)).symm

theorem rawRestriction_maps_stageVerschiebungIdeal_of_factor_square
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelFactorData p hR hZ (n + 1))
    (prev : PreviousLevelFactorData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.factor.toFun i x) =
        prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x)) :
    ∀ {k : ℕ} (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ (stageVerschiebungIdeal p hR hZ (n + 1)
        next.toPreviousLevelData).carrier k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
          (stageVerschiebungIdeal p hR hZ n
            prev.toPreviousLevelData).carrier k := by
  apply rawRestriction_maps_stageVerschiebungIdeal_of_eval_compat
    hR hZ next.toPreviousLevelData prev.toPreviousLevelData r
  intro i e
  exact previousLevel_eval_restriction_compat_of_factor hR hZ next prev r
    hfactor i e

theorem rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelFactorData p hR hZ (n + 1))
    (prev : PreviousLevelFactorData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.factor.toFun i x) =
        prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x)) :
    ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1)
        next.toPreviousLevelData k →
      (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
        (stageVerschiebungIdeal p hR hZ n
          prev.toPreviousLevelData).carrier k := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      have he : prev.toPreviousLevelData.eval k
          (restrictRawExpr hR hZ e.val) = 0 := by
        rw [previousLevel_eval_restriction_compat_of_factor
          hR hZ next prev r hfactor k e.val]
        rw [e.property]
        exact r.map_zero
      change (rawRestrictionCross p hR hZ (n + 1)).toFun k
        (evalRawLevel p hR hZ (n + 2) k (Vexpr p k e.val)) ∈
        (stageVerschiebungIdeal p hR hZ n
          prev.toPreviousLevelData).carrier k
      rw [rawRestrictionCross_Vexpr]
      exact stageVerschiebungSeeds_mem p hR hZ n k
        prev.toPreviousLevelData (restrictRawExpr hR hZ e.val) he
  | zero =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_zero]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.toPreviousLevelData).carrier k |>.zero_mem
  | add x y _ _ hx hy =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_add]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.toPreviousLevelData).carrier k |>.add_mem hx hy
  | smul c x _ hx =>
      rw [(rawRestrictionCross p hR hZ (n + 1)).map_smul]
      exact (stageVerschiebungIdeal p hR hZ n
        prev.toPreviousLevelData).carrier k |>.smul_mem _ hx

theorem stageVerschiebungRestriction_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelFactorData p hR hZ (n + 1))
    (prev : PreviousLevelFactorData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.factor.toFun i x) =
        prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (i : ℕ) (x : next.level.P i) :
    (stageOverlineRestriction p hR hZ
      next.toPreviousLevelData prev.toPreviousLevelData
      (rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
        hR hZ next prev r hfactor)).toFun i
      (stageVerschiebungMap p hR hZ (n + 1)
        next.toPreviousLevelData i x) =
      stageVerschiebungMap p hR hZ n prev.toPreviousLevelData i
        (r.toFun i x) := by
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next prev r hfactor
  let rOver := stageOverlineRestriction p hR hZ
    next.toPreviousLevelData prev.toPreviousLevelData hI
  let e := stageChooseExpr p hR hZ (n + 1) i
    next.toPreviousLevelData x
  have he : next.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ (n + 1) i
      next.toPreviousLevelData x
  have hres : prev.toPreviousLevelData.eval i
      (restrictRawExpr hR hZ e) = r.toFun i x := by
    rw [previousLevel_eval_restriction_compat_of_factor hR hZ
      next prev r hfactor i e, he]
  rw [stageVerschiebungMap_eq p hR hZ (n + 1) i
    next.toPreviousLevelData e x he]
  unfold stageVgenClass
  change (stageOverlineQuotHom p hR hZ n
      prev.toPreviousLevelData).toFun i
    ((rawRestrictionCross p hR hZ (n + 1)).toFun i
      (evalRawLevel p hR hZ (n + 2) i (Vexpr p i e))) = _
  rw [rawRestrictionCross_Vexpr]
  rw [stageVerschiebungMap_eq p hR hZ n i
    prev.toPreviousLevelData (restrictRawExpr hR hZ e)
    (r.toFun i x) hres]
  rfl

theorem stageFrobeniusOverlineRestriction_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : PreviousLevelData p hR hZ (n + 1))
    (prev : PreviousLevelData p hR hZ n)
    (r : LevelDGA.CrossLevelHom next.level prev.level)
    (hI : ∀ k (x : (rawPDLevel p hR hZ (n + 2)).P k),
      x ∈ stageVerschiebungSeeds p hR hZ (n + 1) next k →
        (rawRestrictionCross p hR hZ (n + 1)).toFun k x ∈
           (stageVerschiebungIdeal p hR hZ n prev).carrier k)
    (Fnext : ∀ i, (rawPDLevel p hR hZ (n + 2)).P i → next.level.P i)
    (Fprev : ∀ i, (rawPDLevel p hR hZ (n + 1)).P i → prev.level.P i)
    (hF : ∀ i (x : (rawPDLevel p hR hZ (n + 2)).P i),
      r.toFun i (Fnext i x) =
        Fprev i ((rawRestrictionCross p hR hZ (n + 1)).toFun i x))
    (hFsubNext : ∀ i (a b : (rawPDLevel p hR hZ (n + 2)).P i),
      Fnext i (a - b) = Fnext i a - Fnext i b)
    (hFsubPrev : ∀ i (a b : (rawPDLevel p hR hZ (n + 1)).P i),
      Fprev i (a - b) = Fprev i a - Fprev i b)
    (hINext : StageFrobeniusKillsVerschiebungIdeal p hR hZ (n + 1)
      next Fnext)
    (hIPrev : StageFrobeniusKillsVerschiebungIdeal p hR hZ n prev Fprev)
    (i : ℕ) (x : (stageOverlineLevel p hR hZ (n + 1) next).P i) :
    r.toFun i
      (stageFrobeniusOverline p hR hZ (n + 1) i next Fnext
        hFsubNext hINext x) =
      stageFrobeniusOverline p hR hZ n i prev Fprev hFsubPrev hIPrev
        ((stageOverlineRestriction p hR hZ next prev hI).toFun i x) := by
  refine Quotient.inductionOn x ?_
  intro a
  change r.toFun i (Fnext i a) =
    stageFrobeniusOverline p hR hZ n i prev Fprev hFsubPrev hIPrev
      ((stageOverlineRestriction p hR hZ next prev hI).toFun i
        ((stageOverlineQuotHom p hR hZ (n + 1) next).toFun i a))
  rw [stageOverlineRestriction_comp_mk p hR hZ next prev hI]
  rw [stageFrobeniusOverline_comp_mk]
  exact hF i a

theorem crossLevel_map_cast
    {p : ℕ} [Fact p.Prime]
    {S : Type v} [CommRing S] {n : ℕ}
    {C : LevelDGA p S (n + 1)} {D : LevelDGA p S n}
    (f : LevelDGA.CrossLevelHom C D) {a b : ℕ} (h : a = b)
    (x : C.P a) :
    f.toFun b (cast (congrArg C.P h) x) =
      cast (congrArg D.P h) (f.toFun a x) := by
  cases h
  rfl

theorem crossLevel_maps_projection_seed_of_intertwining
    {p : ℕ} [Fact p.Prime]
    {S : Type v} [CommRing S] {n : ℕ}
    {C : LevelDGA p S (n + 2)} {D : LevelDGA p S (n + 1)}
    {rawC : LevelDGA p S (n + 1)} {rawD : LevelDGA p S n}
    (VC : ∀ i, rawC.P i → C.P i)
    (FC : ∀ i, C.P i → rawC.P i)
    (VD : ∀ i, rawD.P i → D.P i)
    (FD : ∀ i, D.P i → rawD.P i)
    (r : LevelDGA.CrossLevelHom C D)
    (rRaw : LevelDGA.CrossLevelHom rawC rawD)
    (hV : ∀ i (x : rawC.P i),
      r.toFun i (VC i x) = VD i (rRaw.toFun i x))
    (hF : ∀ i (x : C.P i),
      rRaw.toFun i (FC i x) = FD i (r.toFun i x)) :
    ∀ k (x : C.P k),
      x ∈ projRelSeeds p C rawC VC FC k →
        r.toFun k x ∈ (projectionFormulaIdeal p D rawD VD FD).carrier k := by
  intro k x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, ω, η, rfl⟩
      apply LevelDGA.mem_fromSeeds_of_mem D
        (projRelSeeds p D rawD VD FD) k
      refine Submodule.subset_span ?_
      refine ⟨j, hj, rRaw.toFun (k - j) ω, r.toFun j η, ?_⟩
      have hNat : j + (k - j) = k := by
        exact (Nat.add_comm j (k - j)).trans (Nat.sub_add_cancel hj)
      rw [r.map_sub]
      rw [crossLevel_map_cast, crossLevel_map_cast]
      rw [r.map_mul]
      rw [hV, rRaw.map_mul, hF, hV]
      all_goals exact hNat
  | zero =>
      rw [r.map_zero]
      exact (projectionFormulaIdeal p D rawD VD FD).carrier k |>.zero_mem
  | add x y _ _ hx hy =>
      rw [r.map_add]
      exact (projectionFormulaIdeal p D rawD VD FD).carrier k |>.add_mem hx hy
  | smul c x _ hx =>
      rw [r.map_smul]
      exact (projectionFormulaIdeal p D rawD VD FD).carrier k
        |>.smul_mem _ hx

theorem crossLevelHom_cast_toFun
    {p : ℕ} [Fact p.Prime]
    {S : Type v} [CommRing S] {n : ℕ}
    {C C' : LevelDGA p S (n + 1)} {D D' : LevelDGA p S n}
    (hC : C' = C) (hD : D' = D)
  (r : LevelDGA.CrossLevelHom C D)
  (i : ℕ) (x : C'.P i) :
      (cast (congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D)
        hC.symm hD.symm) r).toFun i x =
        cast (congrArg (fun q => q.P i) hD.symm)
          (r.toFun i (cast (congrArg (fun q => q.P i) hC) x)) := by
  let rr : LevelDGA.CrossLevelHom C' D' := cast (by rw [← hC, ← hD]) r
  change rr.toFun i x = _
  cases hC
  cases hD
  rfl

noncomputable def degreeOneFinalRestriction
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hJseed : ∀ k (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P k),
      x ∈ projRelSeeds p
        (stageOverlineLevel p hR hZ (n + 1)
          next.stage.prev)
        next.stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1)
          next.stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ
          next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun k →
      (stageOverlineRestriction p hR hZ
        next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun k x ∈
        (projectionFormulaIdeal p
          (stageOverlineLevel p hR hZ n prev.stage.prev)
          prev.stage.prev.level
          (stageVerschiebungMap p hR hZ n
            prev.stage.prev)
          (stageFrobeniusAlgebraOverline p hR hZ
            prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun).carrier k) :
    LevelDGA.CrossLevelHom
      (algebraFinalLevelAt hR hZ (n + 1) next.stage)
      (algebraFinalLevelAt hR hZ n prev.stage) := by
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let rOver := stageOverlineRestriction p hR hZ
    next.stage.prev prev.stage.prev
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hI)
  exact finalRestriction (p := p)
    (stageVerschiebungMap p hR hZ (n + 1)
      next.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n prev.stage.prev)
    
    (stageFrobeniusAlgebraOverline p hR hZ
      prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun
    rOver hJseed

noncomputable def degreeOneFinalRestriction_of_intertwining
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hV : ∀ i (x : next.stage.prev.level.P i),
      (stageOverlineRestriction p hR hZ
        next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun i
        (stageVerschiebungMap p hR hZ (n + 1)
          next.stage.prev i x) =
       stageVerschiebungMap p hR hZ n prev.stage.prev i
         (cast (congrArg (fun q => q.P i)
           (prev.stage_prev_level_eq hR hZ).symm)
           (r.toFun i
             (cast (congrArg (fun q => q.P i)
               (next.stage_prev_level_eq hR hZ)) x))))
    (hF : ∀ i (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P i),
       r.toFun i
         (cast (congrArg (fun q => q.P i)
           (next.stage_prev_level_eq hR hZ))
          ((stageFrobeniusAlgebraOverline p hR hZ
            next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x)) =
       cast (congrArg (fun q => q.P i)
         (prev.stage_prev_level_eq hR hZ))
        ((stageFrobeniusAlgebraOverline p hR hZ
          prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun i
          ((stageOverlineRestriction p hR hZ
            next.stage.prev prev.stage.prev
            (by
              simpa [next.stage_prev_eq, prev.stage_prev_eq] using
              rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
                hR hZ next.prev prev.prev r hfactor)).toFun i x))) :
    LevelDGA.CrossLevelHom
      (algebraFinalLevelAt hR hZ (n + 1) next.stage)
      (algebraFinalLevelAt hR hZ n prev.stage) := by
  apply degreeOneFinalRestriction hR hZ next prev r hfactor
  intro k x hx
  let rOver := stageOverlineRestriction p hR hZ
    next.stage.prev prev.stage.prev
    (by
      simpa [next.stage_prev_eq, prev.stage_prev_eq] using
        rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
          hR hZ next.prev prev.prev r hfactor)
  have hC : next.stage.prev.level = next.prev.level := by
    simp [next.stage_prev_eq, prev.stage_prev_eq,
      PreviousLevelFactorData.toPreviousLevelData,
      previousLevelDataOfFactor]
  have hD : prev.stage.prev.level = prev.prev.level := by
    simp [next.stage_prev_eq, prev.stage_prev_eq,
      PreviousLevelFactorData.toPreviousLevelData,
      previousLevelDataOfFactor]
  have hCD : LevelDGA.CrossLevelHom next.prev.level prev.prev.level =
      LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    congrArg₂ (fun C D => LevelDGA.CrossLevelHom C D) hC.symm hD.symm
  let rRaw : LevelDGA.CrossLevelHom next.stage.prev.level prev.stage.prev.level :=
    cast hCD r
  have hrRaw : ∀ i (x : next.stage.prev.level.P i),
      rRaw.toFun i x =
        cast (congrArg (fun q => q.level.P i) prev.stage_prev_eq.symm)
          (r.toFun i
            (cast (congrArg (fun q => q.level.P i) next.stage_prev_eq) x)) := by
    intro i x
    exact crossLevelHom_cast_toFun hC hD r i x
  have hseed := crossLevel_maps_projection_seed_of_intertwining
    (stageVerschiebungMap p hR hZ (n + 1)
      next.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n
      prev.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun
    rOver rRaw (by
      intro i x
      rw [hrRaw]
      convert hV i x using 1 <;> rfl)
      (by
        intro i x
        rw [hrRaw]
        have hF' := congrArg
          (fun y : prev.prev.level.P i =>
            cast (congrArg (fun q => q.P i)
              (prev.stage_prev_level_eq hR hZ).symm) y) (hF i x)
        dsimp [rOver]
        convert hF' using 1 <;> try rfl
        rw [cast_cast]
        rfl)
  dsimp [rOver] at hseed
  exact hseed k x hx

noncomputable def degreeOneFinalRestriction_of_F_intertwining
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
     (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
       r.toFun i (next.prev.factor.toFun i x) =
         prev.prev.factor.toFun i
           ((rawRestrictionCross p hR hZ n).toFun i x))
     (hV : ∀ i (x : next.stage.prev.level.P i),
       (stageOverlineRestriction p hR hZ
         next.stage.prev prev.stage.prev
         (by
           simpa [next.stage_prev_eq, prev.stage_prev_eq] using
             rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
               hR hZ next.prev prev.prev r hfactor)).toFun i
         (stageVerschiebungMap p hR hZ (n + 1)
           next.stage.prev i x) =
       stageVerschiebungMap p hR hZ n prev.stage.prev i
         (cast (congrArg (fun q => q.P i)
           (prev.stage_prev_level_eq hR hZ).symm)
           (r.toFun i
             (cast (congrArg (fun q => q.P i)
               (next.stage_prev_level_eq hR hZ)) x))))
     (hF : ∀ i (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P i),
       r.toFun i
         (cast (congrArg (fun q => q.P i)
           (next.stage_prev_level_eq hR hZ))
          ((stageFrobeniusAlgebraOverline p hR hZ
            next.stage.prev next.stage.Fraw next.stage.Fraw_kills_I).toFun i x)) =
       cast (congrArg (fun q => q.P i)
         (prev.stage_prev_level_eq hR hZ))
        ((stageFrobeniusAlgebraOverline p hR hZ
          prev.stage.prev prev.stage.Fraw prev.stage.Fraw_kills_I).toFun i
          ((stageOverlineRestriction p hR hZ
            next.stage.prev prev.stage.prev
            (by
              simpa [next.stage_prev_eq, prev.stage_prev_eq] using
                rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
                  hR hZ next.prev prev.prev r hfactor)).toFun i x))) :
    LevelDGA.CrossLevelHom
      (algebraFinalLevelAt hR hZ (n + 1) next.stage)
      (algebraFinalLevelAt hR hZ n prev.stage) :=
  degreeOneFinalRestriction_of_intertwining hR hZ next prev r hfactor hV hF

theorem degreeOneFinalRestriction_comp_factor
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hJseed : ∀ k (x : (stageOverlineLevel p hR hZ (n + 1)
        next.stage.prev).P k),
      x ∈ projRelSeeds p
        (stageOverlineLevel p hR hZ (n + 1) next.stage.prev)
        next.stage.prev.level
        (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
        (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
          next.stage.Fraw next.stage.Fraw_kills_I).toFun k →
      (stageOverlineRestriction p hR hZ
        next.stage.prev prev.stage.prev
        (by
          simpa [next.stage_prev_eq, prev.stage_prev_eq] using
            rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
              hR hZ next.prev prev.prev r hfactor)).toFun k x ∈
        (projectionFormulaIdeal p
          (stageOverlineLevel p hR hZ n prev.stage.prev)
          prev.stage.prev.level
          (stageVerschiebungMap p hR hZ n prev.stage.prev)
          (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
            prev.stage.Fraw prev.stage.Fraw_kills_I).toFun).carrier k) :
    ∀ i (x : (rawPDLevel p hR hZ (n + 2)).P i),
      (degreeOneFinalRestriction hR hZ next prev r hfactor hJseed).toFun i
        ((algebraFinalQuotHom hR hZ (n + 1) next.stage).toFun i x) =
      (algebraFinalQuotHom hR hZ n prev.stage).toFun i
        ((rawRestrictionCross p hR hZ (n + 1)).toFun i x) := by
  intro i x
  let hI := rawRestriction_maps_stageVerschiebungSeeds_of_factor_square
    hR hZ next.prev prev.prev r hfactor
  let rOver := stageOverlineRestriction p hR hZ
    next.stage.prev prev.stage.prev
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hI)
  have h1 := finalRestriction_comp_mk
    (p := p)
    (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
      next.stage.Fraw next.stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n prev.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
      prev.stage.Fraw prev.stage.Fraw_kills_I).toFun
    rOver hJseed
      ((stageOverlineQuotHom p hR hZ (n + 1) next.stage.prev).toFun i x)
  have h2 := stageOverlineRestriction_comp_mk
    (p := p) (hR := hR) (hZ := hZ)
    next.stage.prev prev.stage.prev
    (by simpa [next.stage_prev_eq, prev.stage_prev_eq] using hI) x
  change (degreeOneFinalRestriction hR hZ next prev r hfactor hJseed).toFun i
      ((algebraFinalQuotHom hR hZ (n + 1) next.stage).toFun i x) = _
  change (finalRestriction p
    (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
      next.stage.Fraw next.stage.Fraw_kills_I).toFun
    (stageVerschiebungMap p hR hZ n prev.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ prev.stage.prev
      prev.stage.Fraw prev.stage.Fraw_kills_I).toFun
    rOver hJseed).toFun i
    ((finalQuotHom p (stageOverlineLevel p hR hZ (n + 1) next.stage.prev)
      next.stage.prev.level
      (stageVerschiebungMap p hR hZ (n + 1) next.stage.prev)
      (stageFrobeniusAlgebraOverline p hR hZ next.stage.prev
        next.stage.Fraw next.stage.Fraw_kills_I).toFun).toFun i
      ((stageOverlineQuotHom p hR hZ (n + 1) next.stage.prev).toFun i x)) = _
  rw [h1, h2]
  rfl

theorem nextPreviousLevelFactorData_factor_eq_composite
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ} (data : PreM8AlgebraStageData hR hZ n) (i : ℕ)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (nextPreviousLevelFactorData hR hZ data).factor.toFun i x =
      (algebraFinalQuotHom hR hZ n data).toFun i x := rfl

/- Exterior-power naturality is reduced to the degree-one square by the
   fixed-degree span of the exterior algebra.  This theorem is deliberately
   stated for an arbitrary degree-one square, so it can also be reused for
   other representatives of the degree-one Frobenius data. -/
theorem rawFrobeniusRestriction_naturality_of_degreeOne
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ}
    (φNext : FrobeniusDegreeOneData p hR hZ (n + 1))
    (φPrev : FrobeniusDegreeOneData p hR hZ n)
    (hφ : ∀ v,
      restrictionOne p hR hZ n (φNext.map v) =
        φPrev.map (restrictionOne p hR hZ (n + 1) v))
    (x : (rawPDLevel p hR hZ (n + 2)).P (q + 1)) :
    (rawRestrictionCross p hR hZ n).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).toFun (q + 1) x) =
      (rawFrobeniusAlgebraCross p hR hZ n φPrev).toFun (q + 1)
        ((rawRestrictionCross p hR hZ (n + 1)).toFun (q + 1) x) := by
  change restrictionTransport p hR hZ n q
      (frobeniusTransport p hR hZ (n + 1) q φNext.map x) =
    frobeniusTransport p hR hZ n q φPrev.map
      (restrictionTransport p hR hZ (n + 1) q x)
  let B := TruncatedWittVector p (n + 2) S
  let M := frobPDiff p hR hZ (n + 1 + 1)
  have htop : x ∈ (⊤ : Submodule B (⋀[B]^(q + 1) M)) := trivial
  rw [← exteriorPower.ιMulti_span (R := B) (n := q + 1) (M := M)] at htop
  refine Submodule.span_induction (p := fun y _ =>
    restrictionTransport p hR hZ n q
        (frobeniusTransport p hR hZ (n + 1) q φNext.map y) =
      frobeniusTransport p hR hZ n q φPrev.map
        (restrictionTransport p hR hZ (n + 1) q y)) ?_ ?_ ?_ ?_ htop
  · rintro y ⟨v, rfl⟩
    rw [frobeniusTransport_ιMulti, restrictionTransport_ιMulti,
      restrictionTransport_ιMulti, frobeniusTransport_ιMulti]
    congr 1
    funext j
    exact hφ (v j)
  · simp [frobeniusTransport_zero, restrictionTransport_zero]
  · intro y z _ _ hy hz
    rw [frobeniusTransport_add, restrictionTransport_add,
      restrictionTransport_add, frobeniusTransport_add, hy, hz]
  · intro c y _ hy
    rw [frobeniusTransport_smul p hR hZ (n + 1) q φNext.map c y,
      restrictionTransport_smul p hR hZ n q
        (TruncatedWittVector.truncFrobenius (n + 1) c),
      restrictionTransport_smul p hR hZ (n + 1) q c y,
      frobeniusTransport_smul p hR hZ n q φPrev.map
        (truncSHom p (n + 1) c)]
    have hc := rawRestrictionCross_frobenius_zero_naturality hR hZ φNext φPrev c
    change truncSHom p n (TruncatedWittVector.truncFrobenius (n + 1) c) =
      TruncatedWittVector.truncFrobenius n (truncSHom p (n + 1) c) at hc
    rw [hc, hy]

theorem recursiveRawFrobeniusRestriction_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hφ : ∀ v,
      restrictionOne p hR hZ n (next.φ.map v) =
        prev.φ.map (restrictionOne p hR hZ (n + 1) v))
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 2)).P i) :
    r.toFun i
        (next.prev.factor.toFun i
          ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun i x)) =
      prev.prev.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n prev.φ).toFun i
          ((rawRestrictionCross p hR hZ (n + 1)).toFun i x)) := by
  cases i with
  | zero =>
      rw [hfactor 0
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun 0 x)]
      rw [rawRestrictionCross_frobenius_zero_naturality hR hZ
        next.φ prev.φ x]
  | succ q =>
      rw [hfactor (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun (q + 1) x)]
      rw [rawFrobeniusRestriction_naturality_of_degreeOne hR hZ
        next.φ prev.φ hφ x]

/-- The raw Frobenius maps selected by the canonical truncated construction
are compatible with restriction in every positive degree. -/
theorem canonicalRawFrobeniusRestriction_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ}
    (x : (rawPDLevel p hR hZ (n + 2)).P (q + 1)) :
    (rawRestrictionCross p hR hZ n).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1)
          (frobeniusDegreeOneData' hR hZ (n + 1))).toFun (q + 1) x) =
      (rawFrobeniusAlgebraCross p hR hZ n
        (frobeniusDegreeOneData' hR hZ n)).toFun (q + 1)
        ((rawRestrictionCross p hR hZ (n + 1)).toFun (q + 1) x) := by
  apply rawFrobeniusRestriction_naturality_of_degreeOne hR hZ
    (frobeniusDegreeOneData' hR hZ (n + 1))
    (frobeniusDegreeOneData' hR hZ n)
  exact frobeniusDegreeOneData'_restriction p hR hZ n

/-
theorem rawFrobeniusRestriction_naturality_of_degreeOne
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ}
    (φNext : FrobeniusDegreeOneData p hR hZ (n + 1))
    (φPrev : FrobeniusDegreeOneData p hR hZ n)
    (hφ : ∀ v,
      restrictionOne p hR hZ n (φNext.map v) =
        φPrev.map (restrictionOne p hR hZ (n + 1) v))
    (x : (rawPDLevel p hR hZ (n + 2)).P (q + 1)) :
    (rawRestrictionCross p hR hZ n).toFun (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).toFun (q + 1) x) =
      (rawFrobeniusAlgebraCross p hR hZ n φPrev).toFun (q + 1)
        ((rawRestrictionCross p hR hZ (n + 1)).toFun (q + 1) x) := by
  apply Subtype.ext
  let U := @PDOmega (TruncatedWittVector p (n + 2) R)
    (TruncatedWittVector p (n + 2) S) _ _
    (truncatedWittAlg p hR hZ (n + 2))
    (truncVerschiebungIdeal (n + 2) hZ)
    (truncVerschiebungIdealPD (n + 2) hZ) (q + 1)
  let V : Type v := @PDDifferential (TruncatedWittVector p (n + 2) S) _
    (TruncatedWittVector p (n + 2) R) _
    (truncatedWittAlg p hR hZ (n + 2))
    (truncVerschiebungIdeal (n + 2) hZ)
    (truncVerschiebungIdealPD (n + 2) hZ)
  let M : Type v := ExteriorAlgebra (TruncatedWittVector p (n + 2) S) V
  let gen : Set M := Set.range (fun v : Fin (q + 1) → V =>
    ExteriorAlgebra.ιMulti (TruncatedWittVector p (n + 2) S) (q + 1) v)
  have hmem : (x.1 : ExteriorAlgebra (TruncatedWittVector p (n + 2) S) V) ∈
      Submodule.span (TruncatedWittVector p (n + 2) S)
        (Set.range (ExteriorAlgebra.ιMulti
          (R := TruncatedWittVector p (n + 2) S) (n := q + 1) (M := V))) := by
    have hfixed := ExteriorAlgebra.ιMulti_span_fixedDegree
      (R := TruncatedWittVector p (n + 2) S) (n := q + 1) (M := V)
    have hx : (x.1 : ExteriorAlgebra (TruncatedWittVector p (n + 2) S) V) ∈
        ⋀[TruncatedWittVector p (n + 2) S]^(q + 1) V := x.property
    exact hfixed.symm ▸ hx
  have hspan : (x.1 : M) ∈ Submodule.span (TruncatedWittVector p (n + 2) S) gen := by
    change (x.1 : ExteriorAlgebra (TruncatedWittVector p (n + 2) S) V) ∈
      Submodule.span (TruncatedWittVector p (n + 2) S)
        (Set.range (ExteriorAlgebra.ιMulti
          (R := TruncatedWittVector p (n + 2) S) (n := q + 1) (M := V)))
    exact hmem
  have hind : ∀ (z : M), ∀ hz : z ∈ Submodule.span (TruncatedWittVector p (n + 2) S) gen,
      (rawRestrictionCross p hR hZ n).toFun (q + 1)
          ((rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).toFun (q + 1)
            ⟨z, by
              rw [← ExteriorAlgebra.ιMulti_span_fixedDegree
                (R := TruncatedWittVector p (n + 2) S) (n := q + 1) (M := V)]
              exact hz⟩) =
        (rawFrobeniusAlgebraCross p hR hZ n φPrev).toFun (q + 1)
          ((rawRestrictionCross p hR hZ (n + 1)).toFun (q + 1)
            ⟨z, by
              rw [← ExteriorAlgebra.ιMulti_span_fixedDegree
                (R := TruncatedWittVector p (n + 2) S) (n := q + 1) (M := V)]
              exact hz⟩) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨v, rfl⟩
        rw [show (rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).toFun =
              frobeniusCross p hR hZ (n + 1) φNext by rfl]
        change frobeniusTransport p hR hZ (n + 1) q φNext.map
            (exteriorPower.ιMulti (TruncatedWittVector p (n + 2) S) (q + 1) v) = _
        rw [frobeniusTransport_ιMulti]
        change restrictionTransport p hR hZ n q
            (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
              (fun j => φNext.map (v j))) = _
        rw [restrictionTransport_ιMulti]
        change restrictionTransport p hR hZ (n + 1) q
            (exteriorPower.ιMulti (TruncatedWittVector p (n + 2) S) (q + 1) v) = _
        rw [restrictionTransport_ιMulti]
        rw [show (rawFrobeniusAlgebraCross p hR hZ n φPrev).toFun =
              frobeniusCross p hR hZ n φPrev by rfl]
        change frobeniusTransport p hR hZ n q φPrev.map
            (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
              (fun j => restrictionOne p hR hZ (n + 1) (v j))) = _
        rw [frobeniusTransport_ιMulti]
        congr 1
        funext j
        exact hφ (v j)
    | zero =>
        rw [(rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).map_zero,
          (rawRestrictionCross p hR hZ n).map_zero,
          (rawRestrictionCross p hR hZ (n + 1)).map_zero,
          (rawFrobeniusAlgebraCross p hR hZ n φPrev).map_zero]
    | add z₁ z₂ _ _ ih₁ ih₂ =>
        rw [(rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).map_add,
          (rawRestrictionCross p hR hZ n).map_add,
          (rawRestrictionCross p hR hZ (n + 1)).map_add,
          (rawFrobeniusAlgebraCross p hR hZ n φPrev).map_add]
        exact congrArg₂ (· + ·) ih₁ ih₂
    | smul c z _ ih =>
        rw [(rawFrobeniusAlgebraCross p hR hZ (n + 1) φNext).map_smul,
          (rawRestrictionCross p hR hZ n).map_smul,
          (rawRestrictionCross p hR hZ (n + 1)).map_smul,
          (rawFrobeniusAlgebraCross p hR hZ n φPrev).map_smul]
        exact ih
  exact hind (x.1 : M) hspan

theorem recursiveRawFrobeniusRestriction_naturality
    {p : ℕ} [Fact p.Prime]
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n : ℕ}
    (next : DegreeOneSuccessorData hR hZ (n + 1))
    (prev : DegreeOneSuccessorData hR hZ n)
    (r : LevelDGA.CrossLevelHom next.prev.level prev.prev.level)
    (hfactor : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      r.toFun i (next.prev.factor.toFun i x) =
        prev.prev.factor.toFun i
          ((rawRestrictionCross p hR hZ n).toFun i x))
    (hφ : ∀ v,
      restrictionOne p hR hZ n (next.φ.map v) =
        prev.φ.map (restrictionOne p hR hZ (n + 1) v))
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 2)).P i) :
    r.toFun i
        (next.prev.factor.toFun i
          ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun i x)) =
      prev.prev.factor.toFun i
        ((rawFrobeniusAlgebraCross p hR hZ n prev.φ).toFun i
          ((rawRestrictionCross p hR hZ (n + 1)).toFun i x)) := by
  cases i with
  | zero =>
      rw [hfactor 0
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun 0 x)]
      rw [rawRestrictionCross_frobenius_zero_naturality hR hZ
        next.φ prev.φ x]
  | succ q =>
      rw [hfactor (q + 1)
        ((rawFrobeniusAlgebraCross p hR hZ (n + 1) next.φ).toFun (q + 1) x)]
      rw [rawFrobeniusRestriction_naturality_of_degreeOne hR hZ
        next.φ prev.φ hφ x]

-/

end DRW
