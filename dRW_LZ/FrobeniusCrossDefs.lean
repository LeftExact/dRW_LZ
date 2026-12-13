import dRW_LZ.DividedPowers
import dRW_LZ.PDDeRham
import dRW_LZ.FVProComplex
import dRW_LZ.PDFunct
import dRW_LZ.FrobeniusPD
import dRW_LZ.ExteriorPowerFun
import dRW_LZ.CrossExterior
import dRW_LZ.LevelOne
import dRW_LZ.PDOmegaFVProComplex
import dRW_LZ.RestrictionLevelZero
import dRW_LZ.RawPDLevel

/-!
# Shared definitions for the Frobenius-cross on the truncated PD de Rham complex

Shared definitions for the `FrobeniusTrunc` / Restriction* / Theorem 5.6
tower.
-/

noncomputable section

open WittVector
open DRW.FrobeniusPD

namespace DRW

universe u

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

lemma truncOut_zero (n : ℕ) :
    (0 : TruncatedWittVector p (n + 1) S).out = (0 : WittVector p S) := by
  ext i
  simp [TruncatedWittVector.out]

lemma truncOut_one (n : ℕ) :
    (1 : TruncatedWittVector p (n + 1) S).out = (1 : WittVector p S) := by
  ext i
  simp only [TruncatedWittVector.out]
  by_cases h : i < n + 1
  · have hc : (1 : TruncatedWittVector p (n + 1) S).coeff ⟨i, h⟩ =
        (1 : WittVector p S).coeff i := by
      change (WittVector.truncateFun (n + 1) (1 : WittVector p S)).coeff ⟨i, h⟩ = (1 : WittVector p S).coeff i
      rw [WittVector.coeff_truncateFun]
    simp [h, hc]
  · simp [h]
    exact (WittVector.one_coeff_eq_of_pos p S i (by omega : 0 < i)).symm

noncomputable def truncFrobeniusRingHom (n : ℕ) :
    TruncatedWittVector p (n + 1) S →+* TruncatedWittVector p n S where
  toFun := TruncatedWittVector.truncFrobenius n
  map_one' := by
    unfold TruncatedWittVector.truncFrobenius
    rw [truncOut_one, map_one (WittVector.frobenius (p := p) (R := S)),
      map_one (WittVector.truncate (p := p) (n := n) (R := S))]
  map_mul' := truncFrobenius_mul p S n
  map_add' := truncFrobenius_add p S n
  map_zero' := by
    unfold TruncatedWittVector.truncFrobenius
    rw [truncOut_zero, map_zero (WittVector.frobenius (p := p) (R := S)),
      map_zero (WittVector.truncate (p := p) (n := n) (R := S))]

@[instance_reducible] noncomputable def frobAlgebra (n : ℕ) :
    Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) :=
  (truncFrobeniusRingHom p n).toAlgebra

noncomputable abbrev frobOmega (n i : ℕ) : Type u :=
  @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
    (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
    (truncVerschiebungIdealPD n hZ) i

noncomputable abbrev frobD (n i : ℕ) : frobOmega p hR hZ n i → frobOmega p hR hZ n (i + 1) :=
  @pdDeRhamDifferential (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
    (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
    (truncVerschiebungIdealPD n hZ) i

noncomputable abbrev frobUD (n : ℕ) (b : TruncatedWittVector p n S) :
    frobPDiff p hR hZ n :=
  @universalPDDerivation (TruncatedWittVector p n S) _
    (TruncatedWittVector p n R) _ (truncatedWittAlg p hR hZ n)
    (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) b

@[instance_reducible] noncomputable def frobModuleInst
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := by
  letI : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  exact Module.compHom _ (algebraMap (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S))

theorem frobTowerInst
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : by
      letI : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
      exact IsScalarTower (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S)
        (frobPDiff p hR hZ n) := by
  let : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  exact IsScalarTower.of_compHom (TruncatedWittVector p (n + 1) S)
    (TruncatedWittVector p n S) (frobPDiff p hR hZ n)

noncomputable abbrev frobeniusDegreeOneMapType
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) : Type u :=
  letI : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  frobPDiff p hR hZ (n + 1) →ₗ[TruncatedWittVector p (n + 1) S] frobPDiff p hR hZ n

def frobeniusContract
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n) : Prop := by
  letI : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  exact (∀ ξ : TruncatedWittVector p n S,
      φ (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (TruncatedWittVector.truncVerschiebung n ξ)) =
        @universalPDDerivation (TruncatedWittVector p n S) _
          (TruncatedWittVector p n R) _ (truncatedWittAlg p hR hZ n)
          (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) ξ) ∧
    (∀ a : S,
      φ (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (WittVector.truncate (p := p) (n := n + 1)
          (WittVector.teichmuller p a))) =
        (WittVector.truncate (p := p) n (WittVector.teichmuller p a)) ^ (p - 1) •
          @universalPDDerivation (TruncatedWittVector p n S) _
            (TruncatedWittVector p n R) _ (truncatedWittAlg p hR hZ n)
            (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)
            (WittVector.truncate (p := p) n (WittVector.teichmuller p a)))

structure FrobeniusDegreeOneData
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) where
  map : frobeniusDegreeOneMapType p hR hZ n
  contract : frobeniusContract p hR hZ n map

/-! ## The Frobenius degree-1 map

The construction of `frobeniusDegreeOneData'` is deferred to after the
GenericPullback section below, since it depends on `pullRestrictionOne`.
-/

noncomputable def frobeniusTransport
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n) :
    @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) →
    @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
      (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) (q + 1) := by
  intro x
  letI : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S)
      (frobPDiff p hR hZ n) := frobTowerInst p hR hZ n
  exact (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (frobModuleInst p hR hZ n)
     (frobTowerInst p hR hZ n) φ) x

/-- Frobenius transport sends an exterior-power generator to the wedge of
its degree-one images. -/
theorem frobeniusTransport_ιMulti
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n)
    (v : Fin (q + 1) → frobPDiff p hR hZ (n + 1)) :
    frobeniusTransport p hR hZ n q φ
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1) v) =
    exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
      (fun i => φ (v i)) := by
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  change (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (frobModuleInst p hR hZ n)
    (frobTowerInst p hR hZ n) φ)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1) v) = _
  exact @exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _ (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (q + 1) (frobModuleInst p hR hZ n)
    (frobTowerInst p hR hZ n) φ v

def frobeniusTransportDProperty
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n)
    (u : frobOmega p hR hZ (n + 1) (q + 1)) : Prop :=
  frobeniusTransport p hR hZ n (q + 1) φ
      (frobD p hR hZ (n + 1) (q + 1) u) =
    frobD p hR hZ n (q + 1)
      (frobeniusTransport p hR hZ n q φ u)

theorem frobeniusTransport_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n) :
    frobeniusTransport p hR hZ n q φ
      (0 : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) = 0 := by
  let : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S)
      (frobPDiff p hR hZ n) := frobTowerInst p hR hZ n
  exact map_zero _

theorem frobeniusTransport_add
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n q : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n)
    (ω η : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    frobeniusTransport p hR hZ n q φ (ω + η) =
      frobeniusTransport p hR hZ n q φ ω + frobeniusTransport p hR hZ n q φ η := by
  let : Algebra (TruncatedWittVector p (n + 1) S) (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S) (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S)
      (frobPDiff p hR hZ n) := frobTowerInst p hR hZ n
  exact map_add _ ω η

/-! Degree-zero differential compatibility, isolated so the only
degree-one input is the corresponding identity on universal PD-derivations. -/
theorem frobeniusTransport_d_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) b) =
      @universalPDDerivation (TruncatedWittVector p n S) _
        (TruncatedWittVector p n R) _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
     (truncVerschiebungIdealPD n hZ)
        (TruncatedWittVector.truncFrobenius n b))
    (b : TruncatedWittVector p (n + 1) S) :
    frobeniusTransport p hR hZ n 0 φ
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) 0 b) =
    @pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _
      (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) 0
      (TruncatedWittVector.truncFrobenius n b) := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  unfold frobeniusTransport
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero]
  rw [@exteriorPowerCrossMap_ιMulti
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _
    (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ 1
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ]
  exact congrArg (exteriorPower.ιMulti (TruncatedWittVector p n S) 1)
    (funext fun k => hφ b)

theorem frobeniusTransport_d_exact
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b))
    (g : Fin (q + 1) → TruncatedWittVector p (n + 1) S) :
    frobeniusTransport p hR hZ n (q + 1) φ
      (frobD p hR hZ (n + 1) (q + 1)
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun k => frobUD p hR hZ (n + 1) (g k)))) =
    frobD p hR hZ n (q + 1)
      (frobeniusTransport p hR hZ n q φ
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun k => frobUD p hR hZ (n + 1) (g k)))) := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  unfold frobD frobUD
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
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ]
  rw [show (fun k => φ (frobUD p hR hZ (n + 1) (g k))) =
      (fun k => frobUD p hR hZ n
        (TruncatedWittVector.truncFrobenius n (g k))) by
        funext k; exact hφ (g k)]
  rw [pdDeRhamDifferential_exact_iMulti
    (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ) q]

theorem frobeniusTransport_d_property_zero
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n) :
    frobeniusTransportDProperty p hR hZ φ
      (0 : frobOmega p hR hZ (n + 1) (q + 1)) := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  unfold frobeniusTransportDProperty frobD
  rw [pdDeRhamDifferential_zero_of_zero
    (A := TruncatedWittVector p (n + 1) R)
    (B := TruncatedWittVector p (n + 1) S)
    (γ := truncVerschiebungIdealPD (n + 1) hZ) (n := q + 1)]
  rw [frobeniusTransport_zero]
  rw [frobeniusTransport_zero]
  rw [pdDeRhamDifferential_zero_of_zero
    (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ) (n := q + 1)]

theorem frobeniusTransport_d_property_add
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n)
    {u v : frobOmega p hR hZ (n + 1) (q + 1)}
    (hu : frobeniusTransportDProperty p hR hZ φ u)
    (hv : frobeniusTransportDProperty p hR hZ φ v) :
    frobeniusTransportDProperty p hR hZ φ (u + v) := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  unfold frobeniusTransportDProperty frobD at hu hv ⊢
  rw [pdDeRhamDifferential_add
    (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u v]
  rw [frobeniusTransport_add]
  rw [frobeniusTransport_add]
  rw [pdDeRhamDifferential_add
    (γ := truncVerschiebungIdealPD n hZ) (q + 1)]
  rw [hu, hv]

 /-- Scalar-multiplication compatibility of `frobeniusTransport`.

For `ω : B_{n+1} = PDOmega 0` and `η : PDOmega (j+1)`,
`frobeniusTransport (ω • η) = truncFrobenius(ω) • frobeniusTransport(η)`.

This is the key identity closing the F_mul axiom at degrees (0, j+1)
and (j+1, 0): the B-linearity of `exteriorPowerCrossMap` combined with
the factorization `algebraMap B E = algebraMap B' E' ∘ frobAlgebra`.
-/
theorem frobeniusTransport_smul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n j : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n)
    (ω : TruncatedWittVector p (n + 1) S)
    (η : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (j + 1)) :
    frobeniusTransport p hR hZ n j φ (ω • η) =
      (TruncatedWittVector.truncFrobenius n ω) •
        frobeniusTransport p hR hZ n j φ η := by
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S)
      (frobPDiff p hR hZ n) := frobTowerInst p hR hZ n
  -- exteriorPowerCrossMap is a LinearMap, hence preserves smul.
  -- The key fact is that frobAlgebra p n = truncFrobeniusRingHom p n .toAlgebra,
  -- so the W_{n+1}(S)-action on the target is via truncFrobenius.
  show (frobeniusTransport p hR hZ n j φ) (ω • η) =
    (TruncatedWittVector.truncFrobenius n ω) • (frobeniusTransport p hR hZ n j φ η)
  unfold frobeniusTransport
  simp only [exteriorPowerCrossMap]
  -- exteriorPowerCrossMap is a LinearMap, so it preserves smul.
  -- The source smul is W_{n+1}(S)-smul on PDOmega.
  -- The target smul is W_{n+1}(S)-smul via frobAlgebra (truncFrobenius).
  -- LinearMap.map_smul gives the result.
  exact LinearMap.map_smul _ ω η

/- Multiplicativity in strictly positive degrees is inherited from the
exterior-algebra extension of the degree-one map. -/
set_option maxHeartbeats 20000000 in
theorem frobeniusTransport_mul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i j : ℕ) (φ : frobeniusDegreeOneMapType p hR hZ n)
    (ω : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (i + 1))
    (η : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (j + 1)) :
    frobeniusTransport p hR hZ n (j + 1 + i) φ
      (@pdOmegaMul (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) (i + 1) (j + 1) ω η) =
      @pdOmegaMul (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) (i + 1) (j + 1)
        (frobeniusTransport p hR hZ n i φ ω)
        (frobeniusTransport p hR hZ n j φ η) := by
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  let : Module (TruncatedWittVector p n S) (frobPDiff p hR hZ n) := inferInstance
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ (n + 1)) := inferInstance
  apply Subtype.ext
  unfold frobeniusTransport
  rw [@exteriorPowerCrossMap_coe_infer
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _
    (frobPDiff p hR hZ (n + 1)) _ _
    (frobPDiff p hR hZ n) _ _
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ]
  rw [pdOmegaMul_coe]
  rw [@exteriorPowerCrossMapExt_map_mul
    (TruncatedWittVector p (n + 1) S) _ (TruncatedWittVector p n S) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ (frobPDiff p hR hZ n) _ _
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n) φ ω.1 η.1]
  rw [pdOmegaMul_coe]
  rw [← @exteriorPowerCrossMap_coe_infer
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ _
    (frobPDiff p hR hZ (n + 1)) _ _
    (frobPDiff p hR hZ n) _ _
    (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n)
    φ (i + 1) ω,
    ← @exteriorPowerCrossMap_coe_infer
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _ _
      (frobPDiff p hR hZ (n + 1)) _ _
      (frobPDiff p hR hZ n) _ _
      (frobModuleInst p hR hZ n) (frobTowerInst p hR hZ n)
      φ (j + 1) η]


theorem frobeniusTransport_d_property_smul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b))
    (b : TruncatedWittVector p (n + 1) S)
    {u : frobOmega p hR hZ (n + 1) (q + 1)}
    (hu : frobeniusTransportDProperty p hR hZ φ u) :
    frobeniusTransportDProperty p hR hZ φ (b • u) := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hφ' : ∀ c : TruncatedWittVector p (n + 1) S,
      φ (@universalPDDerivation (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p (n + 1) R) _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) c) =
      @universalPDDerivation (TruncatedWittVector p n S) _
        (TruncatedWittVector p n R) _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ)
        (TruncatedWittVector.truncFrobenius n c) := by
    intro c
    simpa [frobUD] using hφ c
  unfold frobeniusTransportDProperty frobD at hu ⊢
  rw [pdDeRhamDifferential_smul_leibniz
    (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) b u]
  rw [frobeniusTransport_add]
  rw [frobeniusTransport_smul]
  rw [hu]
  rw [frobeniusTransport_smul]
  rw [pdDeRhamDifferential_smul_leibniz
    (γ := truncVerschiebungIdealPD n hZ) (q + 1)
    (TruncatedWittVector.truncFrobenius n b)
    (frobeniusTransport p hR hZ n q φ u)]
  congr 1
  rw [frobeniusTransport_mul p hR hZ n 0 q φ
    (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) 0 b) u]
  have hdb :
      frobeniusTransport p hR hZ n 0 φ
        (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S) _ _
          (truncatedWittAlg p hR hZ (n + 1))
          (truncVerschiebungIdeal (n + 1) hZ)
          (truncVerschiebungIdealPD (n + 1) hZ) 0 b) =
      @pdDeRhamDifferential (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) 0
        (TruncatedWittVector.truncFrobenius n b) :=
    @frobeniusTransport_d_zero p _ R S _ _ _ hR hZ n φ hφ' b
  rw [hdb]

set_option maxHeartbeats 2000000 in
theorem frobeniusTransport_d_span
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    {n q : ℕ} (φ : frobeniusDegreeOneMapType p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b))
    (ω : frobOmega p hR hZ (n + 1) (q + 1)) :
    frobeniusTransportDProperty p hR hZ φ ω := by
  let : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  let : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  let : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hgen : ∀ g : Fin (q + 1) → TruncatedWittVector p (n + 1) S,
      frobeniusTransportDProperty p hR hZ φ
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          (fun k => frobUD p hR hZ (n + 1) (g k))) := by
    intro g
    exact frobeniusTransport_d_exact p hR hZ φ hφ g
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
  exact Submodule.span_induction (p := fun y (_ : y ∈ _) =>
      frobeniusTransportDProperty p hR hZ φ y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by exact frobeniusTransport_d_property_zero p hR hZ φ)
    (by intro u v _ _ hu hv
        exact frobeniusTransport_d_property_add p hR hZ φ hu hv)
    (by intro c u _ hu
        exact frobeniusTransport_d_property_smul p hR hZ φ hφ c hu)
    htop

noncomputable def frobeniusCross
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n) :
    ∀ i : ℕ,
      @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) i →
      @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) i
  | 0 => TruncatedWittVector.truncFrobenius n
  | q + 1 => frobeniusTransport p hR hZ n q φ.map

theorem frobeniusCross_d
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ.map (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b))
    {i : ℕ}
    (x : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) i) :
    frobeniusCross p hR hZ n φ (i + 1)
        (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S) _ _
          (truncatedWittAlg p hR hZ (n + 1))
          (truncVerschiebungIdeal (n + 1) hZ)
          (truncVerschiebungIdealPD (n + 1) hZ) i x) =
      @pdDeRhamDifferential (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) i
        (frobeniusCross p hR hZ n φ i x) := by
  cases i with
  | zero =>
      simpa [frobeniusCross, frobeniusTransportDProperty, frobD] using
        (by
          apply frobeniusTransport_d_zero
          exact hφ)
  | succ q =>
      simpa [frobeniusCross, frobeniusTransportDProperty, frobD] using
        (frobeniusTransport_d_span p hR hZ φ.map hφ x)

theorem frobeniusCross_smul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    {i : ℕ} (c : TruncatedWittVector p (n + 1) S)
    (x : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) i) :
    frobeniusCross p hR hZ n φ i (c • x) =
      TruncatedWittVector.truncFrobenius n c •
        frobeniusCross p hR hZ n φ i x := by
  cases i with
  | zero =>
      change (truncFrobeniusRingHom p n) (c * x) = _
      exact (truncFrobeniusRingHom p n).map_mul c x
  | succ q =>
      exact frobeniusTransport_smul p hR hZ n q φ.map c x

theorem frobeniusCross_add
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n i : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (x y : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) i) :
    frobeniusCross p hR hZ n φ i (x + y) =
      frobeniusCross p hR hZ n φ i x +
        frobeniusCross p hR hZ n φ i y := by
  cases i with
  | zero =>
      exact (truncFrobeniusRingHom p n).map_add x y
  | succ q =>
      exact frobeniusTransport_add p hR hZ n q φ.map x y

 theorem frobeniusCross_mul
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    {i j : ℕ}
    (x : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) i)
    (y : @PDOmega (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1))
      (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) j) :
    frobeniusCross p hR hZ n φ (j + i)
        (@pdOmegaMul (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S) _ _
          (truncatedWittAlg p hR hZ (n + 1))
          (truncVerschiebungIdeal (n + 1) hZ)
          (truncVerschiebungIdealPD (n + 1) hZ) i j x y) =
      @pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) i j
        (frobeniusCross p hR hZ n φ i x)
        (frobeniusCross p hR hZ n φ j y) := by
  cases i with
  | zero =>
      cases j with
      | zero =>
          change TruncatedWittVector.truncFrobenius n (x * y) = _
          exact (truncFrobeniusRingHom p n).map_mul x y
      | succ j =>
          change frobeniusTransport p hR hZ n j φ.map (x • y) = _
          rw [frobeniusTransport_smul]
          rfl
  | succ i =>
      cases j with
      | zero =>
          let : Algebra (TruncatedWittVector p (n + 1) R)
              (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
          let : Algebra (TruncatedWittVector p n R)
              (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
          simp only [frobeniusCross, pdOmegaMul]
          have transport_cast : ∀ {q r : ℕ} (h : q = r)
              (z : @PDOmega (TruncatedWittVector p (n + 1) R)
                (TruncatedWittVector p (n + 1) S) _ _
                (truncatedWittAlg p hR hZ (n + 1))
                (truncVerschiebungIdeal (n + 1) hZ)
                (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)),
              frobeniusTransport p hR hZ n r φ.map
                  (@pdOmegaCast (TruncatedWittVector p (n + 1) R)
                    (TruncatedWittVector p (n + 1) S) _ _ _
                    (truncVerschiebungIdeal (n + 1) hZ)
                    (truncVerschiebungIdealPD (n + 1) hZ)
                    (q + 1) (r + 1) (congrArg Nat.succ h) z) =
                @pdOmegaCast (TruncatedWittVector p n R)
                  (TruncatedWittVector p n S) _ _ _
                  (truncVerschiebungIdeal n hZ)
                  (truncVerschiebungIdealPD n hZ)
                  (q + 1) (r + 1) (congrArg Nat.succ h)
                  (frobeniusTransport p hR hZ n q φ.map z) := by
            intro q r h z
            cases h
            rfl
          have hcast := transport_cast (q := i) (r := 0 + i)
            (by omega : i = 0 + i) (y • x)
          have hsmul := frobeniusTransport_smul p hR hZ n i φ.map
            (ω := (y : TruncatedWittVector p (n + 1) S)) (η := x)
          simpa [pdOmegaCast] using hcast.trans (congrArg
            (fun z => @pdOmegaCast (TruncatedWittVector p n R)
              (TruncatedWittVector p n S) _ _ _
              (truncVerschiebungIdeal n hZ)
              (truncVerschiebungIdealPD n hZ)
              (i + 1) (0 + (i + 1)) (by omega) z) hsmul)
      | succ j =>
          exact frobeniusTransport_mul p hR hZ n i j φ.map x y
theorem frobeniusCross_one
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n) :
    frobeniusCross p hR hZ n φ 0
      (1 : @PDOmega (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) 0) =
      (1 : @PDOmega (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) _ _
        (truncatedWittAlg p hR hZ n)
        (truncVerschiebungIdeal n hZ)
        (truncVerschiebungIdealPD n hZ) 0) := by
   exact (truncFrobeniusRingHom p n).map_one

/- Raw Frobenius cross-level morphism on the bundled PD de Rham levels. -/
def rawFrobeniusCross
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n)
    (hφ : ∀ b : TruncatedWittVector p (n + 1) S,
      φ.map (frobUD p hR hZ (n + 1) b) =
        frobUD p hR hZ n (TruncatedWittVector.truncFrobenius n b)) :
    LevelDGA.FrobeniusCrossLevelHom
      (rawPDLevel p hR hZ (n + 1)) (rawPDLevel p hR hZ n) where
  toFun := frobeniusCross p hR hZ n φ
  map_add := by
    intro i x y
    exact frobeniusCross_add p hR hZ n i φ x y
  map_mul := by
    intro i j x y
    exact frobeniusCross_mul p hR hZ n φ x y
  map_one := by
    exact frobeniusCross_one p hR hZ n φ
  map_d := by
    intro i x
    exact frobeniusCross_d p hR hZ n φ hφ x
  map_scalar := by
    intro c
    rfl

/- The algebraic part of Frobenius.  Frobenius is not a chain map; its
   differential behavior is given by the degree-one contract. -/
def rawFrobeniusAlgebraCross
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (φ : FrobeniusDegreeOneData p hR hZ n) :
    LevelDGA.FrobeniusCrossAlgebraMap
      (rawPDLevel p hR hZ (n + 1)) (rawPDLevel p hR hZ n) where
  toFun := frobeniusCross p hR hZ n φ
  map_add := by
    intro i x y
    exact frobeniusCross_add p hR hZ n i φ x y
  map_mul := by
    intro i j x y
    exact frobeniusCross_mul p hR hZ n φ x y
  map_one := by
    exact frobeniusCross_one p hR hZ n φ
  map_scalar := by
    intro c
    rfl

