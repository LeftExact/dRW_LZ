import MyProject.dRW_LZ.RelativeDRWInitialFrobeniusV

namespace DRW
noncomputable section
universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

def degreeOneFrobeniusWittStatement
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S) : Prop :=
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (hRel := T.relative n) (hCent := T.central n) (hPD := T.pd n)
      (φ.map (frobUD p hR hZ (n + 1) b)) =
    E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
      (hRel := T.relative (n + 1)) (hCent := T.central (n + 1))
      (hPD := T.pd (n + 1))
      (frobUD p hR hZ (n + 1) b))

/-- The Frobenius tower uses the legacy name `truncatedWittAlg`, whereas the
factorization API fixes `canonicalWittAlgebraUV`.  In the common universe
these algebra structures are definitionally equal; expose the induced PD
differential carrier equality explicitly for the exterior-power interface. -/
theorem frobPDiff_eq_canonicalTargetPDDifferential
    (n : ℕ) (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    frobPDiff p hR hZ n =
      canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ := by
  rfl

noncomputable def frobPDiffToCanonicalTarget
    (n : ℕ) (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    frobPDiff p hR hZ n →
      canonicalTargetPDDifferential (p := p) (R := R) (S := S) n hZ :=
  cast (frobPDiff_eq_canonicalTargetPDDifferential
    (p := p) (R := R) (S := S) n hR hZ)

@[simp] theorem frobPDiffToCanonicalTarget_apply
    (n : ℕ) (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (x : frobPDiff p hR hZ n) :
    frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ x = x := by
  cases frobPDiff_eq_canonicalTargetPDDifferential
    (p := p) (R := R) (S := S) n hR hZ
  rfl

set_option maxHeartbeats 100000000 in
theorem rawFactorDegreeOneLinear_frobenius
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S) :
    degreeOneFrobeniusWittStatement E n hR hZ T φ b := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  unfold degreeOneFrobeniusWittStatement
  -- `frobUD` is currently defined using this legacy name for the very same
  -- functorial algebra map.  Make the carrier dictionary identical while
  -- doing the dependent PD-differential calculations below.
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  let f0 : frobPDiff p hR hZ n →ₗ[TruncatedWittVector p n S] E.P n 1 := by
    change frobPDiff p hR hZ n →ₗ[TruncatedWittVector p n S]
      (E.levelOf n).P 1
    exact rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E n hZ (T.relative n) (T.central n) (T.pd n)
  let f1 : frobPDiff p hR hZ (n + 1) →ₗ[TruncatedWittVector p (n + 1) S]
      E.P (n + 1) 1 := by
    change frobPDiff p hR hZ (n + 1) →ₗ[TruncatedWittVector p (n + 1) S]
      (E.levelOf (n + 1)).P 1
    exact rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
  change f0 (φ.map (frobUD p hR hZ (n + 1) b)) =
    E.F (f1 (frobUD p hR hZ (n + 1) b))
  have hdecomp := DRWWittVector.truncated_teich_vers_decomp n b
  let teichNp1 : TruncatedWittVector p (n + 1) S :=
    WittVector.truncate (p := p) (n + 1)
      (WittVector.teichmuller p (b.out.coeff 0))
  let xV : TruncatedWittVector p (n + 1) S :=
    TruncatedWittVector.truncVerschiebung n
      (WittVector.truncate (p := p) n (DRWWittVector.wittShift b.out))
  let ξ : TruncatedWittVector p n S :=
    WittVector.truncate (p := p) n (DRWWittVector.wittShift b.out)
  let dteichNp1 : E.P (n + 1) 1 := E.d (E.scalar (n + 1) teichNp1)
  let dVNp1 : E.P (n + 1) 1 := E.d (E.scalar (n + 1) xV)
  let dteich : E.P n 1 :=
    E.d (E.scalar n
      (WittVector.truncate (p := p) n
        (WittVector.teichmuller p (b.out.coeff 0))))
  conv_lhs =>
    arg 2
    rw [hdecomp]
  conv_rhs =>
    rw [hdecomp]
  simp only [frobUD]
  rw [universalPDDerivation_add]
  rw [map_add φ.map]
  rw [f0.map_add, f1.map_add]
  have hcontractV :
      φ.map (universalPDDerivation
        (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) xV) =
      universalPDDerivation
        (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) ξ := by
    simpa [xV, ξ, frobUD] using φ.contract.1 ξ
  have hcontractT :
      φ.map (universalPDDerivation
        (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) teichNp1) =
      (WittVector.truncate (p := p) n
        (WittVector.teichmuller p (b.out.coeff 0))) ^ (p - 1) •
      universalPDDerivation
        (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
        (WittVector.truncate (p := p) n
          (WittVector.teichmuller p (b.out.coeff 0))) := by
    simpa [teichNp1, frobUD] using φ.contract.2 (b.out.coeff 0)
  rw [hcontractT, hcontractV, f0.map_smul]
  have h0 :
      f0 (universalPDDerivation
        (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
        (WittVector.truncate (p := p) n
          (WittVector.teichmuller p (b.out.coeff 0)))) = dteich := by
    dsimp [f0, dteich]
    exact rawFactorDegreeOneLinear_apply E n hZ
      (T.relative n) (T.central n) (T.pd n)
      (WittVector.truncate (p := p) n
        (WittVector.teichmuller p (b.out.coeff 0)))
  have hV0 :
      f0 (universalPDDerivation
        (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) ξ) =
      E.d (E.scalar n ξ) := by
    dsimp [f0]
    exact rawFactorDegreeOneLinear_apply E n hZ
      (T.relative n) (T.central n) (T.pd n) ξ
  have h1 : f1 (universalPDDerivation
      (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) teichNp1) =
      dteichNp1 := by
    dsimp [f1, dteichNp1]
    exact rawFactorDegreeOneLinear_apply E (n + 1) hZ
      (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) teichNp1
  have hV1 : f1 (universalPDDerivation
      (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) xV) =
      dVNp1 := by
    dsimp [f1, dVNp1]
    exact rawFactorDegreeOneLinear_apply E (n + 1) hZ
      (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) xV
  rw [h0, hV0, h1, hV1]
  rw [E.F_add]
  rw [← E.FdTeich]
  dsimp [dVNp1, xV]
  rw [← E.V_scalar (n := n) ξ]
  rw [E.FdV]

end
end DRW
