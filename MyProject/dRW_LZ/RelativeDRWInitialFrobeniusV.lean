import MyProject.dRW_LZ.RelativeDRWInitialInitiality

namespace DRW
noncomputable section
universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

noncomputable def frobUDV
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (n : ℕ) (ξ : TruncatedWittVector p n S) :
    frobPDiff p hR hZ (n + 1) :=
  frobUD p hR hZ (n + 1) (TruncatedWittVector.truncVerschiebung n ξ)

noncomputable def degreeOneFactor
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n) (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ) :
    PDDifferential (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) →ₗ[
          TruncatedWittVector p n S] (E.levelOf n).P 1 :=
  rawFactorDegreeOneLinear E n hZ hRel hCent hPD

theorem degreeOneFactor_eq
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (hRel : E.IsRelativeOverWitt n) (hCent : E.HasCentralScalars n)
    (hPD : E.IsPDOnVerschiebung n hZ)
    (x : PDDifferential (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ)) :
    degreeOneFactor (p := p) (R := R) (S := S) E n hZ hRel hCent hPD x =
      rawFactorDegreeOneLinear E n hZ hRel hCent hPD x := by
  rfl

set_option maxHeartbeats 100000000 in
def degreeOneFrobeniusVStatement
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S) : Prop :=
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  let hRel0 : E.IsRelativeOverWitt n := T.relative n
  let hCent0 : E.HasCentralScalars n := T.central n
  let hPD0 : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRel1 : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCent1 : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPD1 : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  degreeOneFactor (p := p) (R := R) (S := S) E n hZ
      hRel0 hCent0 hPD0
      (φ.map (frobUDV hR hZ n ξ)) =
    E.F (degreeOneFactor (p := p) (R := R) (S := S) E (n + 1) hZ
      hRel1 hCent1 hPD1
      (frobUDV hR hZ n ξ))

set_option maxHeartbeats 10000000 in
theorem rawFactorDegreeOneLinear_frobenius_on_V
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S) :
    degreeOneFrobeniusVStatement E n hR hZ T φ ξ := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  unfold degreeOneFrobeniusVStatement
  have hcontract :
      φ.map (frobUDV hR hZ n ξ) =
        frobUD p hR hZ n ξ := by
    simpa [frobUDV] using φ.contract.1 ξ
  rw [hcontract]
  simp only [frobUDV]
  simp only [degreeOneFactor]
  have hleft : rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E n hZ (T.relative n) (T.central n) (T.pd n)
      (frobUD p hR hZ n ξ) = E.d (E.scalar n ξ) := by
    convert (rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E n hZ (T.relative n) (T.central n) (T.pd n) ξ) using 1 <;> rfl
  rw [hleft]
  have hright : rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
      (T.pd (n + 1))
      (frobUD p hR hZ (n + 1)
        (TruncatedWittVector.truncVerschiebung n ξ)) =
      E.d (E.scalar (n + 1)
        (TruncatedWittVector.truncVerschiebung n ξ)) := by
    convert (rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
      (T.pd (n + 1)) (TruncatedWittVector.truncVerschiebung n ξ)) using 1 <;> rfl
  rw [hright]
  rw [← E.V_scalar]
  exact (E.FdV (E.scalar n ξ)).symm

noncomputable def degreeOneFrobeniusVImageTargetStatement
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S) : Prop :=
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  let hRel0 : E.IsRelativeOverWitt n := T.relative n
  let hCent0 : E.HasCentralScalars n := T.central n
  let hPD0 : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRel1 : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCent1 : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPD1 : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  degreeOneFactor (p := p) (R := R) (S := S) E n hZ
      hRel0 hCent0 hPD0
      (φ.map (frobUDV hR hZ n ξ)) =
    E.F (degreeOneFactor (p := p) (R := R) (S := S) E (n + 1) hZ
      hRel1 hCent1 hPD1
      (frobUDV hR hZ n ξ))

set_option maxHeartbeats 10000000 in
theorem rawFactorDegreeOneLinear_imageTarget_frobenius_on_V
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S) :
    degreeOneFrobeniusVImageTargetStatement E n hR hZ T φ ξ := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  unfold degreeOneFrobeniusVImageTargetStatement
  have hcontract : φ.map (frobUDV hR hZ n ξ) = frobUD p hR hZ n ξ := by
    simpa [frobUDV] using φ.contract.1 ξ
  rw [hcontract]
  simp only [frobUDV]
  simp only [degreeOneFactor]
  have hleft : rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E n hZ (T.relative n) (T.central n) (T.pd n)
      (frobUD p hR hZ n ξ) = E.d (E.scalar n ξ) := by
    convert (rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E n hZ (T.relative n) (T.central n) (T.pd n) ξ) using 1 <;> rfl
  rw [hleft]
  have hright : rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
      (T.pd (n + 1))
      (frobUD p hR hZ (n + 1)
        (TruncatedWittVector.truncVerschiebung n ξ)) =
      E.d (E.scalar (n + 1)
        (TruncatedWittVector.truncVerschiebung n ξ)) := by
    convert (rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
      (T.pd (n + 1)) (TruncatedWittVector.truncVerschiebung n ξ)) using 1 <;> rfl
  rw [hright]
  rw [← E.V_scalar]
  exact (E.FdV (E.scalar n ξ)).symm

end
end DRW
