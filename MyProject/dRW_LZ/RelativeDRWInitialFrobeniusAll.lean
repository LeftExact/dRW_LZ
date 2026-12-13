import MyProject.dRW_LZ.RelativeDRWInitialFrobeniusWitt

namespace DRW
noncomputable section
universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

set_option maxHeartbeats 12000000 in
def degreeOneFrobeniusAllStatement
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : frobPDiff p hR hZ (n + 1)) : Prop :=
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let hRel0 : E.IsRelativeOverWitt n := T.relative n
  let hCent0 : E.HasCentralScalars n := T.central n
  let hPD0 : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRel1 : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCent1 : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPD1 : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      hRel0 hCent0 hPD0 (φ.map x) =
    E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
      hRel1 hCent1 hPD1 x)

set_option maxHeartbeats 12000000 in
theorem rawFactorDegreeOneLinear_frobenius_all
    (E : FVProComplex.{u, u, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : frobPDiff p hR hZ (n + 1)) :
    degreeOneFrobeniusAllStatement E n hR hZ T φ x := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  unfold degreeOneFrobeniusAllStatement
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  let hRel0 : E.IsRelativeOverWitt n := T.relative n
  let hCent0 : E.HasCentralScalars n := T.central n
  let hPD0 : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRel1 : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCent1 : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPD1 : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ (n + 1))) := trivial
  rw [← span_universalPDDerivation] at htop
  refine Submodule.span_induction (p := fun y _ =>
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        hRel0 hCent0 hPD0 (φ.map y) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1 y))
    ?_ ?_ ?_ ?_ htop
  · rintro y ⟨b, rfl⟩
    have hb := rawFactorDegreeOneLinear_frobenius E n hR hZ T φ b
    unfold degreeOneFrobeniusWittStatement at hb
    exact hb
  · rw [map_zero, LinearMap.map_zero, map_zero]
    exact (E.F_zero).symm
  · intro y z _ _ hy hz
    rw [map_add, LinearMap.map_add, LinearMap.map_add, hy, hz]
    change E.F ((rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1) y) +
      E.F ((rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1) z) =
      E.F ((rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1) y +
        (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
          hRel1 hCent1 hPD1) z)
    exact (E.F_add (n := n) (i := 1)
      (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1 y)
      (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        hRel1 hCent1 hPD1 z)).symm
  · intro c y _ hy
    rw [map_smul]
    change rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        hRel0 hCent0 hPD0
        (TruncatedWittVector.truncFrobenius n c • φ.map y) = _
    rw [LinearMap.map_smul, LinearMap.map_smul, hy]
    exact (E.F_smul n 1 c _).symm

/-- Frobenius commutes with ordered products of degree-one factors for an
image-relative target. This is the multiplicative lemma needed to transport
the exact-wedge generators to the quotient factor. -/
theorem rawFactorDegreeOneLinear_frobenius_mulOrdered
    (E : FVProComplex.{u, u, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (v : Fin (k + 1) → TruncatedWittVector p (n + 1) S) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
    letI : Algebra (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) :=
          truncatedWittAlg p hR hZ (n + 1)
    E.F ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
          (v j)))) =
      (E.levelOf n).mulOrdered (k + 1) (fun j =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n)
          (φ.map (frobUD p hR hZ (n + 1) (v j)))) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := frobAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := frobModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    frobTowerInst p hR hZ n
  have hF : ∀ (j : ℕ) (w : Fin (j + 1) → TruncatedWittVector p (n + 1) S),
      E.F ((E.levelOf (n + 1)).mulOrdered (j + 1) (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
          (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
            (w i)))) =
      (E.levelOf n).mulOrdered (j + 1) (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n)
          (φ.map (frobUD p hR hZ (n + 1) (w i)))) := by
    intro j w
    induction j with
    | zero =>
        change E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (frobUD p hR hZ (n + 1) (w ⟨0, Nat.zero_lt_one⟩))) = _
        have hw := rawFactorDegreeOneLinear_frobenius_all E n hR hZ T φ
          (frobUD p hR hZ (n + 1) (w ⟨0, Nat.zero_lt_one⟩))
        unfold degreeOneFrobeniusAllStatement at hw
        exact hw.symm
    | succ j ih =>
        change E.F (E.mul
          (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
            hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
            (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩)))
          (show E.P (n + 1) (j + 1) from
            (E.levelOf (n + 1)).mulOrdered (j + 1) (fun i =>
              rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
                hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
                (frobUD p hR hZ (n + 1) (w i.succ))))) =
          E.mul
            (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
              (T.relative n) (T.central n) (T.pd n)
              (φ.map (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩))))
            (show E.P n (j + 1) from
              (E.levelOf n).mulOrdered (j + 1) (fun i =>
                rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
                  (T.relative n) (T.central n) (T.pd n)
                  (φ.map (frobUD p hR hZ (n + 1) (w i.succ)))))
        have hmul := E.F_mul (n := n) (i := 1) (j := j + 1)
          (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
            hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
            (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩)))
          ((E.levelOf (n + 1)).mulOrdered (j + 1) (fun i =>
            rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
              hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
              (frobUD p hR hZ (n + 1) (w i.succ))))
        rw [hmul]
        have h0 := rawFactorDegreeOneLinear_frobenius_all E n hR hZ T φ
          (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩))
        have h0' :
            rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
              (T.relative n) (T.central n) (T.pd n)
              (φ.map (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩))) =
            E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
              E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
              (T.pd (n + 1))
              (frobUD p hR hZ (n + 1) (w ⟨0, by omega⟩))) := by
          exact h0
        rw [← h0', ih]
  exact hF k v

end
end DRW
