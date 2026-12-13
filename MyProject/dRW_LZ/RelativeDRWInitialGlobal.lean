import MyProject.dRW_LZ.RelativeDRWInitialFrobenius
import MyProject.dRW_LZ.RelativeDRWInitialAssembly
import MyProject.dRW_LZ.RawLevelUniqueness

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-! The global morphism needs one compatibility law that is not part of the
legacy target bundle: restriction must carry the Witt scalar map to the
truncated scalar map.  Keep this as a separate extension so the already
verified local quotient lemmas continue to use the smaller interface. -/
structure FVProComplex.RelativeDRWTargetWithRestriction
    (E : FVProComplex.{v, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) extends
    FVProComplex.RelativeDRWTarget E hZ : Prop where
  restriction_scalar : ∀ n (x : TruncatedWittVector p (n + 1) S),
    E.R (E.scalar (n + 1) x) =
      E.scalar n (truncSHom p n x)

/-- A target's restriction/scalar compatibility is now part of the
`FVProComplex` structure itself, so every admissible Theorem 5.6 target can
be viewed through the legacy extension expected by the local factor lemmas. -/
def FVProComplex.RelativeDRWTarget.withRestriction
    (E : FVProComplex.{v, v, w} p R S)
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    FVProComplex.RelativeDRWTargetWithRestriction E hZ where
  toRelativeDRWTarget := T
  restriction_scalar := E.R_scalar

theorem rawFactorHom_restriction_degree_zero
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P 0) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
      T.toRelativeDRWTarget).toFun 0
        ((rawRestrictionCross p hR hZ n).toFun 0 x) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ
        T.toRelativeDRWTarget).toFun 0 x) := by
  change E.scalar n (truncSHom p n x) = E.R (E.scalar (n + 1) x)
  exact (T.restriction_scalar n x).symm

/-- Degree-zero restriction compatibility for the image-relative factor.
Unlike the legacy theorem above, this version needs no global alternation
assumption on the target; it uses only the canonical scalar restriction law
already present in `FVProComplex`. -/
theorem rawFactorHom_imageTarget_restriction_degree_zero
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P 0) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun 0
        ((rawRestrictionCross p hR hZ n).toFun 0 x) =
      E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun 0 x) := by
  change E.scalar n (truncSHom p n x) = E.R (E.scalar (n + 1) x)
  exact (E.R_scalar n x).symm

/-- The degree-zero Frobenius square for the image-relative raw factor.
In degree zero the raw PD complex is just the truncated Witt algebra, so
this compatibility is exactly the target's Frobenius/scalar axiom. -/
theorem rawFactorHom_imageTarget_frobenius_degree_zero
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P 0) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun 0
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun 0 x) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun 0 x) := by
  change TruncatedWittVector p (n + 1) S at x
  change E.scalar n (TruncatedWittVector.truncFrobenius n x) =
    E.F (E.scalar (n + 1) x)
  rw [E.F_scalar]

/-
/-- Frobenius commutes with ordered products of image-relative degree-one
factors. This isolates the only multiplicative step needed by the exact
wedge square from its exterior-algebra transport. -/
theorem rawFactorImageTarget_frobenius_mulOrdered
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (v : Fin (k + 1) → TruncatedWittVector p (n + 1) S) :
    letI : Algebra (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    letI : Algebra (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
    E.F (n := n) ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) (v j)))) =
    (E.levelOf n).mulOrdered (k + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (φ.map (frobUD p hR hZ (n + 1) (v j)))) := by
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
  let f0 : PDDifferential (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) →ₗ[
        TruncatedWittVector p n S] (E.levelOf n).P 1 :=
    rawFactorDegreeOneLinear E n hZ hRel0 hCent0 hPD0
  let f1 : PDDifferential (TruncatedWittVector p (n + 1) R)
      (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) →ₗ[
        TruncatedWittVector p (n + 1) S] (E.levelOf (n + 1)).P 1 :=
    rawFactorDegreeOneLinear E (n + 1) hZ hRel1 hCent1 hPD1
  have hgen : ∀ b : TruncatedWittVector p (n + 1) S,
      f0 (φ.map (frobUD p hR hZ (n + 1) b)) =
        E.F (n := n) (f1 (frobUD p hR hZ (n + 1) b)) := by
    intro b
    have hb := rawFactorDegreeOneLinear_frobenius_all E n hR hZ T φ
      (frobUD p hR hZ (n + 1) b)
    unfold degreeOneFrobeniusAllStatement at hb
    exact hb
  induction k with
  | zero =>
      simpa [f0, f1, hRel0, hCent0, hPD0, hRel1, hCent1, hPD1,
        frobUD, LevelDGA.mulOrdered, FVProComplex.levelOf] using
        (hgen (v ⟨0, Nat.zero_lt_one⟩)).symm
  | succ k ih =>
      change E.F (n := n) ((E.levelOf (n + 1)).mul
        (f1 (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
        ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
          f1 (frobUD p hR hZ (n + 1) (v j.succ))))) =
        (E.levelOf n).mul
          (f0 (φ.map (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩))))
          ((E.levelOf n).mulOrdered (k + 1) (fun j =>
            f0 (φ.map (frobUD p hR hZ (n + 1) (v j.succ))))))
      have hmul := E.F_mul (n := n) (i := 1) (j := k + 1)
        (f1 (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
        ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
          f1 (frobUD p hR hZ (n + 1) (v j.succ))))
      rw [hmul, ← hgen, ih]
 -/

/-
/-- Frobenius compatibility on exact positive-degree wedges for the
image-relative factor. The proof reduces the exterior lift to ordered
products of degree-one generators, where the target-side Frobenius identity
is already proved without a global alternation hypothesis. -/
theorem rawFactorHom_imageTarget_frobenius_on_exact
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
          (q + 1) (rawExactWedge p (n + 1) q hR hZ g)) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun (q + 1)
          (rawExactWedge p (n + 1) q hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  have hF : ∀ (k : ℕ) (v : Fin (k + 1) → TruncatedWittVector p (n + 1) S),
      E.F ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
          (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
            (v j)))) =
      (show E.P n (k + 1) from
        (E.levelOf n).mulOrdered (k + 1) (fun j =>
          rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
            (T.relative n) (T.central n) (T.pd n)
            (φ.map (frobUD p hR hZ (n + 1) (v j))))) := by
    intro k v
    induction k with
    | zero =>
        change E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
          (frobUD p hR hZ (n + 1) (v ⟨0, Nat.zero_lt_one⟩))) = _
        exact (rawFactorDegreeOneLinear_frobenius E n hR hZ T φ
          (v ⟨0, Nat.zero_lt_one⟩)).symm
    | succ k ih =>
        change E.F (E.mul
          (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
            hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
            (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
          (show E.P (n + 1) (k + 1) from
            (E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
              rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
                hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
                (frobUD p hR hZ (n + 1) (v j.succ))))) =
          E.mul
            (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
              (T.relative n) (T.central n) (T.pd n)
              (φ.map (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩))))
            (show E.P n (k + 1) from
              (E.levelOf n).mulOrdered (k + 1) (fun j =>
                rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
                  (T.relative n) (T.central n) (T.pd n)
                  (φ.map (frobUD p hR hZ (n + 1) (v j.succ)))))
        have hmul := E.F_mul (n := n) (i := 1) (j := k + 1)
          (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
            hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
            (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩)))
          ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
            rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
              hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
              (frobUD p hR hZ (n + 1) (v j.succ))))
        rw [hmul]
        have h0 := rawFactorDegreeOneLinear_frobenius E n hR hZ T φ
          (v ⟨0, by omega⟩)
        have h0' :
            rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
                (T.relative n) (T.central n) (T.pd n)
                (φ.map (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩))) =
              E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
                E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
                (T.pd (n + 1))
                (frobUD p hR hZ (n + 1) (v ⟨0, by omega⟩))) := by
          unfold degreeOneFrobeniusWittStatement at h0
          exact h0
        rw [← h0']
        congr 1
        simpa [frobUD] using ih (fun j => v j.succ)
  change rawFactorToFun_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T (q + 1)
      ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
        (q + 1) (rawExactWedge p (n + 1) q hR hZ g)) = _
  simp only [rawFrobeniusAlgebraCross, frobeniusCross, rawExactWedge]
  
  rw [frobeniusTransport_ιMulti]
  change rawFactorPositiveDegree_imageTargetAny (p := p) (R := R) (S := S)
      E n hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          n hR hZ (φ.map (frobUD p hR hZ (n + 1) (g i))))) = _
  rw [rawFactorPositiveDegree_imageTargetAny_comp_ιMulti]
  change _ = E.F (rawFactorPositiveDegree_imageTargetAny (p := p)
    (R := R) (S := S) E (n + 1) hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          (n + 1) hR hZ (frobUD p hR hZ (n + 1) (g i)))))
  rw [rawFactorPositiveDegree_imageTargetAny_comp_ιMulti]
  simpa [FVProComplex.levelOf] using (hF q g).symm
-/
/-- Frobenius commutes with the image-relative factor on a positive-degree
exact wedge. This is the image-relative analogue of the legacy calculation,
with the ordered-product induction delegated to the independently compiled
degree-one lemma. -/
theorem rawFactorHom_imageTarget_frobenius_on_exact_v2
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
          (q + 1) (rawExactWedge p (n + 1) q hR hZ g)) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun (q + 1)
          (rawExactWedge p (n + 1) q hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  have hF := rawFactorDegreeOneLinear_frobenius_mulOrdered
    E n q hR hZ T φ g
  change rawFactorToFun_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T (q + 1)
      ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
        (q + 1) (rawExactWedge p (n + 1) q hR hZ g)) = _
  simp only [rawFrobeniusAlgebraCross, frobeniusCross, rawExactWedge]
  rw [frobeniusTransport_ιMulti]
  change rawFactorPositiveDegree_imageTargetAny (p := p) (R := R) (S := S)
      E n hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          n hR hZ (φ.map (frobUD p hR hZ (n + 1) (g i))))) = _
  have hlow := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    (E := E) (n := n) (hZ := hZ) (T := T) (d := q + 1)
    (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
      n hR hZ (φ.map (frobUD p hR hZ (n + 1) (g i))))
  rw [hlow]
  change _ = E.F (rawFactorPositiveDegree_imageTargetAny (p := p)
    (R := R) (S := S) E (n + 1) hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          (n + 1) hR hZ (frobUD p hR hZ (n + 1) (g i)))))
  have hhigh := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    (E := E) (n := n + 1) (hZ := hZ) (T := T) (d := q + 1)
    (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
      (n + 1) hR hZ (frobUD p hR hZ (n + 1) (g i)))
  rw [hhigh]
  simpa [FVProComplex.levelOf, frobPDiffToCanonicalTarget_apply] using hF.symm

/-! The exact-generator identity extends to every positive-degree element. -/

set_option maxHeartbeats 12000000 in
theorem rawFactorHom_imageTarget_frobenius_positive
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P (q + 1)) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
          (q + 1) x) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun (q + 1) x) := by
  let B := TruncatedWittVector p (n + 1) S
  let fLo := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E n hR hZ T
  let fHi := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T
  let F := rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  have htop : x ∈ (⊤ : Submodule B ((rawPDLevel p hR hZ (n + 1)).P (q + 1))) :=
    trivial
  have hspan := span_pdOmega_exact_eq_top
    (A := TruncatedWittVector p (n + 1) R)
    (B := TruncatedWittVector p (n + 1) S)
    (truncVerschiebungIdealPD (n + 1) hZ) q
  have htop' : x ∈ Submodule.span B
      (Set.range fun g : Fin (q + 1) → B =>
        exteriorPower.ιMulti B (q + 1)
          (fun i => universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (n + 1) hZ) (g i))) := by
    rw [hspan]
    exact htop
  refine Submodule.span_induction (p := fun y _ =>
    fLo.toFun (q + 1) (F.toFun (q + 1) y) =
      E.F (fHi.toFun (q + 1) y)) ?_ ?_ ?_ ?_ htop'
  · rintro y ⟨g, rfl⟩
    exact rawFactorHom_imageTarget_frobenius_on_exact_v2
      E n q hR hZ T φ g
  · change fLo.toFun (q + 1) (F.toFun (q + 1) 0) =
      E.F (fHi.toFun (q + 1) 0)
    rw [F.map_zero, fLo.map_zero, fHi.map_zero]
    have hadd := E.F_add (n := n) (i := q + 1)
      (0 : E.P (n + 1) (q + 1)) 0
    apply (add_left_cancel (a := E.F (0 : E.P (n + 1) (q + 1))))
    change E.F (0 : E.P (n + 1) (q + 1)) + (0 : E.P n (q + 1)) =
      E.F (0 : E.P (n + 1) (q + 1)) + E.F (0 : E.P (n + 1) (q + 1))
    rw [add_zero]
    simpa using hadd
  · intro y z _ _ hy hz
    change fLo.toFun (q + 1) (F.toFun (q + 1) (y + z)) =
      E.F (fHi.toFun (q + 1) (y + z))
    rw [F.map_add, fLo.map_add, fHi.map_add, hy, hz]
    exact (E.F_add (n := n) (i := q + 1)
      (fHi.toFun (q + 1) y) (fHi.toFun (q + 1) z)).symm
  · intro c y _ hy
    have hcross := F.map_smul c y
    have hleft := congrArg (fLo.toFun (q + 1)) hcross
    change fLo.toFun (q + 1) (F.toFun (q + 1) (c • y)) =
      E.F (fHi.toFun (q + 1) (c • y))
    rw [hleft, fLo.map_smul, hy]
    have hFs : TruncatedWittVector.truncFrobenius n c •
        E.F (fHi.toFun (q + 1) y) = E.F (c • fHi.toFun (q + 1) y) := by
      exact (E.F_smul (n := n) (i := q + 1) (a := c)
        (fHi.toFun (q + 1) y)).symm
    calc
      _ = E.F (c • fHi.toFun (q + 1) y) := hFs
      _ = E.F (fHi.toFun (q + 1) (c • y)) := by rw [fHi.map_smul]
theorem rawFactorHom_imageTarget_VexprAcc_gen
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c : TruncatedWittVector p n S)
    (g : Fin (q + 1) → TruncatedWittVector p n S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun (q + 1)
        (evalRawLevel p hR hZ (n + 1) (q + 1)
          (VexprAcc p (q + 1) c (.gen g))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun (q + 1)
          (evalRawLevel p hR hZ n (q + 1) (.gen g))) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  let u : (rawPDLevel p hR hZ (n + 1)).P (q + 1) := by
    simpa only [rawPDLevel] using
      (rawGen (p := p) (R := R) (S := S) hR hZ (n + 1) q
        (fun j => TruncatedWittVector.truncVerschiebung n (g j)))
  change (rawFactorPositiveDegree_imageTargetCanonical
      (p := p) (R := R) (S := S) E (n + 1) hR hZ T q)
      ((TruncatedWittVector.truncVerschiebung n c) • u) = _
  rw [LinearMap.map_smul]
  have hleft := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    (E := E) (n := n + 1) (hZ := hZ) (T := T) (d := q + 1)
    (fun j => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
      (n + 1) hR hZ
      (universalPDDerivation
        (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
        (TruncatedWittVector.truncVerschiebung n (g j))))
  have hleft' :
      (rawFactorPositiveDegree_imageTargetCanonical
        (p := p) (R := R) (S := S) E (n + 1) hR hZ T q) u =
        (E.levelOf (n + 1)).mulOrdered (q + 1) (fun j =>
          rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
            E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
            (T.pd (n + 1))
            (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
              (TruncatedWittVector.truncVerschiebung n (g j)))) := by
    change rawFactorPositiveDegree_imageTargetAny E (n + 1) hZ T (q + 1) u = _
    convert hleft using 1 <;>
      simp [u, rawGen, rawPDLevel, frobPDiffToCanonicalTarget_apply] <;> rfl
  rw [hleft']
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  let u₀ : (rawPDLevel p hR hZ n).P (q + 1) := by
    simpa only [rawPDLevel] using
      (rawGen (p := p) (R := R) (S := S) hR hZ n q g)
  have hright :
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun (q + 1)
          (evalRawLevel p hR hZ n (q + 1) (.gen g)) =
        (E.levelOf n).mulOrdered (q + 1) (fun j =>
          rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
            E n hZ (T.relative n) (T.central n) (T.pd n)
            (universalPDDerivation
              (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j))) := by
    change rawFactorPositiveDegree_imageTargetCanonical
      (p := p) (R := R) (S := S) E n hR hZ T q u₀ = _
    have hr := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
      (E := E) (n := n) (hZ := hZ) (T := T) (d := q + 1)
      (fun j => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        n hR hZ
        (universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j)))
    change rawFactorPositiveDegree_imageTargetAny E n hZ T (q + 1) u₀ = _
    convert hr using 1 <;>
      simp [u₀, rawGen, rawPDLevel, frobPDiffToCanonicalTarget_apply] <;> rfl
  rw [hright]
  let hRelN : E.IsRelativeOverWitt n := T.relative n
  let hCentN : E.HasCentralScalars n := T.central n
  let hPDN : E.IsPDOnVerschiebung n hZ := T.pd n
  let hRelS : E.IsRelativeOverWitt (n + 1) := T.relative (n + 1)
  let hCentS : E.HasCentralScalars (n + 1) := T.central (n + 1)
  let hPDS : E.IsPDOnVerschiebung (n + 1) hZ := T.pd (n + 1)
  let fS : TruncatedWittVector p (n + 1) S → E.P (n + 1) 1 := fun x =>
    E.d (E.scalar (n + 1) x)
  let fN : TruncatedWittVector p n S → E.P n 1 := fun x =>
    E.d (E.scalar n x)
  have hf : ∀ x : TruncatedWittVector p n S,
      E.F (fS (TruncatedWittVector.truncVerschiebung n x)) = fN x := by
    intro x
    dsimp [fS, fN]
    rw [← E.V_scalar]
    exact E.FdV (E.scalar n x)
  have hF : ∀ (k : ℕ) (v : Fin (k + 1) → TruncatedWittVector p n S),
      E.F ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
        fS (TruncatedWittVector.truncVerschiebung n (v j)))) =
      (E.levelOf n).mulOrdered (k + 1) (fun j => fN (v j)) := by
    intro k v
    dsimp [FVProComplex.levelOf]
    induction k with
    | zero =>
        change E.F (fS (TruncatedWittVector.truncVerschiebung n
          (v ⟨0, Nat.zero_lt_one⟩))) = fN (v ⟨0, Nat.zero_lt_one⟩)
        exact hf (v ⟨0, Nat.zero_lt_one⟩)
    | succ k ih =>
        change E.F (E.mul (fS (TruncatedWittVector.truncVerschiebung n
          (v ⟨0, by omega⟩)))
          (show E.P (n + 1) (k + 1) from
            (E.levelOf (n + 1)).mulOrdered (k + 1) (fun j =>
              fS (TruncatedWittVector.truncVerschiebung n (v j.succ))))) =
          E.mul (fN (v ⟨0, by omega⟩))
            (show E.P n (k + 1) from
              (E.levelOf n).mulOrdered (k + 1) (fun j => fN (v j.succ)))
        rw [E.F_mul, hf]
        exact congrArg (fun z => E.mul (fN (v ⟨0, by omega⟩)) z)
          (ih (fun j => v j.succ))
  have hFq := hF q g
  let η : E.P (n + 1) (q + 1) :=
    (E.levelOf (n + 1)).mulOrdered (q + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
        E (n + 1) hZ hRelS hCentS hPDS
        (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
          (TruncatedWittVector.truncVerschiebung n (g j))))
  let ξ : E.P n (q + 1) :=
    (E.levelOf n).mulOrdered (q + 1) (fun j =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
        E n hZ hRelN hCentN hPDN
        (universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g j)))
  change (TruncatedWittVector.truncVerschiebung n c) • η = E.V (c • ξ)
  have hFq' : E.F η = ξ := by
    simpa only [η, ξ, fS, fN, rawFactorDegreeOneLinear_apply] using hFq
  calc
    (TruncatedWittVector.truncVerschiebung n c) • η =
        E.mul (E.scalar (n + 1) (TruncatedWittVector.truncVerschiebung n c)) η := by
      exact (E.scalar_mul' (n := n + 1) (i := q + 1)
        (TruncatedWittVector.truncVerschiebung n c) η).symm
    _ = E.mul (E.V (E.scalar n c)) η := by rw [E.V_scalar]
    _ = E.V (E.mul (E.scalar n c) (E.F η)) := by
      exact (E.proj (n := n) (i := 0) (j := q + 1)
        (E.scalar n c) η).symm
    _ = E.V (E.mul (E.scalar n c) ξ) := by rw [hFq']
    _ = E.V (c • ξ) := by rw [E.scalar_mul']

/-- The degree-zero coefficient case of the image-relative recursive
Verschiebung comparison. -/
theorem rawFactorHom_imageTarget_VexprAcc_coeff
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c b : TruncatedWittVector p n S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun 0
        (evalRawLevel p hR hZ (n + 1) 0
          (VexprAcc p 0 c (.coeff b))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun 0
          (evalRawLevel p hR hZ n 0 (.coeff b))) := by
  change E.scalar (n + 1)
      (TruncatedWittVector.truncVerschiebung n (c * b)) =
    E.V (c • E.scalar n b)
  rw [← E.scalar_mul' (n := n) (i := 0) c (E.scalar n b),
    E.scalar_mul, E.V_scalar]

/-- Zero is preserved by the image-relative recursive Verschiebung
comparison in every degree. -/
theorem rawFactorHom_imageTarget_VexprAcc_zero
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c : TruncatedWittVector p n S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.zero))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i (.zero))) := by
  change rawFactorToFun_imageTarget E (n + 1) hR hZ T i 0 =
    E.V (c • rawFactorToFun_imageTarget E n hR hZ T i 0)
  rw [rawFactorToFun_imageTarget_zero,
    rawFactorToFun_imageTarget_zero, smul_zero]
  exact E.V_zero.symm

/-- Negation step for the image-relative recursive Verschiebung comparison. -/
theorem rawFactorHom_imageTarget_VexprAcc_neg
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a)) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i a))) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.neg a))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i (.neg a))) := by
  change (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
      (-(evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a))) = _
  rw [(rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).map_neg, ha]
  rw [evalRawLevel_neg,
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).map_neg, smul_neg]
  exact (FVProComplex.V_neg p E (n := n) (i := i)
    (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun i (evalRawLevel p hR hZ n i a))).symm

/-- Scalar-multiplication step for the image-relative recursive
Verschiebung comparison. -/
theorem rawFactorHom_imageTarget_VexprAcc_smul
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c d : TruncatedWittVector p n S)
    (a : RawFormExpr p R S n i)
    (ha : (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a)) =
      E.V ((c * d) • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i a))) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.smul d a))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i (.smul d a))) := by
  change (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
      (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i (c * d) a)) = _
  rw [ha, evalRawLevel_smul,
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).map_smul, smul_smul]

/-- Addition step for the image-relative recursive Verschiebung comparison. -/
theorem rawFactorHom_imageTarget_VexprAcc_add
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c : TruncatedWittVector p n S)
    (a b : RawFormExpr p R S n i)
    (ha : (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a)) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i a)))
    (hb : (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b)) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i b))) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c (.add a b))) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i (.add a b))) := by
  change (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
      (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c a) +
        evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c b)) = _
  rw [(rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).map_add, ha, hb,
    evalRawLevel_add,
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).map_add, smul_add]
  exact (E.V_add _ _).symm

/-- The image-relative raw factor intertwines the weighted recursive
Verschiebung expression on every raw form. -/
theorem rawFactorHom_imageTarget_VexprAcc_factor
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (c : TruncatedWittVector p n S)
    (e : RawFormExpr p R S n i) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (VexprAcc p i c e)) =
      E.V (c • (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i e)) := by
  induction e generalizing c with
  | zero =>
      exact rawFactorHom_imageTarget_VexprAcc_zero E n _ hR hZ T c
  | add a b iha ihb =>
      exact rawFactorHom_imageTarget_VexprAcc_add E n _ hR hZ T c a b
        (iha c) (ihb c)
  | neg a iha =>
      exact rawFactorHom_imageTarget_VexprAcc_neg E n _ hR hZ T c a (iha c)
  | smul d a iha =>
      exact rawFactorHom_imageTarget_VexprAcc_smul E n _ hR hZ T c d a
        (iha (c * d))
  | coeff b =>
      exact rawFactorHom_imageTarget_VexprAcc_coeff E n hR hZ T c b
  | @gen q g =>
      exact rawFactorHom_imageTarget_VexprAcc_gen E n q hR hZ T c g

/-- The unweighted Verschiebung-expression identity for the image-relative
raw factor. -/
theorem rawFactorHom_imageTarget_Vexpr
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (e : RawFormExpr p R S n i) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) =
      E.V ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i e)) := by
  simpa only [Vexpr, one_smul] using
    rawFactorHom_imageTarget_VexprAcc_factor E n i hR hZ T 1 e

/-- A commuting triangle at level `n` sends each genuine first-ideal seed to
zero using only the image-relative target conditions. -/
theorem rawFactorHom_imageTarget_stageVerschiebungSeed
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (e : RawFormExpr p R S n i)
    (he : (D.toPreviousLevelData).eval i e = 0) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) = 0 := by
  have hprev : D.factor.toFun i (evalRawLevel p hR hZ n i e) = 0 := by
    exact he
  have hraw :
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i e) = 0 := by
    rw [← htriangle i (evalRawLevel p hR hZ n i e), hprev, g.map_zero]
  rw [rawFactorHom_imageTarget_Vexpr (p := p) E n i hR hZ T e, hraw]
  change E.V (0 : E.P n i) = 0
  exact E.V_zero

/-- The image-relative raw comparison map kills the span of the genuine
first-stage Verschiebung seeds. -/
theorem rawFactorHom_imageTarget_stageVerschiebungSeeds
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x) :
    ∀ i x,
      x ∈ stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData i →
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun i x = 0 := by
  intro i x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨e, rfl⟩
      exact rawFactorHom_imageTarget_stageVerschiebungSeed
        (p := p) E n i hR hZ T D g htriangle e e.property
  | zero =>
      exact (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).map_zero
  | add x y _ _ hx hy =>
      rw [(rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).map_add, hx, hy, add_zero]
  | smul c x _ hx =>
      rw [(rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).map_smul, hx, smul_zero]

/-- The image-relative raw comparison kills the homogeneous DGA ideal
generated by the first-stage Verschiebung seeds. -/
theorem rawFactorHom_imageTarget_kills_stageVerschiebungIdeal
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x) :
    LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S) (n := n + 1)
      (rawPDLevel p hR hZ (n + 1))
      (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T) := by
  let C := rawPDLevel p hR hZ (n + 1)
  let seeds := stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T
  unfold LevelDGA.HomogeneousDGAIdeal.KillsIdeal
  intro i x hx
  change x ∈ I.carrier i at hx
  change LevelDGA.DGAIdealMember C seeds i x at hx
  have hdescent :
      f.toFun i x ∈ (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) (E.levelOf (n + 1))).carrier i := by
    apply LevelDGA.DGAIdealMember_descent seeds
      (LevelDGA.HomogeneousDGAIdeal.zeroIdeal
        (p := p) (S := S) (n := n + 1) (E.levelOf (n + 1)))
      (fun j y => f.toFun j y)
    · intro j a b
      exact f.map_add a b
    · intro _ c a
      exact f.map_smul c a
    · intro i j x y
      exact f.map_mul y x
    · intro j a
      exact f.map_d a
    · intro k y hy
      exact rawFactorHom_imageTarget_stageVerschiebungSeeds
        (p := p) E n hR hZ T D g htriangle k y hy
    · exact hx
  simpa [f, rawFactorHom_imageTarget,
    LevelDGA.HomogeneousDGAIdeal.zeroIdeal] using hdescent

/-- The first quotient factor for an arbitrary image-relative target. -/
noncomputable def rawFactorHom_imageTarget_overlineFactor
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x) :
    LevelDGA.Hom (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
      (E.levelOf (n + 1)) := by
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1)) I f
    (rawFactorHom_imageTarget_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle)

/-- The first image-relative quotient factor recovers the raw map after
precomposition with the quotient projection. -/
theorem rawFactorHom_imageTarget_overlineFactor_comp
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_imageTarget_overlineFactor (p := p) E n hR hZ T D g
      htriangle).toFun i
        ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x) =
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T)
    (rawFactorHom_imageTarget_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle) (i := i) x

/-- Uniqueness of the first image-relative quotient factor by
`quotientFactor_unique`. -/
theorem rawFactorHom_imageTarget_overlineFactor_unique
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (h : LevelDGA.Hom
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
      (E.levelOf (n + 1)))
    (hh : ∀ i (x : (rawPDLevel p hR hZ (n + 1)).P i),
      h.toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun i x) :
    ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      h.toFun i x =
        (rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g
          htriangle).toFun i x := by
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_unique
    (p := p) (S := S) (n := n + 1)
    (rawPDLevel p hR hZ (n + 1))
    (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData)
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T)
    (rawFactorHom_imageTarget_kills_stageVerschiebungIdeal
      (p := p) E n hR hZ T D g htriangle) h hh

/-- The image-relative first quotient factor sends the recursively defined
Verschiebung to the target Verschiebung. -/
theorem rawFactorHom_imageTarget_overlineFactor_stageV
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (i : ℕ) (x : D.level.P i) :
    (rawFactorHom_imageTarget_overlineFactor (p := p) E n hR hZ T D g
      htriangle).toFun i
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x) =
      E.V (g.toFun i x) := by
  let e := stageChooseExpr p hR hZ n i D.toPreviousLevelData x
  have he : D.toPreviousLevelData.eval i e = x :=
    stageChooseExpr_spec p hR hZ n i D.toPreviousLevelData x
  rw [stageVerschiebungMap_eq p hR hZ n i D.toPreviousLevelData e x he]
  unfold stageVgenClass
  have hfactor := rawFactorHom_imageTarget_overlineFactor_comp
    (p := p) E n hR hZ T D g htriangle i
    (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))
  have hfactor' :
      (rawFactorHom_imageTarget_overlineFactor (p := p) E n hR hZ T D g
        htriangle).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i
            (evalRaw p hR hZ (n + 1) i (Vexpr p i e))) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun i
          (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) := by
    convert hfactor using 1 <;> rfl
  rw [hfactor']
  have hv := rawFactorHom_imageTarget_Vexpr (p := p) E n i hR hZ T e
  have hv' :
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i
          (evalRaw p hR hZ (n + 1) i (Vexpr p i e)) =
        E.V ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun i (evalRawLevel p hR hZ n i e)) := by
    convert hv using 1 <;> rfl
  rw [hv']
  have hcomp :
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i (evalRawLevel p hR hZ n i e) = g.toFun i x := by
    rw [← htriangle i (evalRawLevel p hR hZ n i e)]
    rw [← D.eval_eq, he]
  rw [hcomp]

theorem rawFactorHom_imageTarget_frobenius
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun i
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun i x) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i x) := by
  cases i with
  | zero =>
      exact rawFactorHom_imageTarget_frobenius_degree_zero
        E n hR hZ T φ x
  | succ q =>
      exact rawFactorHom_imageTarget_frobenius_positive
        E n q hR hZ T φ x

/-- The representative Frobenius square for the image-relative raw map. -/
theorem rawFactorHom_imageTarget_stageFraw_frobenius
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ).map j x) =
      E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun j x) := by
  change g.toFun j (D.factor.toFun j
      ((rawFrobeniusAlgebraCross p hR hZ n φ).toFun j x)) = _
  rw [htriangle j]
  exact rawFactorHom_imageTarget_frobenius E n j hR hZ T φ x

/-- Frobenius compatibility descends through the first quotient for the
image-relative target interface. -/
theorem rawFactorHom_imageTarget_overlineFactor_frobenius
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ)
    (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            hR hZ D φ)).toFun j x) =
      E.F ((rawFactorHom_imageTarget_overlineFactor (p := p) E n hR hZ T D g
        htriangle).toFun j x) := by
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData Fdata.map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
      (p := p) (hR := hR) (hZ := hZ) (n := n) D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData Fdata hI
  let Fraw := StageFrobeniusAlgebraData.rawCross p hR hZ Fdata
  have hFbar : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      Fbar.toFun k (I.quotientHom.toFun k y) = Fraw.toFun k y := by
    intro k y
    exact LevelDGA.HomogeneousDGAIdeal.quotientFactorFrobeniusAlgebraCross_comp
      (p := p) (S := S) (n := n) I Fraw (by
        unfold LevelDGA.HomogeneousDGAIdeal.FrobeniusAlgebraCrossKillsIdeal
        intro i z hz
        exact hI z hz) y
  have hFraw : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      g.toFun k (Fraw.toFun k y) =
        E.F ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun k y) := by
    intro k y
    exact rawFactorHom_imageTarget_stageFraw_frobenius E n hR hZ T D g
      htriangle φ k y
  have hHraw : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      (rawFactorHom_imageTarget_overlineFactor (p := p) E n hR hZ T D g
        htriangle).toFun k (I.quotientHom.toFun k y) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun k y := by
    intro k y
    exact rawFactorHom_imageTarget_overlineFactor_comp E n hR hZ T D g
      htriangle k y
  exact levelDGAHom_frobenius_triangle_of_firstQuotient E n
    (rawPDLevel p hR hZ (n + 1)) I D.level Fbar Fraw
    (rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g htriangle) g
    (fun k y => (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun k y)
    hHraw hFbar hFraw j x

/-- The final quotient factor through both I and J for an arbitrary
image-relative target. -/
noncomputable def rawFactorHom_imageTarget_finalFactor
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n) :
    LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun)
      (E.levelOf (n + 1)) := by
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData Fdata.map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
      (p := p) (hR := hR) (hZ := hZ) (n := n) D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
    Fdata hI
  let f := rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g htriangle
  exact levelDGAHom_projectionFormulaFactor E n
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fbar.toFun f g
    (rawFactorHom_imageTarget_overlineFactor_stageV E n hR hZ T D g
      htriangle)
    (rawFactorHom_imageTarget_overlineFactor_frobenius E n hR hZ T D g
      htriangle φ)

/-- The final image-relative factor composed with the J projection recovers
the first-quotient factor. -/
theorem rawFactorHom_imageTarget_finalFactor_comp
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i) :
    (rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ)
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun i x) =
      (rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g
        htriangle).toFun i x := by
  let Vmap := stageVerschiebungMap p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData Fdata.map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
      (p := p) (hR := hR) (hZ := hZ) (n := n) D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
    Fdata hI
  let overline := stageOverlineLevel p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g htriangle
  let hV := rawFactorHom_imageTarget_overlineFactor_stageV E n hR hZ T D g
    htriangle
  let hF := rawFactorHom_imageTarget_overlineFactor_frobenius E n hR hZ T D g
    htriangle φ
  let hkill : LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S)
      (n := n + 1) overline (projectionFormulaIdeal p overline D.level Vmap
        Fbar.toFun) f :=
    levelDGAHom_kills_projectionFormulaIdeal E n overline D.level Vmap
      Fbar.toFun f g hV hF
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f hkill x

/-- The final image-relative factor, after both quotient projections,
recovers the map on the raw level. -/
theorem rawFactorHom_imageTarget_finalFactor_raw_comp
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ)
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)) =
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun i x := by
  rw [rawFactorHom_imageTarget_finalFactor_comp E n hR hZ T D g htriangle φ i]
  exact rawFactorHom_imageTarget_overlineFactor_comp E n hR hZ T D g
    htriangle i x

/-- The image-relative final factor carries the recursively defined
Verschiebung to the target. -/
theorem rawFactorHom_imageTarget_finalFactor_V
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (x : D.level.P i) :
    (rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ)
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun i
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)) =
      E.V (g.toFun i x) := by
  rw [rawFactorHom_imageTarget_finalFactor_comp E n hR hZ T D g htriangle φ i
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)]
  exact rawFactorHom_imageTarget_overlineFactor_stageV E n hR hZ T D g
    htriangle i x

/-- The image-relative final factor carries the recursive Frobenius square
after the J quotient. -/
theorem rawFactorHom_imageTarget_finalFactor_F
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun j x) =
      E.F ((rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun j
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ)
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun j x)) := by
  rw [rawFactorHom_imageTarget_finalFactor_comp E n hR hZ T D g htriangle φ j x]
  exact rawFactorHom_imageTarget_overlineFactor_frobenius E n hR hZ T D g
    htriangle φ j x

/-- Uniqueness of the image-relative final quotient factor, proved by the
universal property of the second homogeneous quotient. -/
theorem rawFactorHom_imageTarget_finalFactor_unique
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (h : LevelDGA.Hom
      (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun)
      (E.levelOf (n + 1)))
    (hh : ∀ i (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i),
      h.toFun i
          ((finalQuotHom p
            (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
            (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
            (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
              (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
                D.toPreviousLevelData { map := D.factor } φ)
              (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
                (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun i x) =
        (rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g
          htriangle).toFun i x) :
    ∀ i (x : (finalLevel p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
        D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).P i),
      h.toFun i x =
        (rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun i x := by
  let Vmap := stageVerschiebungMap p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData Fdata.map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
      (p := p) (hR := hR) (hZ := hZ) (n := n) D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
    Fdata hI
  let overline := stageOverlineLevel p hR hZ n D.toPreviousLevelData
  let f := rawFactorHom_imageTarget_overlineFactor E n hR hZ T D g htriangle
  let hV := rawFactorHom_imageTarget_overlineFactor_stageV E n hR hZ T D g
    htriangle
  let hF := rawFactorHom_imageTarget_overlineFactor_frobenius E n hR hZ T D g
    htriangle φ
  let hkill : LevelDGA.HomogeneousDGAIdeal.KillsIdeal (p := p) (S := S)
      (n := n + 1) overline (projectionFormulaIdeal p overline D.level Vmap
        Fbar.toFun) f :=
    levelDGAHom_kills_projectionFormulaIdeal E n overline D.level Vmap
      Fbar.toFun f g hV hF
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_unique
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f hkill h hh

/-- Naturality of the degree-one image-relative factor on the universal PD
differential. This is the generator-level restriction square needed to
transport the new exterior lift; it depends only on the exact ImageTarget
fields and the built-in restriction laws of the pro-complex. -/
theorem rawFactorDegreeOneLinear_imageTarget_restriction
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : TruncatedWittVector p (n + 1) S) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    letI : Algebra (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
      (T.relative n) (T.central n) (T.pd n)
      (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
        (restrictionOne p hR hZ n
          (universalPDDerivation (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x))) =
    E.R (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
      hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
      (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) (n + 1) hR hZ
        (universalPDDerivation (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x))) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
    canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  have hrestr := restrictionOne_d (p := p) (R := R) (S := S) hR hZ n x
  have hrestr' := congrArg
    (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ) hrestr
  let fLower := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n)
  let fUpper := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
    E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
  have hlin := congrArg fLower hrestr'
  have hlow := rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
    E n hZ (T.relative n) (T.central n) (T.pd n) (truncSHom p n x)
  have hupp := rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
    E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
    (T.pd (n + 1)) x
  have hUDlow :
      frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
        (universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (truncSHom p n x)) =
      universalPDDerivation (TruncatedWittVector p n R)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
        (truncSHom p n x) := by rfl
  have hUDupp :
      frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        (n + 1) hR hZ (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x) =
      universalPDDerivation (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x := by rfl
  have hlow' :
      fLower (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        n hR hZ (universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (truncSHom p n x))) = E.d (E.scalar n (truncSHom p n x)) := by
    rw [hUDlow]
    exact hlow
  have hupp' :
      fUpper (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        (n + 1) hR hZ (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x)) =
        E.d (E.scalar (n + 1) x) := by
    rw [hUDupp]
    exact hupp
  have hmid : E.d (E.scalar n (truncSHom p n x)) =
      E.R (E.d (E.scalar (n + 1) x)) := by
    have h1 : E.d (E.scalar n (truncSHom p n x)) =
        E.d (E.R (E.scalar (n + 1) x)) :=
      congrArg E.d (E.R_scalar n x).symm
    rw [h1]
    exact (E.R_d (E.scalar (n + 1) x)).symm
  have hlast : E.R (E.d (E.scalar (n + 1) x)) =
      E.R (fUpper (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        (n + 1) hR hZ (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x))) :=
    congrArg E.R hupp'.symm
  exact hlin.trans (hlow'.trans (hmid.trans hlast))

/-- Restriction compatibility for the image-relative factor on an exact
ordered wedge. The product compatibility is proved independently of target
alternation on arbitrary one-forms. -/
theorem rawFactorHom_imageTarget_restriction_exact
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (g : Fin (k + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun (k + 1)
        ((rawRestrictionCross p hR hZ n).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g)) =
      E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let v : Fin (k + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) n hZ := fun i =>
    frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
      (restrictionOne p hR hZ n (universalPDDerivation
        (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) (g i)))
  let w : Fin (k + 1) → canonicalTargetPDDifferential
      (p := p) (R := R) (S := S) (n + 1) hZ := fun i =>
    frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) (n + 1) hR hZ
      (universalPDDerivation (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) (g i))
  have hcross :
      (rawRestrictionCross p hR hZ n).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g) =
        exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1) v := by
    change restrictionTransport p hR hZ n k
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
        (fun i => universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) (g i))) = _
    rw [restrictionTransport_ιMulti]
    rfl
  have hfactorLo := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    E n hZ T (k + 1) v
  have hfactorHi := rawFactorPositiveDegree_imageTargetAny_comp_ιMulti
    E (n + 1) hZ T (k + 1) w
  have hdegree : ∀ i,
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n) (v i) =
      E.R (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
        E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
        (T.pd (n + 1)) (w i)) := by
    intro i
    exact rawFactorDegreeOneLinear_imageTarget_restriction
      E n hR hZ T (g i)
  have hmul : ∀ (d : ℕ) (z : Fin d → (E.levelOf (n + 1)).P 1),
      E.R ((E.levelOf (n + 1)).mulOrdered d z) =
        (E.levelOf n).mulOrdered d (fun i => E.R (z i)) := by
    intro d
    induction d using Nat.twoStepInduction with
    | zero =>
        intro z
        change E.R (E.one (n + 1)) = E.one n
        exact E.R_one n
    | one =>
        intro z
        simp [LevelDGA.mulOrdered]
    | more d ih0 ih1 =>
        intro z
        dsimp only [LevelDGA.mulOrdered]
        have hm := E.R_mul (z ⟨0, by omega⟩)
          ((E.levelOf (n + 1)).mulOrdered (d + 1) (fun i => z i.succ))
        have h' := hm.trans (congrArg
          (fun y => E.mul (E.R (z ⟨0, by omega⟩)) y)
          (ih1 (fun i => z i.succ)))
        convert h' using 1 <;> try rfl <;> try omega
  change rawFactorPositiveDegree_imageTargetAny (p := p) (R := R) (S := S)
      E n hZ T (k + 1) _ =
    E.R (rawFactorPositiveDegree_imageTargetAny (p := p) (R := R) (S := S)
      E (n + 1) hZ T (k + 1) _)
  rw [hcross]
  change rawFactorPositiveDegree_imageTargetAny E n hZ T (k + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1) v) =
    E.R (rawFactorPositiveDegree_imageTargetAny E (n + 1) hZ T (k + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1) w))
  have hproducts :
      (E.levelOf n).mulOrdered (k + 1) (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T.relative n) (T.central n) (T.pd n) (v i)) =
      E.R ((E.levelOf (n + 1)).mulOrdered (k + 1) (fun i =>
        rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
          (T.pd (n + 1)) (w i))) := by
    have hfactorEq :
        (fun i => rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E n hZ (T.relative n) (T.central n) (T.pd n) (v i)) =
        (fun i => E.R (rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
          E (n + 1) hZ (T.relative (n + 1)) (T.central (n + 1))
          (T.pd (n + 1)) (w i))) := by
      funext i
      exact hdegree i
    rw [hfactorEq]
    exact (hmul (k + 1) (fun i => rawFactorDegreeOneLinear
      (p := p) (R := R) (S := S) E (n + 1) hZ
      (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) (w i))).symm
  rw [hfactorLo, hfactorHi]
  exact hproducts

/-- Extend the image-relative restriction square from exact wedges to every
positive-degree raw form, using the exterior-power spanning theorem. -/
theorem rawFactorHom_imageTarget_restriction_positive
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P (k + 1)) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun (k + 1)
        ((rawRestrictionCross p hR hZ n).toFun (k + 1) x) =
      E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun (k + 1) x) := by
  let fLo := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E n hR hZ T
  let fHi := rawFactorHom_imageTarget (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T
  let r := rawRestrictionCross p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      ((rawPDLevel p hR hZ (n + 1)).P (k + 1))) := trivial
  have hspan := span_pdOmega_exact_eq_top
    (A := TruncatedWittVector p (n + 1) R)
    (B := TruncatedWittVector p (n + 1) S)
    (truncVerschiebungIdealPD (n + 1) hZ) k
  have htop' : x ∈ Submodule.span (TruncatedWittVector p (n + 1) S)
      (Set.range fun g : Fin (k + 1) → TruncatedWittVector p (n + 1) S =>
        exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
          (fun i => universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (n + 1) hZ) (g i))) := by
    rw [hspan]
    exact htop
  have hscalar (c : TruncatedWittVector p (n + 1) S)
      (z : E.P (n + 1) (k + 1)) :
      TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • E.R z = E.R (c • z) := by
    have h1 : TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • E.R z =
        E.mul (E.scalar n (TruncatedWittVector.truncate (p := p)
          (n := n) (m := n + 1) (Nat.le_succ n) c)) (E.R z) := by
      change _ = (E.levelOf n).mul ((E.levelOf n).scalar
        (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c)) (E.R z)
      exact ((E.levelOf n).scalar_mul' (i := k + 1)
        (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c) (E.R z)).symm
    have h2 : E.mul (E.scalar n (TruncatedWittVector.truncate (p := p)
          (n := n) (m := n + 1) (Nat.le_succ n) c)) (E.R z) =
        E.mul (E.R (E.scalar (n + 1) c)) (E.R z) := by
      rw [(E.R_scalar n c).symm]
    have h3 : E.mul (E.R (E.scalar (n + 1) c)) (E.R z) =
        E.R (E.mul (E.scalar (n + 1) c) z) := (E.R_mul _ _).symm
    have h4 : E.R (E.mul (E.scalar (n + 1) c) z) = E.R (c • z) :=
      congrArg E.R (E.scalar_mul' (n := n + 1) (i := k + 1) c z)
    exact h1.trans (h2.trans (h3.trans h4))
  refine Submodule.span_induction
    (p := fun y _ => fLo.toFun (k + 1) (r.toFun (k + 1) y) =
      E.R (fHi.toFun (k + 1) y)) ?_ ?_ ?_ ?_ htop'
  · rintro y ⟨g, rfl⟩
    exact rawFactorHom_imageTarget_restriction_exact E n k hR hZ T g
  · change fLo.toFun (k + 1) (r.toFun (k + 1) 0) = E.R (fHi.toFun (k + 1) 0)
    rw [r.map_zero, fLo.map_zero, fHi.map_zero]
    change (0 : E.P n (k + 1)) = E.R (0 : E.P (n + 1) (k + 1))
    exact E.R_zero.symm
  · intro y z _ _ hy hz
    rw [r.map_add, fLo.map_add, fHi.map_add, hy, hz]
    change E.R (fHi.toFun (k + 1) y) + E.R (fHi.toFun (k + 1) z) =
      E.R (fHi.toFun (k + 1) y + fHi.toFun (k + 1) z)
    exact (E.R_add _ _).symm
  · intro c y _ hy
    have hcross := r.map_smul c y
    have hleft := fLo.map_smul
      (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
        (Nat.le_succ n) c) (r.toFun (k + 1) y)
    have hright := fHi.map_smul c y
    have h1 : fLo.toFun (k + 1) (r.toFun (k + 1) (c • y)) =
        fLo.toFun (k + 1)
          (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
            (Nat.le_succ n) c • r.toFun (k + 1) y) := by
      exact congrArg (fLo.toFun (k + 1)) hcross
    have h2 : fLo.toFun (k + 1)
          (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
            (Nat.le_succ n) c • r.toFun (k + 1) y) =
        TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • fLo.toFun (k + 1) (r.toFun (k + 1) y) := hleft
    have h3 : TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • fLo.toFun (k + 1) (r.toFun (k + 1) y) =
        TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • E.R (fHi.toFun (k + 1) y) :=
      congrArg (fun a => TruncatedWittVector.truncate (p := p) (n := n)
        (m := n + 1) (Nat.le_succ n) c • a) hy
    have h4 : TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
          (Nat.le_succ n) c • E.R (fHi.toFun (k + 1) y) =
        E.R (c • fHi.toFun (k + 1) y) := hscalar c (fHi.toFun (k + 1) y)
    have h5 : E.R (c • fHi.toFun (k + 1) y) =
        E.R (fHi.toFun (k + 1) (c • y)) := congrArg E.R hright.symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Full raw restriction compatibility for the image-relative factor. -/
theorem rawFactorHom_imageTarget_restriction
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun i ((rawRestrictionCross p hR hZ n).toFun i x) =
    E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T).toFun i x) := by
  cases i with
  | zero => exact rawFactorHom_imageTarget_restriction_degree_zero E n hR hZ T x
  | succ k => exact rawFactorHom_imageTarget_restriction_positive E n k hR hZ T x

/-- Restriction compatibility of the image-relative final factor after both
quotient projections. -/
theorem rawFactorHom_imageTarget_finalFactor_R
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
      E n hR hZ T).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_imageTarget_finalFactor E n hR hZ T D g htriangle φ).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor } φ)
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              (p := p) (hR := hR) (hZ := hZ) (n := n) D φ)).toFun).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) := by
  rw [rawFactorHom_imageTarget_finalFactor_raw_comp E n hR hZ T D g
    htriangle φ i x]
  exact rawFactorHom_imageTarget_restriction E n i hR hZ T x

theorem rawFactorHom_restriction_exact
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ)
    (g : Fin (k + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
      T.toRelativeDRWTarget).toFun (k + 1)
        ((rawRestrictionCross p hR hZ n).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g)) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T.toRelativeDRWTarget).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g)) := by
  let T0 := T.toRelativeDRWTarget
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  change rawFactorPositiveDegreeCanonical (p := p) (R := R) (S := S)
      E n hR hZ T0 k
        ((rawRestrictionCross p hR hZ n).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g)) = _
  have hcross :
      (rawRestrictionCross p hR hZ n).toFun (k + 1)
          (rawExactWedge p (n + 1) k hR hZ g) =
        exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
          (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
            n hR hZ (restrictionOne p hR hZ n (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
              (g i)))) := by
    change restrictionTransport p hR hZ n k
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
        (fun i => universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
          (g i))) = _
    rw [restrictionTransport_ιMulti]
    congr 1
  rw [hcross]
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) :=
        canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
  change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T0
      (k + 1) _ = _
  rw [rawFactorPositiveDegreeAny_comp_ιMulti]
  change (E.levelOf n).mulOrdered (k + 1) (fun i =>
      rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T0.relative n) (T0.central n) (T0.pd n)
        (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
          (restrictionOne p hR hZ n
          (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
            (g i))))) = _
  have hdeg : ∀ (x : TruncatedWittVector p (n + 1) S),
      (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
          (T0.relative n) (T0.central n) (T0.pd n)
          (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
          (restrictionOne p hR hZ n
            (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x)))) =
        E.R (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1)
          hZ (T0.relative (n + 1)) (T0.central (n + 1)) (T0.pd (n + 1))
            (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
              (n + 1) hR hZ (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x))) := by
    intro x
    have hrestr := restrictionOne_d (p := p) (R := R) (S := S) hR hZ n x
    have hrestr' := congrArg
      (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ) hrestr
    let fLower := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E n hZ (T0.relative n) (T0.central n) (T0.pd n)
    let fUpper := rawFactorDegreeOneLinear (p := p) (R := R) (S := S)
      E (n + 1) hZ (T0.relative (n + 1)) (T0.central (n + 1)) (T0.pd (n + 1))
    have hlin := congrArg fLower hrestr'
    have hlow := rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E n hZ (T0.relative n) (T0.central n) (T0.pd n) (truncSHom p n x)
    have hupp := rawFactorDegreeOneLinear_apply (p := p) (R := R) (S := S)
      E (n + 1) hZ (T0.relative (n + 1)) (T0.central (n + 1))
      (T0.pd (n + 1)) x
    have hUDlow :
        frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
          (universalPDDerivation (TruncatedWittVector p n R)
            (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
            (truncSHom p n x)) =
        universalPDDerivation (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
          (truncSHom p n x) := by
      rfl
    have hUDupp :
        frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          (n + 1) hR hZ (universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x) =
        universalPDDerivation (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x := by
      rfl
    have hlow' :
        fLower (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S) n hR hZ
          (universalPDDerivation (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
              (truncSHom p n x))) = E.d (E.scalar n (truncSHom p n x)) := by
      rw [hUDlow]
      exact hlow
    have hupp' :
        fUpper (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
            (n + 1) hR hZ (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x)) =
          E.d (E.scalar (n + 1) x) := by
      rw [hUDupp]
      exact hupp
    -- Chain the four identities through fully explicit midpoints so that
    -- `Eq.trans` never has to resolve a metavariable middle term (roadmap
    -- 0B.0v, repair step 1).
    have hmid :
        E.d (E.scalar n (truncSHom p n x)) =
          E.R (E.d (E.scalar (n + 1) x)) := by
      have h1 : E.d (E.scalar n (truncSHom p n x)) =
          E.d (E.R (E.scalar (n + 1) x)) :=
        congrArg E.d (T.restriction_scalar n x).symm
      rw [h1]
      exact (E.R_d (E.scalar (n + 1) x)).symm
    have hlast :
        E.R (E.d (E.scalar (n + 1) x)) =
          E.R (fUpper (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
            (n + 1) hR hZ (universalPDDerivation
              (TruncatedWittVector p (n + 1) R)
              (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) x))) :=
      congrArg E.R hupp'.symm
    exact hlin.trans (hlow'.trans (hmid.trans hlast))
  have hmul : ∀ (d : ℕ) (v : Fin d → (E.levelOf (n + 1)).P 1),
      E.R ((E.levelOf (n + 1)).mulOrdered d v) =
        (E.levelOf n).mulOrdered d (fun i => E.R (v i)) := by
    intro d
    induction d using Nat.twoStepInduction with
    | zero =>
        intro v
        change E.R (E.one (n + 1)) = E.one n
        exact E.R_one n
    | one =>
        intro v
        simp [LevelDGA.mulOrdered]
    | more d ih0 ih1 =>
        intro v
        dsimp only [LevelDGA.mulOrdered]
        have hm := E.R_mul (v ⟨0, by omega⟩)
          ((E.levelOf (n + 1)).mulOrdered (d + 1)
            (fun i => v i.succ))
        have h' := hm.trans (congrArg (fun z => E.mul (E.R (v ⟨0, by omega⟩)) z)
          (ih1 (fun i => v i.succ)))
        convert h' using 1 <;> try rfl <;> try omega
  rw [rawFactorHom_apply]
  change _ = E.R (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T0 (k + 1) (rawExactWedge p (n + 1) k hR hZ g))
  change _ = E.R (rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
    E (n + 1) hR hZ T0 (k + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          (n + 1) hR hZ (universalPDDerivation
          (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ)
          (g i)))))
  rw [rawFactorPositiveDegreeAny_comp_ιMulti]
  have hh := hmul (k + 1) (fun i =>
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
      (T0.relative (n + 1)) (T0.central (n + 1)) (T0.pd (n + 1))
       (frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
        (n + 1) hR hZ (universalPDDerivation
        (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (p := p) (S := S) (n + 1) hZ) (g i))))
  rw [hh]
  congr 1
  funext i
  exact hdeg (g i)

theorem rawFactorHom_restriction_positive
    (E : FVProComplex.{v, v, w} p R S) (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P (k + 1)) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
      T.toRelativeDRWTarget).toFun (k + 1)
        ((rawRestrictionCross p hR hZ n).toFun (k + 1) x) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T.toRelativeDRWTarget).toFun (k + 1) x) := by
  let T0 := T.toRelativeDRWTarget
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      ((rawPDLevel p hR hZ (n + 1)).P (k + 1))) := trivial
  have hspan := span_pdOmega_exact_eq_top
    (A := TruncatedWittVector p (n + 1) R)
    (B := TruncatedWittVector p (n + 1) S)
    (truncVerschiebungIdealPD (n + 1) hZ) k
  have htop' : x ∈ Submodule.span (TruncatedWittVector p (n + 1) S)
      (Set.range fun g : Fin (k + 1) → TruncatedWittVector p (n + 1) S =>
        exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (k + 1)
          (fun i => universalPDDerivation
            (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (n + 1) hZ) (g i))) := by
    rw [hspan]
    exact htop
  refine Submodule.span_induction (p := fun y _ =>
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun (k + 1)
        ((rawRestrictionCross p hR hZ n).toFun (k + 1) y) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T0).toFun (k + 1) y)) ?_ ?_ ?_ ?_ htop'
  · rintro y ⟨g, rfl⟩
    exact rawFactorHom_restriction_exact E n k hR hZ T g
  · rw [(rawRestrictionCross p hR hZ n).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T0).map_zero]
    change (0 : E.P n (k + 1)) = E.R (0 : E.P (n + 1) (k + 1))
    exact E.R_zero.symm
  · intro y z _ _ hy hz
    rw [(rawRestrictionCross p hR hZ n).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T0).map_add,
      hy, hz]
    change E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T0).toFun (k + 1) y) +
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T0).toFun (k + 1) z) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T0).toFun (k + 1) y +
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T0).toFun (k + 1) z)
    exact (E.R_add _ _).symm
  · intro c y _ hy
    have hcross := (rawRestrictionCross p hR hZ n).map_smul c y
    have hcross' :
        (rawRestrictionCross p hR hZ n).toFun (k + 1) (c • y) =
          TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
            (Nat.le_succ n) c •
            (rawRestrictionCross p hR hZ n).toFun (k + 1) y := by
      exact hcross
    have hleft := LevelDGA.Hom.map_smul
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0)
      (TruncatedWittVector.truncate (p := p) (n := n) (m := n + 1)
        (Nat.le_succ n) c)
      ((rawRestrictionCross p hR hZ n).toFun (k + 1) y)
    have hright := LevelDGA.Hom.map_smul
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T0)
      c y
    have hs1 :
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun
            (k + 1) ((rawRestrictionCross p hR hZ n).toFun (k + 1) (c • y)) =
          (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun
            (k + 1) ((TruncatedWittVector.truncate (p := p) (n := n)
              (m := n + 1) (Nat.le_succ n) c) •
              (rawRestrictionCross p hR hZ n).toFun (k + 1) y) := by
      rw [hcross']
    have hs2 :
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun
            (k + 1) ((TruncatedWittVector.truncate (p := p) (n := n)
              (m := n + 1) (Nat.le_succ n) c) •
              (rawRestrictionCross p hR hZ n).toFun (k + 1) y) =
          (TruncatedWittVector.truncate (p := p) (n := n)
            (m := n + 1) (Nat.le_succ n) c) •
            (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun
              (k + 1) ((rawRestrictionCross p hR hZ n).toFun (k + 1) y) := by
      simpa [truncSHom] using hleft
    have hs3 :
        (TruncatedWittVector.truncate (p := p) (n := n)
          (m := n + 1) (Nat.le_succ n) c) •
            (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T0).toFun
              (k + 1) ((rawRestrictionCross p hR hZ n).toFun (k + 1) y) =
          (TruncatedWittVector.truncate (p := p) (n := n)
            (m := n + 1) (Nat.le_succ n) c) •
            E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y) := by
      congr 1
    have hs4 :
        (TruncatedWittVector.truncate (p := p) (n := n)
          (m := n + 1) (Nat.le_succ n) c) •
            E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y) =
          E.R (c • (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
            hR hZ T0).toFun (k + 1) y) := by
      rw [← (E.levelOf (n + 1)).scalar_mul' c]
      change (TruncatedWittVector.truncate (p := p) (n := n)
          (m := n + 1) (Nat.le_succ n) c) •
            E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y) =
        E.R (E.mul (E.scalar (n + 1) c)
          ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
            hR hZ T0).toFun (k + 1) y))
      rw [← E.scalar_mul']
      calc
        E.mul (E.scalar n (truncSHom p n c))
            (E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y)) =
          E.mul (E.R (E.scalar (n + 1) c))
            (E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y)) := by
                rw [T.restriction_scalar]
        _ = E.R (E.mul (E.scalar (n + 1) c)
            ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T0).toFun (k + 1) y)) :=
          (E.R_mul _ _).symm
    have hs5 :
        E.R (c • (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T0).toFun (k + 1) y) =
          E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
            hR hZ T0).toFun (k + 1) (c • y)) :=
      congrArg E.R hright.symm
    exact hs1.trans (hs2.trans (hs3.trans (hs4.trans hs5)))

theorem rawFactorHom_restriction
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
      T.toRelativeDRWTarget).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
        hR hZ T.toRelativeDRWTarget).toFun i x) := by
  cases i with
  | zero => exact rawFactorHom_restriction_degree_zero E n hR hZ T x
  | succ k => exact rawFactorHom_restriction_positive E n k hR hZ T x

theorem recursiveRestriction_factor_comp
    (n i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (recursiveRestrictionStep (p := p) (R := R) (S := S) hR hZ n).map.toFun i
        (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
          ((recursiveSuccessor_prev_level hR hZ n).trans
            (recursivePreviousLevel_succ_eq_stage hR hZ n)))
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x)) =
      (recursivePreviousFactor (p := p) (R := R) (S := S) hR hZ n).toFun i
        ((rawRestrictionCross p hR hZ n).toFun i x) := by
  have hsucc := recursiveSuccessor_prev_level hR hZ n
  have hstage := recursivePreviousLevel_succ_eq_stage hR hZ n
  have hcast :
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
        (hsucc.trans hstage))
        ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x) =
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hstage)
        (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsucc)
          ((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i x)) := by
    simp [cast_cast]
  rw [hcast, recursive_successor_factor_cast hR hZ n i x]
  exact (recursiveRestrictionStep (p := p) (R := R) (S := S) hR hZ n).comp i x

/-! This is the target-side induction package.  The triangle is stored as
data, rather than reconstructed from surjectivity later, because it is the
induction hypothesis needed to kill the next Verschiebung ideal. -/
structure RelativeDRWTargetFactorData
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ) (n : ℕ) where
  factor : LevelDGA.Hom (recursivePreviousLevelFactorData hR hZ n).level
      (E.levelOf n)
  triangle : ∀ j x,
    factor.toFun j ((recursivePreviousLevelFactorData hR hZ n).factor.toFun j x) =
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
        T.toRelativeDRWTarget).toFun j x

namespace RelativeDRWTargetFactorData

theorem transportedHom_toFun
    {n : ℕ} {C D F : LevelDGA p S n}
    (h : C = D) (f : LevelDGA.Hom C F) (i : ℕ) (x : C.P i) :
    (h ▸ f).toFun i (cast (congrArg (fun Q : LevelDGA p S n => Q.P i) h) x) =
      f.toFun i x := by
  cases h
  rfl

theorem levelCarrier_cast_cancel
    {n i : ℕ} {C D : LevelDGA p S n} (h : C = D) (x : D.P i) :
    cast (congrArg (fun Q : LevelDGA p S n => Q.P i) h)
      (cast (congrArg (fun Q : LevelDGA p S n => Q.P i) h.symm) x) = x := by
  cases h
  rfl

theorem factorData_cast_eq
    {n : ℕ}
    {A B : PreviousLevelFactorData p hR hZ n}
    {C : LevelDGA p S n}
    (h : A = B) (ha : A.level = C) (hb : B.level = C)
    (i : ℕ) (x : (rawPDLevel (R := R) p hR hZ n).P i) :
    cast (congrArg (fun Q : LevelDGA p S n => Q.P i) ha)
        (A.factor.toFun i x) =
      cast (congrArg (fun Q : LevelDGA p S n => Q.P i) hb)
        (B.factor.toFun i x) := by
  cases h
  rfl

variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
variable (E : FVProComplex.{v, v, w} p R S)
variable (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ)

noncomputable def assembledLevelEq (n : ℕ) :
    (recursivePreviousLevelFactorData hR hZ n).level =
      relativeDRWLevel hR hZ n := by
  let D := recursivePreviousLevelFactorData hR hZ n
  change D.level = recursivePreviousLevel hR hZ n
  have h1 := recursiveData_prev_factorData hR hZ n
  have h2 := recursiveData_prev_level hR hZ n
  calc
    D.level = (recursiveDegreeOneSuccessorData hR hZ n).prev.level := by
      rw [h1]
    _ = recursivePreviousLevel hR hZ n := h2

theorem recursiveFactor_carrier_eq_relativeDRWComplex (n i : ℕ) :
    ((recursiveDegreeOneSuccessorData hR hZ n).prev.level).P i =
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i := by
  change ((recursiveDegreeOneSuccessorData hR hZ n).prev.level).P i =
    (relativeDRWLevel hR hZ n).P i
  exact congrArg (fun C : LevelDGA p S n => C.P i)
    (recursiveData_prev_level hR hZ n)

theorem recursiveFactor_cast_to_relativeDRWComplex (n i : ℕ)
    (z : (rawPDLevel p hR hZ n).P i) :
    cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
        (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z) =
      (recursivePreviousFactor hR hZ n).toFun i z := by
  have hRec := recursiveData_prev_level hR hZ n
  have hp := recursive_previous_factor_cast hR hZ n i z
  have hcast := cast_level_symm_of_eq hRec.symm
    ((recursivePreviousFactor hR hZ n).toFun i z)
    (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z) hp
  have hP_eq :
      recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i =
        congrArg (fun C : LevelDGA p S n => C.P i) hRec := Subsingleton.elim _ _
  simpa [hP_eq, relativeDRWComplex] using hcast

/-! A quotient-map extensionality lemma used by the global coherence proof.
It deliberately works with the actual levelwise `LevelDGA.Hom` API: equality
of two maps out of a quotient is checked after precomposition with the
surjective quotient map, so no quotient representative is chosen in the
construction itself. -/
theorem levelHom_ext_of_surjective
    {n : ℕ} {C Q D : LevelDGA p S n}
    (q : LevelDGA.Hom C Q)
    (hq : ∀ i, Function.Surjective (q.toFun i))
    (f g : LevelDGA.Hom Q D)
    (h : ∀ i (x : C.P i),
      f.toFun i (q.toFun i x) = g.toFun i (q.toFun i x)) :
    f = g := by
  apply LevelDGA.Hom.ext
  intro i y
  rcases hq i y with ⟨x, rfl⟩
  exact h i x

noncomputable def zero : RelativeDRWTargetFactorData hR hZ E T 0 where
  factor := rawFactorHom (p := p) (R := R) (S := S) E 0 hR hZ
    T.toRelativeDRWTarget
  triangle := by
    intro j x
    rfl

/- The successor constructor is deliberately stated separately from the
recursive family.  This makes its two quotient compositions visible in the
proof term and gives Lean a small target for elaboration. -/
noncomputable def succ
    {n : ℕ}
     (prev : RelativeDRWTargetFactorData hR hZ E T n) :
     RelativeDRWTargetFactorData hR hZ E T (n + 1) := by
  let D := recursivePreviousLevelFactorData hR hZ n
  let φ := frobeniusDegreeOneData' hR hZ n
  let g : D.level.Hom (E.levelOf n) := prev.factor
  let htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
          T.toRelativeDRWTarget).toFun j x := by
    intro j x
    simpa [g, D] using prev.triangle j x
  let q := rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T.toRelativeDRWTarget D g htriangle φ
  refine {
    factor := q
    triangle := ?_
    }
  intro j x
  let qI := stageOverlineQuotHom p hR hZ n D.toPreviousLevelData
  have hfinal := rawFactorHom_finalFactor_ofDegreeOne_comp E n hR hZ T.toRelativeDRWTarget D g htriangle φ j
    (qI.toFun j x)
  have hover := rawFactorHom_overlineFactor_comp E n hR hZ T.toRelativeDRWTarget D g htriangle j
    x
  exact hfinal.trans hover

noncomputable def all :
    (n : ℕ) → RelativeDRWTargetFactorData hR hZ E T n
  | 0 => zero hR hZ E T
  | n + 1 => succ hR hZ E T (all n)

theorem all_succ_factor_eq_finalFactor (n : ℕ) :
    (all hR hZ E T (n + 1)).factor =
      rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T.toRelativeDRWTarget
        (recursivePreviousLevelFactorData hR hZ n)
        (all hR hZ E T n).factor
        (fun j x => (all hR hZ E T n).triangle j x)
        (frobeniusDegreeOneData' hR hZ n) := by
  rfl

/-! ## Exact-category recursion

The levelwise image-relative factor above already supports the two quotient
steps without a target alternation hypothesis.  Package its recursive
predecessor induction separately from the legacy global assembly so that the
remaining transport obligations are explicit and can be discharged without
converting `PaperObject` back to `PaperTarget`.
-/

structure RelativeDRWImageTargetFactorData
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ) (n : ℕ) where
  factor : LevelDGA.Hom (recursivePreviousLevelFactorData hR hZ n).level
      (E.levelOf n)
  triangle : ∀ j x,
    factor.toFun j ((recursivePreviousLevelFactorData hR hZ n).factor.toFun j x) =
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S) E n hR hZ T).toFun j x

namespace RelativeDRWImageTargetFactorData

variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
variable (E : FVProComplex.{v, v, w} p R S)
variable (T : FVProComplex.RelativeDRWImageTarget E hZ)

noncomputable def zero : RelativeDRWImageTargetFactorData hR hZ E T 0 where
  factor := rawFactorHom_imageTarget (p := p) (R := R) (S := S) E 0 hR hZ T
  triangle := by
    intro j x
    rfl

noncomputable def succ
    {n : ℕ}
    (prev : RelativeDRWImageTargetFactorData hR hZ E T n) :
    RelativeDRWImageTargetFactorData hR hZ E T (n + 1) := by
  let D := recursivePreviousLevelFactorData hR hZ n
  let φ := frobeniusDegreeOneData' hR hZ n
  let g : D.level.Hom (E.levelOf n) := prev.factor
  have htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun j x := by
    intro j x
    simpa [g, D] using prev.triangle j x
  let q := rawFactorHom_imageTarget_finalFactor E n hR hZ T D g
    htriangle φ
  refine ⟨q, ?_⟩
  intro j x
  let qI := stageOverlineQuotHom p hR hZ n D.toPreviousLevelData
  have hfinal := rawFactorHom_imageTarget_finalFactor_comp
    E n hR hZ T D g htriangle φ j (qI.toFun j x)
  have hover := rawFactorHom_imageTarget_overlineFactor_comp
    E n hR hZ T D g htriangle j x
  exact hfinal.trans hover

noncomputable def all : (n : ℕ) → RelativeDRWImageTargetFactorData hR hZ E T n
  | 0 => zero hR hZ E T
  | n + 1 => succ hR hZ E T (all n)

theorem all_succ_factor_eq_finalFactor (n : ℕ) :
    (all hR hZ E T (n + 1)).factor =
      rawFactorHom_imageTarget_finalFactor E n hR hZ T
        (recursivePreviousLevelFactorData hR hZ n)
        (all hR hZ E T n).factor
        (fun j x => (all hR hZ E T n).triangle j x)
        (frobeniusDegreeOneData' hR hZ n) := by
  rfl

/-- The recursive image-relative factor is unique from its commuting
triangle: the predecessor quotient map is degreewise surjective. -/
theorem factor_unique {n : ℕ}
    (A B : RelativeDRWImageTargetFactorData hR hZ E T n) :
    A.factor = B.factor := by
  apply levelHom_ext_of_surjective
    (recursivePreviousLevelFactorData hR hZ n).factor
    (recursivePreviousLevelFactorData hR hZ n).factor_surjective
  intro i x
  exact (A.triangle i x).trans (B.triangle i x).symm

end RelativeDRWImageTargetFactorData

/-! Globalize the exact-category recursive factors levelwise. These maps have
the same source carriers as the legacy assembly, but their construction and
their raw comparison triangles stay entirely image-relative. -/

namespace RelativeDRWImageTargetGlobal

variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
variable (E : FVProComplex.{v, v, w} p R S)
variable (T : FVProComplex.RelativeDRWImageTarget E hZ)

theorem assembledLevelEq (n : ℕ) :
    (recursivePreviousLevelFactorData hR hZ n).level = relativeDRWLevel hR hZ n := by
  let D := recursivePreviousLevelFactorData hR hZ n
  change D.level = recursivePreviousLevel hR hZ n
  have h1 := recursiveData_prev_factorData hR hZ n
  have h2 := recursiveData_prev_level hR hZ n
  calc
    D.level = (recursiveDegreeOneSuccessorData hR hZ n).prev.level := by rw [h1]
    _ = recursivePreviousLevel hR hZ n := h2

noncomputable def factorAtLevel (n : ℕ) :
    LevelDGA.Hom (relativeDRWLevel hR hZ n) (E.levelOf n) :=
  (assembledLevelEq hR hZ n) ▸
    (RelativeDRWImageTargetFactorData.all hR hZ E T n).factor

def factorToFun (n i : ℕ) :
    (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i → E.P n i :=
  fun x => (factorAtLevel hR hZ E T n).toFun i x

theorem factorToFun_on_factor (n i : ℕ)
    (x : (rawPDLevel p hR hZ n).P i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
        (cast (congrArg (fun C : LevelDGA p S n => C.P i)
          (assembledLevelEq hR hZ n))
          ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)) =
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i x := by
  change (factorAtLevel hR hZ E T n).toFun i
      (cast (congrArg (fun C : LevelDGA p S n => C.P i)
        (assembledLevelEq hR hZ n))
        ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)) = _
  exact (RelativeDRWTargetFactorData.transportedHom_toFun
      (assembledLevelEq hR hZ n)
      (RelativeDRWImageTargetFactorData.all hR hZ E T n).factor i
      ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)).trans
    ((RelativeDRWImageTargetFactorData.all hR hZ E T n).triangle i x)

theorem factorToFun_on_recursivePreviousFactor (n i : ℕ)
    (x : (rawPDLevel p hR hZ n).P i) :
    factorToFun hR hZ E T n i ((recursivePreviousFactor hR hZ n).toFun i x) =
      (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
        E n hR hZ T).toFun i x := by
  let D := recursivePreviousLevelFactorData hR hZ n
  let N := (recursiveDegreeOneSuccessorData hR hZ n).prev
  have hND : N = D := recursiveData_prev_factorData hR hZ n
  have hNS : N.level = recursivePreviousLevel hR hZ n :=
    recursiveData_prev_level hR hZ n
  have hDL := assembledLevelEq hR hZ n
  have hcast :
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hDL)
          (D.factor.toFun i x) =
        (recursivePreviousFactor hR hZ n).toFun i x := by
    have hc := RelativeDRWTargetFactorData.factorData_cast_eq hND hNS hDL i x
    have hp := recursive_previous_factor_cast hR hZ n i x
    have hp' := congrArg
      (fun y : N.level.P i =>
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hNS) y) hp
    have hrec :
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hNS)
            (N.factor.toFun i x) =
          (recursivePreviousFactor hR hZ n).toFun i x := by
      simpa [N, cast_cast] using hp'.symm
    exact hc.symm.trans hrec
  have hval := factorToFun_on_factor hR hZ E T n i x
  exact (congrArg (factorToFun hR hZ E T n i) hcast).symm.trans hval

end RelativeDRWImageTargetGlobal

noncomputable def assembledFactorAtLevel
    (n : ℕ) :
    LevelDGA.Hom (relativeDRWLevel hR hZ n) (E.levelOf n) :=
  (assembledLevelEq hR hZ n) ▸ (all hR hZ E T n).factor

noncomputable def assembledFactorToFun
    (n i : ℕ) :
    (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i →
      E.P n i :=
  fun x => (assembledFactorAtLevel hR hZ E T n).toFun i x

theorem assembledFactorToFun_map_add
    (n i : ℕ) (x y : (relativeDRWComplex (p := p) (R := R) (S := S)
      hR hZ).P n i) :
    assembledFactorToFun hR hZ E T n i (x + y) =
      assembledFactorToFun hR hZ E T n i x +
        assembledFactorToFun hR hZ E T n i y := by
  unfold assembledFactorToFun
  exact (assembledFactorAtLevel hR hZ E T n).map_add _ _

theorem assembledFactorToFun_map_mul
    (n i j : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i)
    (y : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n j) :
    assembledFactorToFun hR hZ E T n (j + i)
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).mul x y) =
      E.mul (assembledFactorToFun hR hZ E T n i x)
        (assembledFactorToFun hR hZ E T n j y) := by
  unfold assembledFactorToFun
  exact (assembledFactorAtLevel hR hZ E T n).map_mul x y

theorem assembledFactorToFun_map_one
    (n : ℕ) :
    assembledFactorToFun hR hZ E T n 0
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).one n) =
      E.one n := by
  unfold assembledFactorToFun
  exact (assembledFactorAtLevel hR hZ E T n).map_one

theorem assembledFactorToFun_map_d
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i) :
    assembledFactorToFun hR hZ E T n (i + 1)
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).d x) =
      E.d (assembledFactorToFun hR hZ E T n i x) := by
  unfold assembledFactorToFun
  exact (assembledFactorAtLevel hR hZ E T n).map_d x

theorem assembledFactorToFun_map_scalar
    (n : ℕ) (x : TruncatedWittVector p n S) :
    assembledFactorToFun hR hZ E T n 0
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).scalar n x) =
      E.scalar n x := by
  unfold assembledFactorToFun
  exact (assembledFactorAtLevel hR hZ E T n).map_scalar x

theorem assembledFactorToFun_on_factor
    (n i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    assembledFactorToFun hR hZ E T n i
        (cast (congrArg (fun C : LevelDGA p S n => C.P i)
          (assembledLevelEq hR hZ n))
          ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)) =
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
        T.toRelativeDRWTarget).toFun i x := by
  change (assembledFactorAtLevel hR hZ E T n).toFun i
      (cast (congrArg (fun C : LevelDGA p S n => C.P i)
        (assembledLevelEq hR hZ n))
        ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)) = _
  exact (transportedHom_toFun (assembledLevelEq hR hZ n)
      (all hR hZ E T n).factor i
        ((recursivePreviousLevelFactorData hR hZ n).factor.toFun i x)).trans
    ((all hR hZ E T n).triangle i x)

theorem assembledFactorToFun_on_recursivePreviousFactor
    (n i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    assembledFactorToFun hR hZ E T n i
        ((recursivePreviousFactor hR hZ n).toFun i x) =
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
        T.toRelativeDRWTarget).toFun i x := by
  let D := recursivePreviousLevelFactorData hR hZ n
  let N := (recursiveDegreeOneSuccessorData hR hZ n).prev
  have hND : N = D := recursiveData_prev_factorData hR hZ n
  have hNS : N.level = recursivePreviousLevel hR hZ n :=
    recursiveData_prev_level hR hZ n
  have hDL : D.level = relativeDRWLevel hR hZ n :=
    assembledLevelEq hR hZ n
  have hcast :
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hDL)
          (D.factor.toFun i x) =
        (recursivePreviousFactor hR hZ n).toFun i x := by
    have hc := factorData_cast_eq hND hNS hDL i x
    have hp := recursive_previous_factor_cast hR hZ n i x
    have hp' := congrArg
      (fun y : N.level.P i =>
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hNS) y) hp
    have hrec :
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hNS)
            (N.factor.toFun i x) =
          (recursivePreviousFactor hR hZ n).toFun i x := by
      simpa [N, cast_cast] using hp'.symm
    exact hc.symm.trans hrec
  have hval := assembledFactorToFun_on_factor hR hZ E T n i x
  have hv := congrArg (assembledFactorToFun hR hZ E T n i) hcast
  exact hv.symm.trans hval

theorem recursiveFactor_frobenius_comp
    (n i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (recursiveEdgeExtension hR hZ n).toFun i
        ((recursivePreviousFactor hR hZ (n + 1)).toFun i x) =
      (recursivePreviousFactor hR hZ n).toFun i
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
          (frobeniusDegreeOneData' hR hZ n)).toFun i x) := by
  let data := recursiveDegreeOneSuccessorData hR hZ n
  let D := recursivePreviousLevelFactorData hR hZ n
  let qI := stageOverlineQuotHom p hR hZ n data.stage.prev
  have hD : D.level = data.stage.prev.level := by
    have h0 : D.level = data.prev.level := by
      have hh := congrArg (fun X => X.level)
        (recursiveData_prev_factorData hR hZ n)
      exact hh.symm
    exact h0.trans
      (data.stage_prev_level_eq hR hZ).symm
  have hfinal := frobeniusFinalAlgebraCross_comp_mk
    (p := p) (S := S)
    (stageOverlineLevel p hR hZ n data.stage.prev)
    data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I).toFun
    (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I)
    data.stage.Fbar_kills_J (qI.toFun i x)
  have hover := stageFrobeniusOverline_comp_mk
    (p := p) (hR := hR) (hZ := hZ) n i data.stage.prev
    data.stage.Fraw.map
    data.stage.Fraw_sub
    data.stage.Fraw_kills_I x
  have hraw :
      (algebraFrobeniusAt hR hZ n data.stage).toFun i
          ((algebraFinalQuotHom hR hZ n data.stage).toFun i x) =
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hD)
          (D.factor.toFun i
          ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
            (frobeniusDegreeOneData' hR hZ n)).toFun i x)) := by
    have hh := hfinal.trans hover
    have hmap : data.stage.Fraw.map i x =
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hD)
          (D.factor.toFun i
          ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
            (frobeniusDegreeOneData' hR hZ n)).toFun i x)) := by
      cases n with
      | zero => rfl
      | succ n => rfl
    exact hh.trans hmap
  let hA := recursivePreviousLevel_succ_eq_stage hR hZ n
  let hB := recursivePreviousLevel_eq_stage_prev hR hZ n
  have hfactor :
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hA)
          ((recursivePreviousFactor hR hZ (n + 1)).toFun i x) =
        (algebraFinalQuotHom hR hZ n data.stage).toFun i x := by
    cases n <;> rfl
  have hraw' := congrArg
    (fun y : data.stage.prev.level.P i =>
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hB.symm) y) hraw
  rw [← hfactor] at hraw'
  have hprev :
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hB.symm)
          (cast (congrArg (fun C : LevelDGA p S n => C.P i) hD)
            (D.factor.toFun i
              ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
                (frobeniusDegreeOneData' hR hZ n)).toFun i x))) =
        (recursivePreviousFactor hR hZ n).toFun i
          ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
            (frobeniusDegreeOneData' hR hZ n)).toFun i x) := by
    let A := (recursiveDegreeOneSuccessorData hR hZ n).prev
    have hAD : A = D := recursiveData_prev_factorData hR hZ n
    have ha : A.level = data.stage.prev.level :=
      (recursiveData_prev_level hR hZ n).trans hB
    have hc := factorData_cast_eq hAD ha hD i
      ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
        (frobeniusDegreeOneData' hR hZ n)).toFun i x)
    rw [← hc]
    have hp := recursive_previous_factor_cast hR hZ n i
      ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
        (frobeniusDegreeOneData' hR hZ n)).toFun i x)
    have hp' := congrArg
      (fun z : A.level.P i =>
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hB.symm)
          (cast (congrArg (fun C : LevelDGA p S n => C.P i) ha) z)) hp.symm
    simpa [A, ha, hB, cast_cast] using hp'
  rw [hprev] at hraw'
  simpa [recursiveEdgeExtension, transportFrobeniusCross, hA, hB,
    recursivePreviousFactor, recursivePreviousLevel,
    recursiveDegreeOneInductiveExtension,
    DegreeOneInductiveExtension.ofSuccessor, data, qI, cast_cast] using hraw'

theorem factorToFun_map_F_on_recursivePreviousFactor
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (n i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).F
          ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) =
      E.F (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
        ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) := by
  change RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
      ((recursiveEdgeExtension hR hZ n).toFun i
        ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) = _
  rw [recursiveFactor_frobenius_comp hR hZ n i x]
  rw [RelativeDRWImageTargetGlobal.factorToFun_on_recursivePreviousFactor hR hZ E T n i
    ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
      (frobeniusDegreeOneData' hR hZ n)).toFun i x)]
  rw [RelativeDRWImageTargetGlobal.factorToFun_on_recursivePreviousFactor hR hZ E T (n + 1) i x]
  exact rawFactorHom_imageTarget_frobenius E n i hR hZ T
    (frobeniusDegreeOneData' hR hZ n) x

theorem assembledFactorToFun_map_F_on_recursivePreviousFactor
    (n i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    assembledFactorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).F
          ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) =
      E.F (assembledFactorToFun hR hZ E T (n + 1) i
        ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) := by
  change assembledFactorToFun hR hZ E T n i
      ((recursiveEdgeExtension hR hZ n).toFun i
        ((recursivePreviousFactor hR hZ (n + 1)).toFun i x)) = _
  rw [recursiveFactor_frobenius_comp hR hZ n i x]
  rw [assembledFactorToFun_on_recursivePreviousFactor hR hZ E T n i
    ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n
      (frobeniusDegreeOneData' hR hZ n)).toFun i x)]
  rw [assembledFactorToFun_on_recursivePreviousFactor hR hZ E T (n + 1) i x]
  exact rawFactorHom_imageTarget_frobenius E n i hR hZ
    (FVProComplex.RelativeDRWTarget.toImageTarget E hZ T.toRelativeDRWTarget)
    (frobeniusDegreeOneData' hR hZ n) x

theorem assembledFactorToFun_map_F_on_factor
    (n i : ℕ) (z : (rawPDLevel p hR hZ (n + 1)).P i) :
    assembledFactorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).F
          (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ (n + 1) i)
            (((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i) z))) =
      E.F (assembledFactorToFun hR hZ E T (n + 1) i
        (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ (n + 1) i)
          (((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i) z))) := by
  rw [recursiveFactor_cast_to_relativeDRWComplex hR hZ (n + 1) i z]
  exact assembledFactorToFun_map_F_on_recursivePreviousFactor
    hR hZ E T n i z

theorem recursiveFactor_surjective (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P (n + 1) i) :
    ∃ z : (rawPDLevel p hR hZ (n + 1)).P i,
      x = cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ (n + 1) i)
        (((recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev.factor.toFun i) z) := by
  let N := (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev
  let hP := recursiveFactor_carrier_eq_relativeDRWComplex hR hZ (n + 1) i
  let xN : N.level.P i := cast hP.symm x
  obtain ⟨z, hz⟩ := N.factor_surjective i xN
  refine ⟨z, ?_⟩
  calc
    x = cast hP xN := by simp [xN]
    _ = cast hP (N.factor.toFun i z) := congrArg (cast hP) hz.symm

theorem assembledFactorToFun_map_F
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P (n + 1) i) :
    assembledFactorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).F x) =
      E.F (assembledFactorToFun hR hZ E T (n + 1) i x) := by
  obtain ⟨z, hz⟩ := recursiveFactor_surjective hR hZ n i x
  rw [hz]
  exact assembledFactorToFun_map_F_on_factor hR hZ E T n i z

theorem recursiveEdgeV_to_finalQuotient (n i : ℕ)
    (x : (recursivePreviousLevel hR hZ n).P i) :
    cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      (recursivePreviousLevel_succ_eq_stage hR hZ n))
      (recursiveEdgeV hR hZ n i x) =
    algebraFinalVAt hR hZ (recursiveDegreeOneSuccessorData hR hZ n).stage i
      (cast (congrArg (fun C : LevelDGA p S n => C.P i)
        (recursivePreviousLevel_eq_stage_prev hR hZ n)) x) := by
  change cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      (recursivePreviousLevel_succ_eq_stage hR hZ n))
      (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
        (recursivePreviousLevel_succ_eq_stage hR hZ n).symm)
        (algebraFinalVAt hR hZ (recursiveDegreeOneSuccessorData hR hZ n).stage i
          (cast (congrArg (fun C : LevelDGA p S n => C.P i)
            (recursivePreviousLevel_eq_stage_prev hR hZ n)) x))) = _
  exact levelCarrier_cast_cancel
    (recursivePreviousLevel_succ_eq_stage hR hZ n) _

theorem recursivePreviousFactor_cast_to_stagePrev (n i : ℕ)
    (z : (rawPDLevel p hR hZ n).P i) :
    cast (congrArg (fun C : LevelDGA p S n => C.P i)
      (recursivePreviousLevel_eq_stage_prev hR hZ n))
      ((recursivePreviousFactor hR hZ n).toFun i z) =
    cast (congrArg (fun C : LevelDGA p S n => C.P i)
      ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ).symm)
      (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z) := by
  let hSP := (recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ
  have hRec := recursiveData_prev_level hR hZ n
  have hp := recursive_previous_factor_cast hR hZ n i z
  have hpath : recursivePreviousLevel_eq_stage_prev hR hZ n =
      hRec.symm.trans hSP.symm := Subsingleton.elim _ _
  have hp' := congrArg
    (cast (congrArg (fun C : LevelDGA p S n => C.P i) hSP.symm)) hp
  simpa [hpath, cast_cast] using hp'

theorem rawFactorHom_finalFactor_ofDegreeOne_stageV
    (n i : ℕ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
          T.toRelativeDRWTarget).toFun j x)
    (x : D.level.P i) :
    (rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T.toRelativeDRWTarget D g htriangle
      (frobeniusDegreeOneData' hR hZ n)).toFun i
        ((finalQuotHom p (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
          D.level (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor }
              (frobeniusDegreeOneData' hR hZ n))
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              hR hZ D (frobeniusDegreeOneData' hR hZ n))).toFun).toFun i
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)) =
      E.V (g.toFun i x) := by
  rw [rawFactorHom_finalFactor_ofDegreeOne_comp E n hR hZ T.toRelativeDRWTarget D g
    htriangle (frobeniusDegreeOneData' hR hZ n) i
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData i x)]
  exact rawFactorHom_overlineFactor_stageV E n hR hZ T.toRelativeDRWTarget
    D g htriangle i x

theorem rawFactorHom_finalFactor_ofDegreeOne_raw_comp
    (n i : ℕ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
          T.toRelativeDRWTarget).toFun j x)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T.toRelativeDRWTarget D g htriangle
      (frobeniusDegreeOneData' hR hZ n)).toFun i
        ((finalQuotHom p (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
          D.level (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor }
              (frobeniusDegreeOneData' hR hZ n))
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              hR hZ D (frobeniusDegreeOneData' hR hZ n))).toFun).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)) =
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ
        T.toRelativeDRWTarget).toFun i x := by
  rw [rawFactorHom_finalFactor_ofDegreeOne_comp E n hR hZ T.toRelativeDRWTarget D g
    htriangle (frobeniusDegreeOneData' hR hZ n) i
    ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)]
  exact rawFactorHom_overlineFactor_comp E n hR hZ T.toRelativeDRWTarget
    D g htriangle i x

/-- Specialize `rawFactorHom_finalFactor_R` at the concrete restriction law. -/
theorem rawFactorHom_finalFactor_R_ofRestriction
    (n : ℕ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
          T.toRelativeDRWTarget).toFun j x)
    (Fmap : ∀ j, (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j →
      D.level.P j)
    (hF : ∀ j x,
      g.toFun j (Fmap j x) =
        E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T.toRelativeDRWTarget
          D g htriangle).toFun j x))
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
        T.toRelativeDRWTarget).toFun i
      ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_finalFactor E n hR hZ T.toRelativeDRWTarget D g htriangle
          Fmap hF).toFun i
        ((finalQuotHom p
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
          (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fmap).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) :=
  rawFactorHom_finalFactor_R E n hR hZ T.toRelativeDRWTarget D g htriangle Fmap hF
    (fun j y => rawFactorHom_restriction E n j hR hZ T y) i x

/-- Degree-one specialization of the restriction triangle. -/
theorem rawFactorHom_finalFactor_ofDegreeOne_R
    (n : ℕ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
          T.toRelativeDRWTarget).toFun j x)
    (i : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ
        T.toRelativeDRWTarget).toFun i
      ((rawRestrictionCross p hR hZ n).toFun i x) =
      E.R ((rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T.toRelativeDRWTarget
          D g htriangle (frobeniusDegreeOneData' hR hZ n)).toFun i
        ((finalQuotHom p (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
          D.level (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
          (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
            (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
              D.toPreviousLevelData { map := D.factor }
              (frobeniusDegreeOneData' hR hZ n))
            (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
              hR hZ D (frobeniusDegreeOneData' hR hZ n))).toFun).toFun i
          ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x))) := by
  rw [rawFactorHom_finalFactor_ofDegreeOne_comp E n hR hZ T.toRelativeDRWTarget D g
    htriangle (frobeniusDegreeOneData' hR hZ n) i
    ((stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).toFun i x)]
  rw [rawFactorHom_overlineFactor_comp E n hR hZ T.toRelativeDRWTarget D g htriangle i x]
  exact rawFactorHom_restriction E n i hR hZ T x

theorem stageVerschiebungMap_factor_eq_rawExpr
    (n i : ℕ) (D : PreviousLevelFactorData p hR hZ n)
    (z : (rawPDLevel p hR hZ n).P i)
    (e : RawFormExpr p R S n i)
    (he : evalRawLevel p hR hZ n i e = z) :
    stageVerschiebungMap p hR hZ n D.toPreviousLevelData i
        (D.factor.toFun i z) =
      stageVgenClass p hR hZ n i D.toPreviousLevelData e := by
  apply stageVerschiebungMap_eq p hR hZ n i D.toPreviousLevelData e
  rw [PreviousLevelFactorData.eval_eq, he]

theorem recursiveStageVerschiebungMap_factor_eq_rawExpr
    (n i : ℕ)
    (z : (rawPDLevel p hR hZ n).P i)
    (e : RawFormExpr p R S n i)
    (he : evalRawLevel p hR hZ n i e = z) :
    stageVerschiebungMap p hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev i
        (cast (congrArg (fun C : LevelDGA p S n => C.P i)
          ((recursiveDegreeOneSuccessorData hR hZ n).stage_prev_level_eq hR hZ).symm)
          (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z)) =
      stageVgenClass p hR hZ n i
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev e := by
  let data := recursiveDegreeOneSuccessorData hR hZ n
  have evalTransport {A B : PreviousLevelData p hR hZ n} (hAB : A = B)
      (j : ℕ) (e : RawFormExpr p R S n j) :
      cast (congrArg (fun Q : PreviousLevelData p hR hZ n => Q.level.P j)
        hAB) (A.eval j e) =
        B.eval j e := by
    cases hAB
    rfl
  have hEval : (data.prev.toPreviousLevelData).eval i e =
      data.prev.factor.toFun i (evalRawLevel p hR hZ n i e) := by
    rw [data.prev.eval_eq]
  have htrans := evalTransport data.stage_prev_eq.symm i e
  have hcarrier :
      congrArg (fun Q : PreviousLevelData p hR hZ n => Q.level.P i)
          data.stage_prev_eq.symm =
        congrArg (fun C : LevelDGA p S n => C.P i)
          (data.stage_prev_level_eq hR hZ).symm := Subsingleton.elim _ _
  have heStage : data.stage.prev.eval i e =
      cast (congrArg (fun C : LevelDGA p S n => C.P i)
        (data.stage_prev_level_eq hR hZ).symm)
        (data.prev.factor.toFun i z) := by
    calc
      data.stage.prev.eval i e =
          cast (congrArg (fun C : LevelDGA p S n => C.P i)
            (data.stage_prev_level_eq hR hZ).symm)
            ((data.prev.toPreviousLevelData).eval i e) := by
              rw [← hcarrier]
              exact htrans.symm
      _ = cast (congrArg (fun C : LevelDGA p S n => C.P i)
            (data.stage_prev_level_eq hR hZ).symm)
            (data.prev.factor.toFun i z) := by rw [hEval, he]
  exact stageVerschiebungMap_eq p hR hZ n i data.stage.prev e _ heStage

theorem recursiveEdgeV_factor_vexpr_cast
    (n i : ℕ)
    (z : (rawPDLevel p hR hZ n).P i)
    (e : RawFormExpr p R S n i)
    (he : evalRawLevel p hR hZ n i e = z) :
    cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      (recursivePreviousLevel_succ_eq_stage hR hZ n))
      (recursiveEdgeV hR hZ n i
        ((recursivePreviousFactor hR hZ n).toFun i z)) =
      (algebraFinalQuotHom hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) := by
  let data := recursiveDegreeOneSuccessorData hR hZ n
  have hA := recursivePreviousLevel_succ_eq_stage hR hZ n
  have hB := recursivePreviousLevel_eq_stage_prev hR hZ n
  have hEdge := recursiveEdgeV_to_finalQuotient hR hZ n i
    ((recursivePreviousFactor hR hZ n).toFun i z)
  have hInput := recursivePreviousFactor_cast_to_stagePrev hR hZ n i z
  have hStageV := recursiveStageVerschiebungMap_factor_eq_rawExpr
    (p := p) (R := R) (S := S) hR hZ n i z e he
  let qJ := finalQuotHom p (stageOverlineLevel p hR hZ n data.stage.prev)
    data.stage.prev.level (stageVerschiebungMap p hR hZ n data.stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I).toFun
  have hinputMap := congrArg
    (stageVerschiebungMap p hR hZ n data.stage.prev i) hInput
  rw [hEdge]
  change qJ.toFun i
      (stageVerschiebungMap p hR hZ n data.stage.prev i
        (cast (congrArg (fun C : LevelDGA p S n => C.P i) hB)
          ((recursivePreviousFactor hR hZ n).toFun i z))) =
    (algebraFinalQuotHom hR hZ n data.stage).toFun i
      (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))
  rw [hinputMap.trans hStageV]
  rfl

theorem recursiveEdgeV_factor_vexpr
    (n i : ℕ)
    (z : (rawPDLevel p hR hZ n).P i)
    (e : RawFormExpr p R S n i)
    (he : evalRawLevel p hR hZ n i e = z) :
    recursiveEdgeV hR hZ n i ((recursivePreviousFactor hR hZ n).toFun i z) =
      (recursivePreviousFactor hR hZ (n + 1)).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) := by
  let hA := recursivePreviousLevel_succ_eq_stage hR hZ n
  have hcast := recursiveEdgeV_factor_vexpr_cast hR hZ n i z e he
  have hfactor :
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hA)
          ((recursivePreviousFactor hR hZ (n + 1)).toFun i
            (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))) =
        (algebraFinalQuotHom hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage).toFun i
          (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)) := by
    cases n <;> rfl
  have hEqCast := hcast.trans hfactor.symm
  have hEq := cast_level_symm_of_eq hA
    (recursiveEdgeV hR hZ n i
      ((recursivePreviousFactor hR hZ n).toFun i z))
    (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hA)
      ((recursivePreviousFactor hR hZ (n + 1)).toFun i
        (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e)))) hEqCast
  simpa [cast_cast] using hEq.symm

theorem factorToFun_map_V_on_factor
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (n i : ℕ) (z : (rawPDLevel p hR hZ n).P i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).V
          (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
            (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z))) =
      E.V (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
        (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
          (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z))) := by
  let e := Classical.choose (evalRaw_surjective p hR hZ n i z)
  have heRaw := Classical.choose_spec (evalRaw_surjective p hR hZ n i z)
  have he : evalRawLevel p hR hZ n i e = z := by
    change evalRaw p hR hZ n i e = z
    exact heRaw
  rw [recursiveFactor_cast_to_relativeDRWComplex hR hZ n i z]
  change RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
      (recursiveEdgeV hR hZ n i
        ((recursivePreviousFactor hR hZ n).toFun i z)) = _
  rw [recursiveEdgeV_factor_vexpr hR hZ n i z e he]
  rw [RelativeDRWImageTargetGlobal.factorToFun_on_recursivePreviousFactor
    hR hZ E T (n + 1) i
    (evalRawLevel p hR hZ (n + 1) i (Vexpr p i e))]
  rw [RelativeDRWImageTargetGlobal.factorToFun_on_recursivePreviousFactor
    hR hZ E T n i z]
  have hv := rawFactorHom_imageTarget_Vexpr E n i hR hZ T e
  convert hv using 1
  rw [he] <;> rfl

theorem assembledFactorToFun_map_V_on_factor
    (n i : ℕ) (z : (rawPDLevel p hR hZ n).P i) :
    assembledFactorToFun hR hZ E T (n + 1) i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).V
          (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
            (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z))) =
      E.V (assembledFactorToFun hR hZ E T n i
        (cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
          (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z))) := by
  let e := Classical.choose (evalRaw_surjective p hR hZ n i z)
  have heRaw := Classical.choose_spec (evalRaw_surjective p hR hZ n i z)
  have he : evalRawLevel p hR hZ n i e = z := by
    change evalRaw p hR hZ n i e = z
    exact heRaw
  rw [recursiveFactor_cast_to_relativeDRWComplex hR hZ n i z]
  change assembledFactorToFun hR hZ E T (n + 1) i
      (recursiveEdgeV hR hZ n i
        ((recursivePreviousFactor hR hZ n).toFun i z)) = _
  rw [recursiveEdgeV_factor_vexpr hR hZ n i z e he]
  rw [assembledFactorToFun_on_recursivePreviousFactor]
  rw [assembledFactorToFun_on_recursivePreviousFactor]
  have hv := rawFactorHom_Vexpr (p := p) E n i hR hZ
    T.toRelativeDRWTarget e
  convert hv using 1
  rw [he] <;> rfl

theorem recursiveFactor_surjective_at
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i) :
    ∃ z : (rawPDLevel p hR hZ n).P i,
      x = cast (recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i)
        (((recursiveDegreeOneSuccessorData hR hZ n).prev.factor.toFun i) z) := by
  let N := (recursiveDegreeOneSuccessorData hR hZ n).prev
  let hP := recursiveFactor_carrier_eq_relativeDRWComplex hR hZ n i
  let xN : N.level.P i := cast hP.symm x
  obtain ⟨z, hz⟩ := N.factor_surjective i xN
  refine ⟨z, ?_⟩
  calc
    x = cast hP xN := by simp [xN]
    _ = cast hP (N.factor.toFun i z) := congrArg (cast hP) hz.symm

theorem factorToFun_map_V
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).V x) =
      E.V (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i x) := by
  obtain ⟨z, hz⟩ := recursiveFactor_surjective_at hR hZ n i x
  rw [hz]
  exact factorToFun_map_V_on_factor hR hZ E T n i z

theorem assembledFactorToFun_map_V
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i) :
    assembledFactorToFun hR hZ E T (n + 1) i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).V x) =
      E.V (assembledFactorToFun hR hZ E T n i x) := by
  obtain ⟨z, hz⟩ := recursiveFactor_surjective_at hR hZ n i x
  rw [hz]
  exact assembledFactorToFun_map_V_on_factor hR hZ E T n i z

theorem factorToFun_map_R
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P (n + 1) i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).R x) =
      E.R (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i x) := by
  let N := (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev
  let Dnext := recursivePreviousLevelFactorData hR hZ (n + 1)
  let D := recursivePreviousLevelFactorData hR hZ n
  have hsrcStage : N.level =
      algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage := by
    exact (recursiveSuccessor_prev_level hR hZ n).trans
      (recursivePreviousLevel_succ_eq_stage hR hZ n)
  have hsrc : N.level = relativeDRWLevel hR hZ (n + 1) :=
    recursiveSuccessor_prev_level hR hZ n
  have hnextData : N = Dnext :=
    recursiveData_prev_factorData hR hZ (n + 1)
  have hnextLevel : Dnext.level = relativeDRWLevel hR hZ (n + 1) :=
    RelativeDRWImageTargetGlobal.assembledLevelEq hR hZ (n + 1)
  have hprevLevel : D.level = relativeDRWLevel hR hZ n :=
    RelativeDRWImageTargetGlobal.assembledLevelEq hR hZ n
  let xN : N.level.P i :=
    cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc.symm) x
  obtain ⟨z, hz⟩ := N.factor_surjective i xN
  have hx : x = cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      hsrc) (N.factor.toFun i z) := by
    have hx0 : cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
        hsrc) xN = x := cast_cast _ _ _
    exact hx0.symm.trans
      (congrArg (fun y : N.level.P i =>
        cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc) y) hz.symm)
  rw [hx]
  have hnext := RelativeDRWImageTargetGlobal.factorToFun_on_factor
    hR hZ E T (n + 1) i z
  have hprev := RelativeDRWImageTargetGlobal.factorToFun_on_factor
    hR hZ E T n i ((rawRestrictionCross p hR hZ n).toFun i z)
  have hraw := rawFactorHom_imageTarget_restriction E n i hR hZ T z
  have hcastNext :
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrcStage)
          (N.factor.toFun i z) =
        cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hnextLevel)
          (Dnext.factor.toFun i z) := by
    exact RelativeDRWTargetFactorData.factorData_cast_eq
      hnextData hsrcStage hnextLevel i z
  change RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
      ((recursiveRestrictionStep (p := p) (R := R) (S := S) hR hZ n).map.toFun i
        (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
          (N.factor.toFun i z))) = _
  let Nprev := (recursiveDegreeOneSuccessorData hR hZ n).prev
  have hprevData : Nprev = D := recursiveData_prev_factorData hR hZ n
  have hprevSrc : Nprev.level = relativeDRWLevel hR hZ n :=
    recursiveData_prev_level hR hZ n
  have hcastPrev :
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevLevel)
          (D.factor.toFun i ((rawRestrictionCross p hR hZ n).toFun i z)) =
        (recursivePreviousFactor hR hZ n).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i z) := by
    have hc := RelativeDRWTargetFactorData.factorData_cast_eq hprevData
      hprevSrc hprevLevel i ((rawRestrictionCross p hR hZ n).toFun i z)
    have hp := recursive_previous_factor_cast hR hZ n i
      ((rawRestrictionCross p hR hZ n).toFun i z)
    have hp' := congrArg (fun y : Nprev.level.P i =>
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevSrc) y) hp
    have hrec :
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevSrc)
            (Nprev.factor.toFun i ((rawRestrictionCross p hR hZ n).toFun i z)) =
          (recursivePreviousFactor hR hZ n).toFun i
            ((rawRestrictionCross p hR hZ n).toFun i z) := by
      simpa [Nprev, cast_cast] using hp'.symm
    exact hc.symm.trans hrec
  have hmid :
      RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
          ((recursivePreviousFactor hR hZ n).toFun i
            ((rawRestrictionCross p hR hZ n).toFun i z)) =
        (rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E n hR hZ T).toFun i ((rawRestrictionCross p hR hZ n).toFun i z) := by
    exact (congrArg (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i)
      hcastPrev).symm.trans hprev
  rw [recursiveRestriction_factor_comp (p := p) (R := R) (S := S) n i z]
  rw [hmid]
  have hfunR :
      E.R (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hnextLevel) (Dnext.factor.toFun i z))) =
        E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun i z) := by
    congr 1
  have hfunRN :
      E.R (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
            (N.factor.toFun i z))) =
        E.R ((rawFactorHom_imageTarget (p := p) (R := R) (S := S)
          E (n + 1) hR hZ T).toFun i z) := by
    calc
      E.R (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
            (N.factor.toFun i z))) =
        E.R (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hnextLevel) (Dnext.factor.toFun i z))) := by
          congr 1
      _ = _ := hfunR
  exact hraw.trans hfunRN.symm

theorem factorToFun_map_F
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ)
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P (n + 1) i) :
    RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).F x) =
      E.F (RelativeDRWImageTargetGlobal.factorToFun hR hZ E T (n + 1) i x) := by
  obtain ⟨z, hz⟩ := recursiveFactor_surjective hR hZ n i x
  rw [hz]
  rw [recursiveFactor_cast_to_relativeDRWComplex hR hZ (n + 1) i z]
  exact factorToFun_map_F_on_recursivePreviousFactor hR hZ E T n i z

noncomputable def hom
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (E : FVProComplex.{v, v, w} p R S)
    (T : FVProComplex.RelativeDRWImageTarget E hZ) :
    FVProComplex.Hom.{v, v, v, w} p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E where
  toFun := fun n i => RelativeDRWImageTargetGlobal.factorToFun hR hZ E T n i
  map_add := by
    intro n i x y
    unfold RelativeDRWImageTargetGlobal.factorToFun
    exact (RelativeDRWImageTargetGlobal.factorAtLevel hR hZ E T n).map_add x y
  map_mul := by
    intro n i j x y
    unfold RelativeDRWImageTargetGlobal.factorToFun
    exact (RelativeDRWImageTargetGlobal.factorAtLevel hR hZ E T n).map_mul x y
  map_one := by
    intro n
    unfold RelativeDRWImageTargetGlobal.factorToFun
    exact (RelativeDRWImageTargetGlobal.factorAtLevel hR hZ E T n).map_one
  map_d := by
    intro n i x
    unfold RelativeDRWImageTargetGlobal.factorToFun
    exact (RelativeDRWImageTargetGlobal.factorAtLevel hR hZ E T n).map_d x
  map_R := by
    intro n i x
    exact factorToFun_map_R hR hZ E T n i x
  map_F := by
    intro n i x
    exact factorToFun_map_F hR hZ E T n i x
  map_V := by
    intro n i x
    exact factorToFun_map_V hR hZ E T n i x
  map_scalar := by
    intro n x
    unfold RelativeDRWImageTargetGlobal.factorToFun
    exact (RelativeDRWImageTargetGlobal.factorAtLevel hR hZ E T n).map_scalar x

theorem assembledFactorToFun_map_R
    (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P (n + 1) i) :
    assembledFactorToFun hR hZ E T n i
        ((relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).R x) =
      E.R (assembledFactorToFun hR hZ E T (n + 1) i x) := by
  let N := (recursiveDegreeOneSuccessorData hR hZ (n + 1)).prev
  let Dnext := recursivePreviousLevelFactorData hR hZ (n + 1)
  let D := recursivePreviousLevelFactorData hR hZ n
  have hsrcStage : N.level =
      algebraFinalLevelAt hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage := by
    exact (recursiveSuccessor_prev_level hR hZ n).trans
      (recursivePreviousLevel_succ_eq_stage hR hZ n)
  have hsrc : N.level = relativeDRWLevel hR hZ (n + 1) :=
    recursiveSuccessor_prev_level hR hZ n
  have hnextData : N = Dnext :=
    recursiveData_prev_factorData hR hZ (n + 1)
  have hnextLevel : Dnext.level = relativeDRWLevel hR hZ (n + 1) :=
    assembledLevelEq hR hZ (n + 1)
  have hprevLevel : D.level = relativeDRWLevel hR hZ n :=
    assembledLevelEq hR hZ n
  let xN : N.level.P i :=
    cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      hsrc.symm) x
  obtain ⟨z, hz⟩ := N.factor_surjective i xN
  have hx : x = cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
      hsrc) (N.factor.toFun i z) := by
    have hx0 : cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
        hsrc) xN = x := by
      exact cast_cast _ _ _
    exact hx0.symm.trans
      (congrArg
        (fun y : N.level.P i =>
          cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc) y)
        hz.symm)
  rw [hx]
  have hnext := assembledFactorToFun_on_factor hR hZ E T (n + 1) i z
  have hprev := assembledFactorToFun_on_factor hR hZ E T n i
    ((rawRestrictionCross p hR hZ n).toFun i z)
  have hraw := rawFactorHom_restriction E n i hR hZ T z
  have hcastNext :
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrcStage)
          (N.factor.toFun i z) =
        cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
          hnextLevel) (Dnext.factor.toFun i z) := by
    exact factorData_cast_eq hnextData hsrcStage hnextLevel i z
  change assembledFactorToFun hR hZ E T n i
      ((recursiveRestrictionStep (p := p) (R := R) (S := S) hR hZ n).map.toFun i
        (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
          (N.factor.toFun i z))) = _
  let Nprev := (recursiveDegreeOneSuccessorData hR hZ n).prev
  have hprevData : Nprev = D := recursiveData_prev_factorData hR hZ n
  have hprevSrc : Nprev.level = relativeDRWLevel hR hZ n :=
    recursiveData_prev_level hR hZ n
  have hcastPrev :
      cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevLevel)
          (D.factor.toFun i ((rawRestrictionCross p hR hZ n).toFun i z)) =
        (recursivePreviousFactor (p := p) (R := R) (S := S) hR hZ n).toFun i
          ((rawRestrictionCross p hR hZ n).toFun i z) := by
    have hc := factorData_cast_eq hprevData hprevSrc hprevLevel i
      ((rawRestrictionCross p hR hZ n).toFun i z)
    have hp := recursive_previous_factor_cast hR hZ n i
      ((rawRestrictionCross p hR hZ n).toFun i z)
    have hp' := congrArg
      (fun y : Nprev.level.P i =>
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevSrc) y) hp
    have hrec :
        cast (congrArg (fun C : LevelDGA p S n => C.P i) hprevSrc)
            (Nprev.factor.toFun i ((rawRestrictionCross p hR hZ n).toFun i z)) =
          (recursivePreviousFactor (p := p) (R := R) (S := S)
            hR hZ n).toFun i ((rawRestrictionCross p hR hZ n).toFun i z) := by
      simpa [Nprev, cast_cast] using hp'.symm
    exact hc.symm.trans hrec
  have hmid :
      assembledFactorToFun hR hZ E T n i
          ((recursivePreviousFactor (p := p) (R := R) (S := S) hR hZ n).toFun i
            ((rawRestrictionCross p hR hZ n).toFun i z)) =
        (rawFactorHom (p := p) (R := R) (S := S) E n
          hR hZ T.toRelativeDRWTarget).toFun i
            ((rawRestrictionCross p hR hZ n).toFun i z) := by
    have hval := congrArg
      (assembledFactorToFun hR hZ E T n i) hcastPrev
    exact hval.symm.trans hprev
  rw [recursiveRestriction_factor_comp (p := p) (R := R) (S := S) n i z]
  rw [hmid]
  have hfunR :
      E.R (assembledFactorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hnextLevel) (Dnext.factor.toFun i z))) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T.toRelativeDRWTarget).toFun i z) := by
    congr 1
  have hfunRN :
      E.R (assembledFactorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
            (N.factor.toFun i z))) =
        E.R ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T.toRelativeDRWTarget).toFun i z) := by
    calc
      E.R (assembledFactorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsrc)
            (N.factor.toFun i z))) =
        E.R (assembledFactorToFun hR hZ E T (n + 1) i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hnextLevel) (Dnext.factor.toFun i z))) := by
          congr 1
      _ = _ := hfunR
  exact hraw.trans hfunRN.symm

noncomputable def assembledFVProComplexHom :
    FVProComplex.Hom.{v, v, v, w} p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E where
  toFun := fun n i => assembledFactorToFun hR hZ E T n i
  map_add := by
    intro n i x y
    exact assembledFactorToFun_map_add hR hZ E T n i x y
  map_mul := by
    intro n i j x y
    exact assembledFactorToFun_map_mul hR hZ E T n i j x y
  map_one := by
    intro n
    exact assembledFactorToFun_map_one hR hZ E T n
  map_d := by
    intro n i x
    exact assembledFactorToFun_map_d hR hZ E T n i x
  map_R := by
    intro n i x
    exact assembledFactorToFun_map_R hR hZ E T n i x
  map_F := by
    intro n i x
    exact assembledFactorToFun_map_F hR hZ E T n i x
  map_V := by
    intro n i x
    exact assembledFactorToFun_map_V hR hZ E T n i x
  map_scalar := by
    intro n x
    exact assembledFactorToFun_map_scalar hR hZ E T n x

/-- Restrict a bundled pro-complex morphism to one finite-level DGA. -/
def fvHomLevel
    (f : FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E)
    (n : ℕ) : LevelDGA.Hom (relativeDRWLevel hR hZ n) (E.levelOf n) where
  toFun := f.toFun n
  map_add := f.map_add
  map_mul := f.map_mul
  map_one := f.map_one n
  map_d := f.map_d
  map_scalar := f.map_scalar

/-- The raw-to-final map at a successor level is the actual composite of
the Verschiebung-relations quotient and the projection-formula quotient. -/
noncomputable def relativeDRWRawFinalProjection (n : ℕ) :
    LevelDGA.Hom (rawPDLevel p hR hZ (n + 1))
      (relativeDRWLevel hR hZ (n + 1)) := by
  let data := recursiveDegreeOneSuccessorData hR hZ n
  let overline := stageOverlineLevel p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let J := projectionFormulaIdeal p overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  let qI := stageOverlineQuotHom p hR hZ n data.stage.prev
  let qJ := finalQuotHom p overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  have hfinal : LevelDGA.HomogeneousDGAIdeal.quotientLevel p overline J =
      relativeDRWLevel hR hZ (n + 1) := by
    change finalLevel p overline data.stage.prev.level
        (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun =
      recursivePreviousLevel hR hZ (n + 1)
    exact (recursivePreviousLevel_succ_eq_stage hR hZ n).symm
  exact hfinal ▸ qJ.comp qI

theorem relativeDRWRawFinalProjection_surjective (n i : ℕ) :
    Function.Surjective ((relativeDRWRawFinalProjection hR hZ n).toFun i) := by
  let data := recursiveDegreeOneSuccessorData hR hZ n
  let overline := stageOverlineLevel p hR hZ n data.stage.prev
  let I := stageVerschiebungIdeal p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  let J := projectionFormulaIdeal p overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  let qI := stageOverlineQuotHom p hR hZ n data.stage.prev
  let qJ := finalQuotHom p overline data.stage.prev.level
    (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun
  have hfinal : finalLevel p overline data.stage.prev.level
      (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun =
        relativeDRWLevel hR hZ (n + 1) := by
    change finalLevel p overline data.stage.prev.level
        (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun =
      recursivePreviousLevel hR hZ (n + 1)
    exact (recursivePreviousLevel_succ_eq_stage hR hZ n).symm
  have hqJ := LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
    (p := p) (C := overline) J i
  have hqI := LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
    (p := p) (C := rawPDLevel p hR hZ (n + 1)) I i
  have hcomp : Function.Surjective (fun x => qJ.toFun i (qI.toFun i x)) :=
    Function.Surjective.comp (hqJ) (hqI)
  change Function.Surjective (fun x =>
    cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hfinal)
      (qJ.toFun i (qI.toFun i x)))
  intro y
  obtain ⟨x, hx⟩ := hcomp
    (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hfinal.symm) y)
  refine ⟨x, ?_⟩
  have hc := congrArg
    (fun z : (finalLevel p overline data.stage.prev.level
      (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun).P i =>
      cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hfinal) z) hx
  exact hc.trans (by simp)

/-- Extensionality for bundled morphisms; only the underlying functions need
to be checked, since all remaining fields are proofs. -/
theorem fvProComplexHom_ext
    {C D : FVProComplex p R S}
    {f g : FVProComplex.Hom p C D}
    (h : ∀ n i (x : C.P n i), f.toFun n i x = g.toFun n i x) : f = g := by
  cases f
  cases g
  simp only [FVProComplex.Hom.mk.injEq]
  congr 1
  funext n i x
  exact h n i x

/-- Any two morphisms from the quotient tower to a target agree: after
precomposition with both quotient projections this is raw-level uniqueness. -/
theorem assembledFVProComplexHom_unique
    (f g : FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E) : f = g := by
  -- R8: uniqueness via pointwise `Hom.ext`, then levelwise raw/final factor uniqueness.
  apply FVProComplex.Hom.ext
  intro n i y
  cases n with
  | zero =>
      have h0 : relativeDRWLevel hR hZ 0 = rawPDLevel p hR hZ 0 :=
        relativeDRWLevel_zero (hR := hR) (hZ := hZ)
      let f0 := h0 ▸ fvHomLevel hR hZ E f 0
      let g0 := h0 ▸ fvHomLevel hR hZ E g 0
      have hraw := rawLevelHom_unique (p := p) (R := R) (S := S)
        0 (E.levelOf 0) hR hZ f0 g0 i
        (cast (congrArg (fun C : LevelDGA p S 0 => C.P i) h0) y)
      have hf := transportedHom_toFun h0 (fvHomLevel hR hZ E f 0) i y
      have hg := transportedHom_toFun h0 (fvHomLevel hR hZ E g 0) i y
      exact hf.symm.trans (hraw.trans hg)
  | succ n =>
      let data := recursiveDegreeOneSuccessorData hR hZ n
      let overline := stageOverlineLevel p hR hZ n data.stage.prev
      let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
        data.stage.Fraw data.stage.Fraw_kills_I
      have hsource : relativeDRWLevel hR hZ (n + 1) =
          finalLevel p overline data.stage.prev.level
            (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun := by
        change recursivePreviousLevel hR hZ (n + 1) =
          algebraFinalLevelAt hR hZ n data.stage
        exact recursivePreviousLevel_succ_eq_stage hR hZ n
      let fFinal := hsource ▸ fvHomLevel hR hZ E f (n + 1)
      let gFinal := hsource ▸ fvHomLevel hR hZ E g (n + 1)
      let q := relativeDRWRawFinalProjection hR hZ n
      let yFinal := cast
        (congrArg (fun C : LevelDGA p S (n + 1) => C.P i) hsource) y
      obtain ⟨x, hx⟩ := relativeDRWRawFinalProjection_surjective hR hZ n i y
      have hraw := rawLevelHom_unique (p := p) (R := R) (S := S)
        (n + 1) (E.levelOf (n + 1)) hR hZ
        (fFinal.comp q) (gFinal.comp q) i x
      have hf := transportedHom_toFun hsource
        (fvHomLevel hR hZ E f (n + 1)) i y
      have hg := transportedHom_toFun hsource
        (fvHomLevel hR hZ E g (n + 1)) i y
      have hfx : (fFinal.comp q).toFun i x = fFinal.toFun i yFinal := by
        change fFinal.toFun i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hsource) (q.toFun i x)) = fFinal.toFun i yFinal
        rw [hx]
      have hgx : (gFinal.comp q).toFun i x = gFinal.toFun i yFinal := by
        change gFinal.toFun i
          (cast (congrArg (fun C : LevelDGA p S (n + 1) => C.P i)
            hsource) (q.toFun i x)) = gFinal.toFun i yFinal
        rw [hx]
      exact hf.symm.trans (hfx.symm.trans (hraw.trans (hgx.trans hg)))

/-! ## R8 roadmap names

The assembled global arrow and its uniqueness are the R8 packaging of the R7
levelwise `finalFactor` tower. Bare `FVProComplex.IsInitial` would quantify over
objects missing the relative / central / PD / alternating laws required by the
quotient factor; the honest initiality predicate is therefore
`IsInitialAmong` with `RelativeDRWTarget` admissibility (diagnosis plan 0B.0p–q).
-/

/-- Levelwise final factor into an admissible target, transported onto the
assembled `relativeDRWLevel`. Successor levels are definitionally the R7
`rawFactorHom_finalFactor_ofDegreeOne` composite. -/
noncomputable abbrev finalFactor (n : ℕ) :
    LevelDGA.Hom (relativeDRWLevel hR hZ n) (E.levelOf n) :=
  assembledFactorAtLevel hR hZ E T n

/-- R8: global universal arrow `relativeDRWComplex → E`.
`toFun n i` is `(finalFactor n).toFun i`; DGA laws come from `LevelDGA.Hom`;
`map_R` / `map_F` / `map_V` are the assembled R7 compatibility lemmas. -/
noncomputable abbrev relativeDRWFactor :
    FVProComplex.Hom.{v, v, v, w} p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E :=
  assembledFVProComplexHom hR hZ E T

theorem relativeDRWFactor_toFun (n i : ℕ)
    (x : (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n i) :
    (relativeDRWFactor hR hZ E T).toFun n i x =
      (finalFactor hR hZ E T n).toFun i x :=
  rfl

/-- R8 uniqueness: any two global morphisms agree, via `Hom.ext` and the
levelwise uniqueness underlying `assembledFVProComplexHom_unique`
(raw uniqueness + two quotient surjections / `finalFactor_unique`). -/
theorem relativeDRWFactor_unique
    (f g : FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E) : f = g :=
  assembledFVProComplexHom_unique hR hZ E f g

/-- Theorem 5.6 in the target category carrying the restriction-scalar law
needed by the genuine recursive quotient construction. -/
theorem relativeDRW_initiality_for_restricted_target
    (T : FVProComplex.RelativeDRWTargetWithRestriction E hZ) :
    Nonempty (FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E) ∧
      ∀ f g : FVProComplex.Hom p
        (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E, f = g := by
  constructor
  · exact ⟨relativeDRWFactor hR hZ E T⟩
  · intro f g
    exact relativeDRWFactor_unique hR hZ E f g

/-- Initiality for an admissible Theorem 5.6 target. The scalar naturality of
restriction is inherited from the target's `FVProComplex` structure; the
remaining fields are precisely the relative/PD target laws required by the
quotient-based factor construction. -/
theorem relativeDRW_initiality_for_admissible_target
    (T : FVProComplex.RelativeDRWPaperTarget E hZ) :
    Nonempty (FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E) ∧
      ∀ f g : FVProComplex.Hom p
        (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E, f = g := by
  let T0 := FVProComplex.RelativeDRWPaperTarget.toFactorTarget E hR hZ T
  let T' := FVProComplex.RelativeDRWTarget.withRestriction E hZ T0
  exact relativeDRW_initiality_for_restricted_target hR hZ E T'

/-- Initiality for the intended signed-graded paper objects. The universal
factor is constructed through the image-relative quotient induction, with
centrality, PD compatibility, and skew interchange derived from the paper
object laws rather than from a stronger alternation field. -/
theorem relativeDRW_initiality_for_paper_object
    (T : FVProComplex.RelativeDRWPaperObject E hZ) :
    Nonempty (FVProComplex.Hom p
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E) ∧
      ∀ f g : FVProComplex.Hom p
        (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) E, f = g := by
  let Timg := FVProComplex.RelativeDRWPaperObject.toImageTarget E hR hZ T
  constructor
  · exact ⟨hom hR hZ E Timg⟩
  · intro f g
    exact assembledFVProComplexHom_unique hR hZ E f g

/-- Theorem 5.6's initial-object assertion, stated as initiality in the
category of admissible F–V-pro-complexes over `S/R`. The predicate
`RelativeDRWTarget` makes explicit the relative DGA and PD laws belonging to
that category but omitted from the legacy bare record. -/
theorem relativeDRWInitial_isInitial
    : FVProComplex.IsInitialAmong p
        (fun E : FVProComplex.{v, v, w} p R S =>
          Nonempty (FVProComplex.RelativeDRWPaperObject E hZ))
        (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) := by
  intro E hE
  rcases hE with ⟨T⟩
  exact relativeDRW_initiality_for_paper_object hR hZ E T

/-- R8 roadmap name for the initiality theorem of `relativeDRWComplex`.
Honest form is `IsInitialAmong` over admissible `RelativeDRWTarget`s (bare
`IsInitial` would omit relative/central/PD/alternating object laws). -/
theorem relativeDRWInitial :
    FVProComplex.IsInitialAmong p
      (fun E : FVProComplex.{v, v, w} p R S =>
        Nonempty (FVProComplex.RelativeDRWPaperObject E hZ))
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) :=
  relativeDRWInitial_isInitial hR hZ

/-- The recursively assembled source satisfies the quotient-compatible
admissibility laws for the canonical functorial Witt algebra. -/
theorem relativeDRWComplex_canonical_target :
    FVProComplex.RelativeDRWCanonicalTarget
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) hZ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    change ∀ r : TruncatedWittVector p n R,
      (relativeDRWComplex hR hZ).d
        ((relativeDRWComplex hR hZ).scalar n
          (algebraMap (TruncatedWittVector p n R)
            (TruncatedWittVector p n S) r)) = 0
    convert relativeDRWComplex_relative_formula
      (p := p) (R := R) (S := S) hR hZ n using 1 <;> rfl
  · intro n i ω a
    exact relativeDRWComplex_central_formula hR hZ n ω a
  · intro n
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      canonicalWittAlgebraUV (p := p) (R := R) (S := S) n
    change ∀ (b : truncVerschiebungIdeal n hZ) (k : ℕ),
      (relativeDRWComplex hR hZ).d
          ((relativeDRWComplex hR hZ).scalar n
            ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b)) =
        ((truncVerschiebungIdealPD n hZ).gamma k b :
          TruncatedWittVector p n S) •
          (relativeDRWComplex hR hZ).d
            ((relativeDRWComplex hR hZ).scalar n
              (b : TruncatedWittVector p n S))
    convert relativeDRWComplex_pd_formula
      (p := p) (R := R) (S := S) hR hZ n using 1 <;> rfl
  · intro n
    simpa [FVProComplex.levelOf, relativeDRWComplex] using
      relativeDRWComplex_alternating_formula (p := p) (R := R) (S := S)
        hR hZ n

/-- Membership of the constructed source in the exact admissible full
subcategory used by `relativeDRWInitial_isInitial`. The canonical-target package
fixes the intended Witt algebra; its fields therefore give the corresponding
instance-indexed target laws without strengthening the initiality statement
with a separate source assumption. -/
theorem relativeDRWComplex_target :
    FVProComplex.RelativeDRWTarget
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) hZ := by
  let T := relativeDRWComplex_canonical_target (p := p) (R := R) (S := S) hR hZ
  refine ⟨?_, T.central, ?_, T.alternating⟩
  · intro n
    exact T.relative n
  · intro n
    exact T.pd n

/-- The assembled quotient complex is an object of the paper-facing
category: the relative, central, and alternating laws are inherited from
its canonical target package; PD compatibility is derivable by Lemma 5.4. -/
theorem relativeDRWComplex_paper_target :
    FVProComplex.RelativeDRWPaperTarget
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) hZ := by
  let T := relativeDRWComplex_canonical_target (p := p) (R := R) (S := S) hR hZ
  exact ⟨T.relative, T.central, T.alternating⟩

/-- The recursively assembled quotient tower is an object of the exact
paper-facing category: relative scalars, signed graded commutativity and
strict commutativity (odd-degree squares vanish).
The latter is inherited from the raw PD presentation through the actual
degreewise-surjective quotient factor at each finite level. -/
theorem relativeDRWComplex_paper_object :
    FVProComplex.RelativeDRWPaperObject
      (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ) hZ := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (relativeDRWComplex_canonical_target
      (p := p) (R := R) (S := S) hR hZ).relative n
  · intro n i j x y
    convert relativeDRWLevel_graded_comm hR hZ n x y using 1 <;> rfl
  · intro n i hi x
    exact relativeDRWLevel_odd_sq hR hZ n hi x

end RelativeDRWTargetFactorData

end
end DRW

namespace DRW

noncomputable section

universe v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The complete quotient-based conclusion of Theorem 5.6 in the intended
category of admissible F–V-pro-complexes. Besides the assembled complex and
its degree-zero identification, this records the actual two-stage quotient
at every successor level and the global initiality theorem. -/
structure RelativeDRWConclusion
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) where
  complex : FVProComplex.{v, v, v} p R S
  degree_zero : ∀ n, complex.P n 0 ≃ TruncatedWittVector p n S
  step : ∀ n, LevelStandardConstructionStep (p := p) (R := R) (S := S) n
  step_final : ∀ n, (step n).final = relativeDRWLevel hR hZ (n + 1)
  step_previous : ∀ n, (step (n + 1)).previous = (step n).final
  initial : FVProComplex.IsInitialAmong p
    (fun E : FVProComplex.{v, v, v} p R S =>
      Nonempty (FVProComplex.RelativeDRWPaperObject E hZ)) complex
  canonical_admissible :
    FVProComplex.RelativeDRWCanonicalTarget complex hZ
  source_admissible : FVProComplex.RelativeDRWTarget complex hZ
  paper_category_member : FVProComplex.RelativeDRWPaperTarget complex hZ
  intended_category_member : FVProComplex.RelativeDRWPaperObject complex hZ

/-- Assemble the genuine recursive I/J quotient tower into the full
Theorem 5.6 result. No legacy `StandardConstructionData` placeholder path is
used: each level is `recursiveLevelStandardStep`, and initiality is the
proved quotient-based theorem. -/
noncomputable def relativeDRWConclusion
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    RelativeDRWConclusion (p := p) (R := R) (S := S) hR hZ where
  complex := relativeDRWComplex hR hZ
  degree_zero := relativeDRWComplex_degree_zero hR hZ
  step := relativeDRWStep hR hZ
  step_final := relativeDRWStep_final hR hZ
  step_previous := by
    intro n
    calc
      (relativeDRWStep hR hZ (n + 1)).previous = relativeDRWLevel hR hZ (n + 1) :=
        relativeDRWStep_previous hR hZ (n + 1)
      _ = (relativeDRWStep hR hZ n).final :=
        (relativeDRWStep_final hR hZ n).symm
  initial := RelativeDRWTargetFactorData.relativeDRWInitial hR hZ
  canonical_admissible :=
    RelativeDRWTargetFactorData.relativeDRWComplex_canonical_target hR hZ
  source_admissible :=
    RelativeDRWTargetFactorData.relativeDRWComplex_target hR hZ
  paper_category_member :=
    RelativeDRWTargetFactorData.relativeDRWComplex_paper_target hR hZ
  intended_category_member :=
    RelativeDRWTargetFactorData.relativeDRWComplex_paper_object hR hZ

/-- The public Theorem 5.6 object, built from the quotient induction and its
initiality proof. -/
noncomputable def relativeDRW_isInitial
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    RelativeDRWConclusion (p := p) (R := R) (S := S) hR hZ :=
  relativeDRWConclusion hR hZ

end

end DRW
