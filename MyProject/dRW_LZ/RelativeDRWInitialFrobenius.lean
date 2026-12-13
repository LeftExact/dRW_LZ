import MyProject.dRW_LZ.RelativeDRWInitialFrobeniusDegreeOne

namespace DRW

noncomputable section

universe u v w

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/- The degree-one generator lemmas are compiled in the dedicated split module
   and imported above.  Keeping one copy avoids elaborating the same
   high-heartbeat proofs twice. -/
/-

/-- Degree-one Frobenius compatibility on the Verschiebung generators. -/
set_option maxHeartbeats 1000000 in
theorem rawFactorDegreeOneLinear_frobenius_on_V
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (ξ : TruncatedWittVector p n S)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (φ.map (frobUD p hR hZ (n + 1)
          (TruncatedWittVector.truncVerschiebung n ξ))) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (frobUD p hR hZ (n + 1)
          (TruncatedWittVector.truncVerschiebung n ξ))) := by
  have hcontract := φ.contract.1 ξ
  rw [hcontract]
  rw [rawFactorDegreeOneLinear_apply]
  rw [rawFactorDegreeOneLinear_apply]
  rw [← E.V_scalar]
  exact E.FdV (E.scalar n ξ)

/-! The degree-one Frobenius square on an arbitrary Witt generator. -/

set_option maxHeartbeats 10000000 in
theorem rawFactorDegreeOneLinear_frobenius
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (b : TruncatedWittVector p (n + 1) S)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n)
        (φ.map (frobUD p hR hZ (n + 1) b)) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1))
        (frobUD p hR hZ (n + 1) b)) := by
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
  have hdecomp := DRWWittVector.truncated_teich_vers_decomp n b
  rw [hdecomp, TruncatedWittVector.truncFrobenius_add]
  simp only [frobUD]
  rw [universalPDDerivation_add, map_add φ.map]
  rw [rawFactorDegreeOneLinear_apply, rawFactorDegreeOneLinear_apply]
  rw [rawFactorDegreeOneLinear_apply, rawFactorDegreeOneLinear_apply]
  rw [φ.contract.2]
  rw [E.F_add]
  rw [← E.FdTeich]
  rw [← E.F_smul]
  rw [rawFactorDegreeOneLinear_frobenius_on_V]
  rw [E.F_smul]
  rw [← E.V_scalar]
  exact E.FdV (E.scalar n
    (WittVector.truncate (p := p) n
      (DRWWittVector.wittShift b.out)))

/-! The preceding generator identity extends to the full degree-one module. -/

set_option maxHeartbeats 12000000 in
theorem rawFactorDegreeOneLinear_frobenius_all
    (E : FVProComplex.{u, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : frobPDiff p hR hZ (n + 1))
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    [Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S)] :
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n) (φ.map x) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) x) := by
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
  have htop : x ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ (n + 1))) := trivial
  rw [← span_universalPDDerivation] at htop
  refine Submodule.span_induction (p := fun y _ =>
    rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E n hZ
        (T.relative n) (T.central n) (T.pd n) (φ.map y) =
      E.F (rawFactorDegreeOneLinear (p := p) (R := R) (S := S) E (n + 1) hZ
        (T.relative (n + 1)) (T.central (n + 1)) (T.pd (n + 1)) y)) ?_ ?_ ?_ ?_ htop
  · rintro y ⟨b, rfl⟩
    exact rawFactorDegreeOneLinear_frobenius E n hR hZ T φ b
  · simp
  · intro y z _ _ hy hz
    rw [map_add, LinearMap.map_add, map_add, E.F_add, hy, hz]
  · intro c y _ hy
    rw [map_smul, LinearMap.map_smul, hy, LinearMap.map_smul, E.F_smul]

-/

/-! Frobenius compatibility on the exact positive-degree generators. -/

/- The opaque boundary keeps the expensive canonical factor from being
   unfolded while Lean elaborates the exact-generator statement. -/
noncomputable def rawFactorHomFrob
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ) :
    LevelDGA.Hom (rawPDLevel p hR hZ n) (E.levelOf n) :=
  rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T

@[simp] theorem rawFactorHomFrob_apply
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (x : (rawPDLevel p hR hZ n).P i) :
    (rawFactorHomFrob (p := p) (R := R) (S := S) E n hR hZ T).toFun i x =
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i x := rfl

noncomputable def rawExactWedgeFrob
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (n i : ℕ) (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (g : Fin (i + 1) → TruncatedWittVector p n S) :
    (rawPDLevel p hR hZ n).P (i + 1) :=
  rawExactWedge p n i hR hZ g

@[simp] theorem rawExactWedgeFrob_apply
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (n i : ℕ) (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (g : Fin (i + 1) → TruncatedWittVector p n S) :
    rawExactWedgeFrob (p := p) (R := R) (S := S) n i hR hZ g =
      rawExactWedge p n i hR hZ g := rfl

set_option maxHeartbeats 4000000 in
theorem rawFactorHom_frobenius_on_exact
     {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
     (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
     (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (g : Fin (q + 1) → TruncatedWittVector p (n + 1) S) :
    (rawFactorHomFrob (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun (q + 1)
          (rawExactWedgeFrob (p := p) (R := R) (S := S) (n + 1) q
            hR hZ (fun i => g i))) =
      E.F ((rawFactorHomFrob (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun (q + 1)
         (rawExactWedgeFrob (p := p) (R := R) (S := S) (n + 1) q hR hZ g)) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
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
        exact (rawFactorDegreeOneLinear_frobenius E n hR hZ
          (FVProComplex.RelativeDRWTarget.toImageTarget E hZ T) φ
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
        have h0 := rawFactorDegreeOneLinear_frobenius E n hR hZ
          (FVProComplex.RelativeDRWTarget.toImageTarget E hZ T) φ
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
        rw [← h0', ih]
  rw [rawFactorHomFrob_apply]
  simp only [rawFrobeniusAlgebraCross, frobeniusCross, rawExactWedgeFrob,
    rawExactWedge]
  rw [frobeniusTransport_ιMulti]
  change rawFactorPositiveDegreeAny (p := p) (R := R) (S := S) E n hR hZ T
      (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (q + 1)
        (fun i => frobPDiffToCanonicalTarget (p := p) (R := R) (S := S)
          n hR hZ (φ.map (frobUD p hR hZ (n + 1) (g i))))) = _
  rw [rawFactorPositiveDegreeAny_comp_ιMulti]
  simp only [rawFactorHomFrob]
  change _ = E.F ((rawFactorPositiveDegreeAny (p := p) (R := R) (S := S)
      E (n + 1) hR hZ T (q + 1)
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
         (fun i => frobUD p hR hZ (n + 1) (g i)))))
  have hcomp := rawFactorPositiveDegreeAny_comp_ιMulti
    (p := p) (R := R) (S := S) E (n + 1) hR hZ T (q + 1)
    (fun i => frobUD p hR hZ (n + 1) (g i))
  rw [hcomp]
  simpa [rawExactWedgeFrob, FVProComplex.levelOf] using
      (hF q g).symm

/-! The exact-generator identity extends to every positive-degree element. -/

set_option maxHeartbeats 8000000 in
theorem rawFactorHom_frobenius_positive
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n q : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P (q + 1)) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun (q + 1) x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
        (q + 1) x) := by
  let B := TruncatedWittVector p (n + 1) S
  letI : Algebra (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) := truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  have htop : x ∈ (⊤ : Submodule B ((rawPDLevel p hR hZ (n + 1)).P (q + 1))) := trivial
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
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun (q + 1) y) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
        (q + 1) y)) ?_ ?_ ?_ ?_ htop'
  · rintro y ⟨g, rfl⟩
    exact rawFactorHom_frobenius_on_exact E n q hR hZ T φ g
  · rw [(rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_zero,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_zero]
    have h := E.F_add (n := n) (i := q + 1)
      (0 : E.P (n + 1) (q + 1)) 0
    apply (add_left_cancel (a := E.F (0 : E.P (n + 1) (q + 1))))
    change E.F (0 : E.P (n + 1) (q + 1)) + (0 : E.P n (q + 1)) =
      E.F (0 : E.P (n + 1) (q + 1)) + E.F (0 : E.P (n + 1) (q + 1))
    rw [add_zero]
    simpa using h
  · intro y z _ _ hy hz
    rw [(rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_add,
      (rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).map_add,
      hy, hz]
    exact (E.F_add (n := n) (i := q + 1)
        ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun (q + 1) y)
        ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun (q + 1) z)).symm
  · intro c y _ hy
    have hcross :=
      (rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).map_smul c y
    have hleft := congrArg
      ((rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun (q + 1)) hcross
    change (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun
        (q + 1) ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun
          (q + 1) (c • y)) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun
        (q + 1) (c • y))
    rw [hleft]
    rw [(rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).map_smul]
    rw [hy]
    have hFs :
        TruncatedWittVector.truncFrobenius n c •
            E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
              hR hZ T).toFun (q + 1) y) =
          E.F (c • (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
            hR hZ T).toFun (q + 1) y) := by
      let hx : E.P (n + 1) (q + 1) :=
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun (q + 1) y
      change TruncatedWittVector.truncFrobenius n c • E.F hx =
        E.F (c • hx)
      exact (E.F_smul (n := n) (i := q + 1) (a := c) hx).symm
    calc
      _ = E.F (c • (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
            hR hZ T).toFun (q + 1) y) := hFs
      _ = _ := by
        rw [(rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).map_smul]

/-! The raw comparison map commutes with the canonical raw Frobenius. -/

set_option maxHeartbeats 10000000 in
theorem rawFactorHom_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n i : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (x : (rawPDLevel p hR hZ (n + 1)).P i) :
    (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun i
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun i x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1) hR hZ T).toFun i x) := by
  cases i with
  | zero =>
      change TruncatedWittVector p (n + 1) S at x
      change E.scalar n (TruncatedWittVector.truncFrobenius n x) =
        E.F (E.scalar (n + 1) x)
      rw [E.F_scalar]
  | succ q =>
      exact rawFactorHom_frobenius_positive E n q hR hZ T φ x

/-! The Frobenius triangle for the stage representative map.  This is the
bridge from the raw canonical square to the first quotient's representative
Frobenius; it is deliberately stated before any second quotient factor. -/

theorem rawFactorHom_stageFraw_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ) (x : (rawPDLevel p hR hZ (n + 1)).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ).map j x) =
      E.F ((rawFactorHom (p := p) (R := R) (S := S)
        E (n + 1) hR hZ T).toFun j x) := by
  change g.toFun j
      (D.factor.toFun j
        ((rawFrobeniusAlgebraCross (R := R) (S := S) p hR hZ n φ).toFun j x)) = _
  rw [htriangle j]
  exact rawFactorHom_frobenius E n j hR hZ T φ x

/-! The representative Frobenius square descends through the first quotient.
The proof uses quotient-factor computation, followed by the quotient
induction theorem; no representative of the second quotient is chosen. -/

theorem rawFactorHom_overlineFactor_frobenius
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (j : ℕ)
    (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P j) :
    g.toFun j
        ((stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV
            hR hZ D φ)).toFun j x) =
      E.F ((rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun j x) := by
  let I := stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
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
        E.F ((rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun k y) := by
    intro k y
    exact rawFactorHom_stageFraw_frobenius E n hR hZ T D g htriangle φ k y
  have hHraw : ∀ k (y : (rawPDLevel p hR hZ (n + 1)).P k),
      (rawFactorHom_overlineFactor (p := p) E n hR hZ T D g htriangle).toFun k
          (I.quotientHom.toFun k y) =
        (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
          hR hZ T).toFun k y := by
    intro k y
    exact rawFactorHom_overlineFactor_comp E n hR hZ T D g htriangle k y
  exact levelDGAHom_frobenius_triangle_of_firstQuotient E n
    (rawPDLevel p hR hZ (n + 1)) I D.level Fbar Fraw
    (rawFactorHom_overlineFactor E n hR hZ T D g htriangle) g
    (fun k y => (rawFactorHom (p := p) (R := R) (S := S) E (n + 1)
      hR hZ T).toFun k y)
    hHraw hFbar hFraw j x

/-! The actual second quotient factor for a target-side predecessor triangle.
Specializes the hypothesis-parameterized factor from RelativeDRWInitialInitiality at the
stage Frobenius supplied by a degree-one Frobenius datum. -/

noncomputable def rawFactorHom_finalFactor_ofDegreeOne
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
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
            hR hZ D φ)).toFun)
      (E.levelOf (n + 1)) := by
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData
      (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
        D.toPreviousLevelData { map := D.factor } φ).map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData Fdata hI
  let f := rawFactorHom_overlineFactor E n hR hZ T D g htriangle
  exact levelDGAHom_projectionFormulaFactor E n
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
    (stageVerschiebungMap p hR hZ n D.toPreviousLevelData) Fbar.toFun f g
    (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle)
    (rawFactorHom_overlineFactor_frobenius E n hR hZ T D g htriangle φ)

theorem rawFactorHom_finalFactor_ofDegreeOne_comp
    {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (E : FVProComplex.{v, v, w} p R S) (n : Nat)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (T : FVProComplex.RelativeDRWTarget E hZ)
    (D : PreviousLevelFactorData p hR hZ n)
    (g : LevelDGA.Hom D.level (E.levelOf n))
    (htriangle : ∀ j x,
      g.toFun j (D.factor.toFun j x) =
        (rawFactorHom (p := p) (R := R) (S := S) E n hR hZ T).toFun j x)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (i : Nat) (x : (stageOverlineLevel p hR hZ n D.toPreviousLevelData).P i) :
    (rawFactorHom_finalFactor_ofDegreeOne E n hR hZ T D g htriangle φ).toFun i
      ((finalQuotHom p
        (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
        (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
        (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
          (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
            D.toPreviousLevelData { map := D.factor } φ)
          (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun).toFun i x) =
      (rawFactorHom_overlineFactor E n hR hZ T D g htriangle).toFun i x := by
  let overline := stageOverlineLevel p hR hZ n D.toPreviousLevelData
  let Vmap := stageVerschiebungMap p hR hZ n D.toPreviousLevelData
  let Fdata := stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
    D.toPreviousLevelData { map := D.factor } φ
  let hI : StageFrobeniusKillsVerschiebungIdeal p hR hZ n
      D.toPreviousLevelData Fdata.map :=
    stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData Fdata hI
  let f := rawFactorHom_overlineFactor E n hR hZ T D g htriangle
  let hkill : LevelDGA.HomogeneousDGAIdeal.KillsIdeal
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f :=
    levelDGAHom_kills_projectionFormulaIdeal E n
    overline D.level Vmap Fbar.toFun f g
    (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle)
    (rawFactorHom_overlineFactor_frobenius E n hR hZ T D g htriangle φ)
  change
    (LevelDGA.HomogeneousDGAIdeal.quotientFactor
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f hkill).toFun i
      ((finalQuotHom p overline D.level Vmap Fbar.toFun).toFun i x) = f.toFun i x
  change
    (LevelDGA.HomogeneousDGAIdeal.quotientFactor
      (p := p) (S := S) (n := n + 1) overline
      (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f hkill).toFun i
      ((LevelDGA.HomogeneousDGAIdeal.quotientHom
        (p := p) (S := S) (n := n + 1) overline
        (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun)).toFun i x) =
      f.toFun i x
  exact LevelDGA.HomogeneousDGAIdeal.quotientFactor_comp
    (p := p) (S := S) (n := n + 1) overline
    (projectionFormulaIdeal p overline D.level Vmap Fbar.toFun) f hkill x
/-
    (p := p) (S := S) (n := n + 1)
    (stageOverlineLevel p hR hZ n D.toPreviousLevelData)
    (projectionFormulaIdeal p
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
      (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ)
        (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun)
    (rawFactorHom_overlineFactor E n hR hZ T D g htriangle)
    (levelDGAHom_kills_projectionFormulaIdeal E n
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData) D.level
      (stageVerschiebungMap p hR hZ n D.toPreviousLevelData)
      (stageFrobeniusAlgebraOverline p hR hZ D.toPreviousLevelData
        (stageFrobeniusAlgebraDataOfDegreeOne p hR hZ
          D.toPreviousLevelData { map := D.factor } φ)
        (stageFrobeniusAlgebraDataOfDegreeOne_kills_I_of_FdV hR hZ D φ)).toFun
      (rawFactorHom_overlineFactor E n hR hZ T D g htriangle) g
      (rawFactorHom_overlineFactor_stageV E n hR hZ T D g htriangle)
      (rawFactorHom_overlineFactor_frobenius E n hR hZ T D g htriangle φ)
    i x
-/

end

end DRW
