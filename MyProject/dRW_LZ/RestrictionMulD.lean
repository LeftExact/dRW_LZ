import MyProject.dRW_LZ.RestrictionLevelZero
import MyProject.dRW_LZ.CrossExterior
import MyProject.dRW_LZ.PDOmegaFVProComplex

/-!
# M1: multiplicativity and `d`-compatibility of the restriction transport

Two all-degree lemmas for the restriction transport
`restrictionTransport p hR hZ n q` of `RestrictionLevelZero.lean`:

* `restrictionTransport_mul` : `R(ω ∧ η) = R(ω) ∧ R(η)` in every pair of
  positive degrees (cast-free statement);
* `restrictionTransport_d`   : `R(d ω) = d(R(ω))` in every positive degree.

Both proofs use `Submodule.span_induction` on the exact-wedge spanning sets
(`span_pdOmega_exact_eq_top`), with the generator cases settled by the bridge
lemma `rt_coe` and `pdDeRhamDifferential_exact_iMulti`.

No `sorry`.
-/

noncomputable section

namespace DRW

universe u

open WittVector

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-! ### The coe bridge for the restriction transport -/

/-- The bridge lemma for the restriction transport: the coe of
`restrictionTransport` into the ambient exterior algebra is the generic
cross algebra hom applied to the coe.  (The statement is a `by exact` block
because it needs the restriction instances, which are not global.) -/
theorem rt_coe (n q : ℕ)
    (x : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) : by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  have hsmul : ∀ (b : TruncatedWittVector p (n + 1) S) (y : frobPDiff p hR hZ n),
      b • y = (algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) b : TruncatedWittVector p n S) • y :=
    fun b y => by
      rw [Algebra.algebraMap_eq_smul_one (R := TruncatedWittVector p (n + 1) S)
        (A := TruncatedWittVector p n S) b, smul_assoc, one_smul]
  have hsmulE : ∀ (b : TruncatedWittVector p (n + 1) S)
      (z : ExteriorAlgebra (TruncatedWittVector p n S) (frobPDiff p hR hZ n)),
      b • z = (algebraMap (TruncatedWittVector p (n + 1) S)
        (TruncatedWittVector p n S) b : TruncatedWittVector p n S) • z :=
    fun b z => by
      rw [Algebra.algebraMap_eq_smul_one (R := TruncatedWittVector p (n + 1) S)
        (A := TruncatedWittVector p n S) b, smul_assoc, one_smul]
  let ιB : frobPDiff p hR hZ n →ₗ[TruncatedWittVector p (n + 1) S]
      ExteriorAlgebra (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    { toFun := fun y => ExteriorAlgebra.ι (TruncatedWittVector p n S) y
      map_add' := by intro y z; exact map_add (ExteriorAlgebra.ι (TruncatedWittVector p n S)) y z
      map_smul' := by
        intro b y
        simp only [RingHom.id_apply]
        show ExteriorAlgebra.ι (TruncatedWittVector p n S) (b • y) =
          b • ExteriorAlgebra.ι (TruncatedWittVector p n S) y
        exact (congrArg (ExteriorAlgebra.ι (TruncatedWittVector p n S)) (hsmul b y)).trans
          ((map_smul (ExteriorAlgebra.ι (R := TruncatedWittVector p n S)
              (M := frobPDiff p hR hZ n))
            (algebraMap (TruncatedWittVector p (n + 1) S)
              (TruncatedWittVector p n S) b) y).trans
            (hsmulE b (ExteriorAlgebra.ι (TruncatedWittVector p n S) y)).symm) }
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  exact (restrictionTransport p hR hZ n q x :
    ExteriorAlgebra (TruncatedWittVector p n S) (frobPDiff p hR hZ n)) =
    @exteriorPowerCrossMapExt
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _
      (restrictionAlgebra p n)
      (frobPDiff p hR hZ (n + 1)) _ _
      (frobPDiff p hR hZ n) _ _
      (restrictionModuleInst p hR hZ n)
      (restrictionTowerInst p hR hZ n)
      (restrictionOne p hR hZ n) x.1 := by
  exact @exteriorPowerCrossMap_coe
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _
    (restrictionAlgebra p n)
    (frobPDiff p hR hZ (n + 1)) _ _
    (frobPDiff p hR hZ n) _ _
    (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n)
    (restrictionOne p hR hZ n) (q + 1) x

/-! ### Multiplicativity -/

set_option maxHeartbeats 2000000 in
/-- **Wedge multiplicativity of the restriction transport**: for `ω` of degree
`i+1` and `η` of degree `j+1`, `R(ω ∧ η) = R(ω) ∧ R(η)`.  The two sides live
in definitionally equal degrees `((j+1)+(i+1) = (j+i+1)+1)`, so no degree cast
is needed. -/
theorem restrictionTransport_mul
    {n : ℕ} (i j : ℕ)
    (ω : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (i + 1))
    (η : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (j + 1)) :
    restrictionTransport p hR hZ n (j + 1 + i)
      (@pdOmegaMul (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (i + 1) (j + 1) ω η) =
    @pdOmegaMul (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)
      (i + 1) (j + 1)
      (restrictionTransport p hR hZ n i ω)
      (restrictionTransport p hR hZ n j η) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=      restrictionTowerInst p hR hZ n
  apply Subtype.ext
  have h1 : (restrictionTransport p hR hZ n (j + 1 + i)
      (@pdOmegaMul (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (i + 1) (j + 1) ω η) :
      ExteriorAlgebra (TruncatedWittVector p n S) (frobPDiff p hR hZ n)) =
      ((@exteriorPowerCrossMapExt (TruncatedWittVector p (n + 1) S) _
        (TruncatedWittVector p n S) _ (restrictionAlgebra p n)
        (frobPDiff p hR hZ (n + 1)) _ _
        (frobPDiff p hR hZ n) _ _
        (restrictionModuleInst p hR hZ n)
        (restrictionTowerInst p hR hZ n)
        (restrictionOne p hR hZ n))
        ((@pdOmegaMul (TruncatedWittVector p (n + 1) R)
          (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
          (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
          (i + 1) (j + 1) ω η :
        ⋀[(TruncatedWittVector p (n + 1) S)]^((j + 1) + (i + 1))
          (PDDifferential (TruncatedWittVector p (n + 1) R)
            (truncVerschiebungIdealPD (n + 1) hZ))) :
      ExteriorAlgebra (TruncatedWittVector p (n + 1) S)
        (PDDifferential (TruncatedWittVector p (n + 1) R)
          (truncVerschiebungIdealPD (n + 1) hZ)))) :=
    @exteriorPowerCrossMap_coe
      (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _
      (restrictionAlgebra p n)
      (frobPDiff p hR hZ (n + 1)) _ _
      (frobPDiff p hR hZ n) _ _
      (restrictionModuleInst p hR hZ n)
      (restrictionTowerInst p hR hZ n)
      (restrictionOne p hR hZ n) ((j + 1) + (i + 1)) _
  rw [h1]
  rw [pdOmegaMul_coe]
  rw [pdOmegaMul_coe]
  rw [rt_coe p hR hZ n i ω]
  rw [rt_coe p hR hZ n j η]
  exact @exteriorPowerCrossMapExt_map_mul
    (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ (restrictionAlgebra p n)
    (frobPDiff p hR hZ (n + 1)) _ _
    (frobPDiff p hR hZ n) _ _
    (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n)
    (restrictionOne p hR hZ n) ω.1 η.1

/-! ### Compatibility with the differential -/

/-- Degree-one special case of `d`-compatibility: the restriction transport of
the differential of a scalar is the differential of the truncated scalar. -/
theorem restrictionTransport_d_zero
    {n : ℕ} (b : TruncatedWittVector p (n + 1) S) :
    restrictionTransport p hR hZ n 0
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ) 0 b) =
    @pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) 0
      (truncSHom p n b) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  rw [restrictionTransport_def]
  change (@exteriorPowerCrossMap (TruncatedWittVector p (n + 1) S) _
    (TruncatedWittVector p n S) _ (restrictionAlgebra p n) (frobPDiff p hR hZ n) _ _
    (frobPDiff p hR hZ (n + 1)) _ _ 1 (restrictionModuleInst p hR hZ n)
    (restrictionTowerInst p hR hZ n) (restrictionOne p hR hZ n))
    (pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
      (TruncatedWittVector p (n + 1) S) (truncVerschiebungIdealPD (n + 1) hZ) 0 b :
      @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) 1) =
  @pdDeRhamDifferential (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
    (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) 0 (truncSHom p n b)
  rw [pdDeRhamDifferential_zero (A := TruncatedWittVector p (n + 1) R)
    (B := TruncatedWittVector p (n + 1) S) (γ := truncVerschiebungIdealPD (n + 1) hZ)]
  have hh := @exteriorPowerCrossMap_ιMulti (TruncatedWittVector p (n + 1) S) _
      (TruncatedWittVector p n S) _ (restrictionAlgebra p n) (frobPDiff p hR hZ n) _ _
      (frobPDiff p hR hZ (n + 1)) _ _ 1 (restrictionModuleInst p hR hZ n)
      (restrictionTowerInst p hR hZ n) (restrictionOne p hR hZ n)
      (fun _ : Fin 1 => universalPDDerivation (TruncatedWittVector p (n + 1) R)
        (truncVerschiebungIdealPD (n + 1) hZ) b)
  rw [hh]
  rw [pdDeRhamDifferential_zero (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ)]
  exact congrArg (exteriorPower.ιMulti (TruncatedWittVector p n S) 1)
    (funext fun i => restrictionOne_d p hR hZ n b)

/-- **`d`-compatibility of the restriction transport**: for `ω` of positive
degree `q+1`, `R(d ω) = d(R(ω))`. -/
theorem restrictionTransport_d
    {n : ℕ} (q : ℕ)
    (ω : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1)) :
    restrictionTransport p hR hZ n (q + 1)
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (q + 1) ω) =
    @pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1)
      (restrictionTransport p hR hZ n q ω) := by
  letI : Algebra (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) :=
    truncatedWittAlg p hR hZ (n + 1)
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  letI : Algebra (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) := restrictionAlgebra p n
  letI : Module (TruncatedWittVector p (n + 1) S)
      (frobPDiff p hR hZ n) := restrictionModuleInst p hR hZ n
  letI : IsScalarTower (TruncatedWittVector p (n + 1) S)
      (TruncatedWittVector p n S) (frobPDiff p hR hZ n) :=
    restrictionTowerInst p hR hZ n
  set_option maxHeartbeats 1000000 in
  let P : @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
      (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
      (truncVerschiebungIdealPD (n + 1) hZ) (q + 1) → Prop := fun u =>
    restrictionTransport p hR hZ n (q + 1)
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (q + 1) u) =
    @pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) (q + 1)
      (restrictionTransport p hR hZ n q u)
  have hgen : ∀ g : Fin (q + 1) → TruncatedWittVector p (n + 1) S, P
      (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
        (fun k => universalPDDerivation (TruncatedWittVector p (n + 1) R) (truncVerschiebungIdealPD (n + 1) hZ) (g k))) := by
    intro g
    unfold P
    rw [pdDeRhamDifferential_exact_iMulti (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (γ := truncVerschiebungIdealPD (n + 1) hZ) q g]
    rw [restrictionTransport_zero p hR hZ n (q + 1)]
    rw [restrictionTransport_ιMulti p hR hZ n q]
    simp only [restrictionOne_d p hR hZ n]
    exact (pdDeRhamDifferential_exact_iMulti (A := TruncatedWittVector p n R)
      (B := TruncatedWittVector p n S) (γ := truncVerschiebungIdealPD n hZ) q
      (fun k => truncSHom p n (g k))).symm
  have hzero : P 0 := by
    unfold P
    rw [pdDeRhamDifferential_zero_of_zero
      (A := TruncatedWittVector p (n + 1) R) (B := TruncatedWittVector p (n + 1) S)
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (n := q + 1)]
    rw [restrictionTransport_zero p hR hZ n (q + 1)]
    rw [restrictionTransport_zero p hR hZ n q]
    exact (pdDeRhamDifferential_zero_of_zero
      (A := TruncatedWittVector p n R) (B := TruncatedWittVector p n S)
      (γ := truncVerschiebungIdealPD n hZ) (n := q + 1)).symm
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    intro u v hu hv
    unfold P at hu hv ⊢
    rw [pdDeRhamDifferential_add
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) u v]
    rw [restrictionTransport_add p hR hZ n (q + 1)]
    rw [restrictionTransport_add p hR hZ n q]
    rw [pdDeRhamDifferential_add (γ := truncVerschiebungIdealPD n hZ) (q + 1)]
    rw [hu, hv]
  have hsmul : ∀ b : TruncatedWittVector p (n + 1) S, ∀ u, P u → P (b • u) := by
    intro b u hu
    unfold P at hu ⊢
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD (n + 1) hZ) (q + 1) b u]
    rw [restrictionTransport_add p hR hZ n (q + 1)]
    rw [restrictionTransport_smul p hR hZ n (q + 1) b
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        (q + 1) u)]
    rw [hu]
    rw [restrictionTransport_smul p hR hZ n q b u]
    rw [pdDeRhamDifferential_smul_leibniz
      (γ := truncVerschiebungIdealPD n hZ) (q + 1) (truncSHom p n b)
      (restrictionTransport p hR hZ n q u)]
    congr 1
    exact (restrictionTransport_mul p hR hZ (n := n) 0 q
      (@pdDeRhamDifferential (TruncatedWittVector p (n + 1) R)
        (TruncatedWittVector p (n + 1) S) _ _ (truncatedWittAlg p hR hZ (n + 1))
        (truncVerschiebungIdeal (n + 1) hZ) (truncVerschiebungIdealPD (n + 1) hZ)
        0 b) u).trans
      (by rw [restrictionTransport_d_zero p hR hZ (n := n) b])
  have hspan : Submodule.span (TruncatedWittVector p (n + 1) S)
      (Set.range fun g : Fin (q + 1) → TruncatedWittVector p (n + 1) S =>
        (exteriorPower.ιMulti (TruncatedWittVector p (n + 1) S) (q + 1)
          fun k => universalPDDerivation (TruncatedWittVector p (n + 1) R) (truncVerschiebungIdealPD (n + 1) hZ) (g k) :
          @PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
            (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
            (truncVerschiebungIdealPD (n + 1) hZ) (q + 1))) = ⊤ :=
    span_pdOmega_exact_eq_top (A := TruncatedWittVector p (n + 1) R)
      (B := TruncatedWittVector p (n + 1) S)
      (truncVerschiebungIdealPD (n + 1) hZ) q
  have htop : ω ∈ (⊤ : Submodule (TruncatedWittVector p (n + 1) S)
      (@PDOmega (TruncatedWittVector p (n + 1) R) (TruncatedWittVector p (n + 1) S) _ _
        (truncatedWittAlg p hR hZ (n + 1)) (truncVerschiebungIdeal (n + 1) hZ)
        (truncVerschiebungIdealPD (n + 1) hZ) (q + 1))) := trivial
  rw [← hspan] at htop
  exact Submodule.span_induction (p := fun y (_ : y ∈ _) => P y)
    (by rintro y ⟨g, rfl⟩; exact hgen g)
    (by simpa using hzero)
    (by intro u v _ _ hu hv; exact hadd u v hu hv)
    (by intro c u _ hu; exact hsmul c u hu)
    htop

end DRW

end
