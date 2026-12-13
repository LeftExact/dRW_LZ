import MyProject.dRW_LZ.LevelDGA
import MyProject.dRW_LZ.PDOmegaFVProComplex
import MyProject.dRW_LZ.RestrictionLevelZero
import MyProject.dRW_LZ.PDOmegaLevelLift

/-!
# The raw PD de Rham level as a `LevelDGA`

Packs the universal PD de Rham complex
`U_n = PDOmega(W_n(R), W_n(S), gamma_n)` of a fixed level `n` into a
`LevelDGA p S n` — the object that the induction step of Theorem 5.6 takes
quotients of.  All fields are lifted directly from the corresponding
`pdOmegaMul` / `pdOmegaOne` / `pdDeRhamDifferential` lemmas already proved in
`PDOmegaGradedAlgebra.lean` / `PDOmegaFVProComplex.lean`.

No `sorry`.
-/

noncomputable section

universe u v

namespace DRW

open WittVector

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- The canonical PD-differential carrier used by `rawPDLevel`.
Naming the embedded algebra witness prevents downstream generator statements
from accidentally introducing a second, definitionally different instance. -/
abbrev rawPDDifferential (n : ℕ) :=
  @PDDifferential (TruncatedWittVector p n S) _
    (TruncatedWittVector p n R) _ (truncatedWittAlg p hR hZ n)
    (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)

/-- The raw PD de Rham DGA at level `n`:
`U_n = PDOmega(W_n(R), W_n(S), gamma_n)` bundled as a `LevelDGA`. -/
def rawPDLevel (n : ℕ) : LevelDGA p S n where
  P := fun i => @PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      _ _ (truncatedWittAlg p hR hZ n) (truncVerschiebungIdeal n hZ)
      (truncVerschiebungIdealPD n hZ) i
  addCommGroup := fun i => @pdOmegaAddCommGroup (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i
  module := fun i => @pdOmegaModuleB (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ) i
  mul := @pdOmegaMul (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)
  one := @pdOmegaOne (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)
  d := @pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n)
      (truncVerschiebungIdeal n hZ) (truncVerschiebungIdealPD n hZ)
  scalar := fun x => x
  d_sq := by
    intro i ω
    exact @pdDeRhamDifferential_sq (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i ω
  d_add := by
    intro i ω η
    exact @pdDeRhamDifferential_add (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i ω η
  mul_add := by
    intro i j ω η ζ
    exact @pdOmegaMul_add (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i j ω η ζ
  add_mul := by
    intro i j ω η ζ
    exact @pdOmegaMul_add_left (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i j ω η ζ
  one_mul := by
    intro i ω
    exact @pdOmegaMul_one (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i ω
  mul_one := by
    intro i ω
    exact @pdOmegaMul_one_right (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i ω (by omega)
  mul_assoc := by
    intro i j k ω η ζ
    exact @pdOmegaMul_assoc (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i j k ω η ζ
      (by omega : k + (j + i) = (k + j) + i)
  d_mul := by
    intro i j ω η
    exact @pdDeRhamDifferential_mul (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) _ _ (truncatedWittAlg p hR hZ n) _
      (truncVerschiebungIdealPD n hZ) i j ω η
  scalar_mul := by
    intro x y; rfl
  scalar_one := by rfl
  scalar_mul' := by
    intro i a ω; rfl

/-- The raw degree-one product is alternating. Every one-form lies in the
image of the exterior-algebra generator because the degree-one exterior
power is the range of `ι`; its square-zero and pairwise swap laws therefore
follow from the defining exterior-algebra relations. -/
theorem rawPDLevel_alternating (n : ℕ) :
    HasAlternatingMulDegreeOne (rawPDLevel p hR hZ n) where
  mul_swap := by
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    intro x y
    dsimp [rawPDLevel] at x y ⊢
    change pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) x y =
      -pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) y x
    have hx : (x : ExteriorAlgebra (TruncatedWittVector p n S)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ))) ∈
        LinearMap.range (ExteriorAlgebra.ι (TruncatedWittVector p n S)) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_one] using x.property
    have hy : (y : ExteriorAlgebra (TruncatedWittVector p n S)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ))) ∈
        LinearMap.range (ExteriorAlgebra.ι (TruncatedWittVector p n S)) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_one] using y.property
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    apply Subtype.ext
    change (pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) x y :
          ExteriorAlgebra (TruncatedWittVector p n S)
            (PDDifferential (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD n hZ))) =
      -((pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) y x :
          ExteriorAlgebra (TruncatedWittVector p n S)
            (PDDifferential (TruncatedWittVector p n R)
              (truncVerschiebungIdealPD n hZ))))
    rw [pdOmegaMul_coe, pdOmegaMul_coe]
    rw [← ha, ← hb]
    have h := ExteriorAlgebra.ι_add_mul_swap
      (R := TruncatedWittVector p n S) a b
    exact eq_neg_iff_add_eq_zero.mpr h
  mul_sq := by
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    intro x
    dsimp [rawPDLevel] at x ⊢
    change pdOmegaMul (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) x x = 0
    have hx : (x : ExteriorAlgebra (TruncatedWittVector p n S)
        (PDDifferential (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD n hZ))) ∈
        LinearMap.range (ExteriorAlgebra.ι (TruncatedWittVector p n S)) := by
      simpa [ExteriorAlgebra.exteriorPower, pow_one] using x.property
    obtain ⟨a, ha⟩ := hx
    apply Subtype.ext
    rw [pdOmegaMul_coe, ← ha, ExteriorAlgebra.ι_sq_zero]
    simp

/-- The raw PD de Rham level satisfies signed graded interchange in every
pair of degrees. Positive-degree cases reduce to the exterior-algebra
Koszul law; mixed and degree-zero cases are handled with the concrete
`PDOmega` casts used by `LevelDGA.mul`. -/
theorem rawPDLevel_graded_comm (n : ℕ) {i j : ℕ}
    (x : (rawPDLevel p hR hZ n).P i)
    (y : (rawPDLevel p hR hZ n).P j) :
    (rawPDLevel p hR hZ n).mul x y =
      Eq.mp (congrArg (rawPDLevel p hR hZ n).P (Nat.add_comm i j))
        (((-1 : ℤ) ^ (i * j)) • (rawPDLevel p hR hZ n).mul y x) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) i at x
  change PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) j at y
  change pdOmegaMul (TruncatedWittVector p n R) (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD n hZ) x y =
    Eq.mp (congrArg (PDOmega (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ))
      (Nat.add_comm i j))
      (((-1 : ℤ) ^ (i * j)) • pdOmegaMul
        (TruncatedWittVector p n R) (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD n hZ) y x)
  cases i with
  | zero =>
      cases j with
      | zero =>
          simp [pdOmegaMul, pdOmegaCast, eq_mp_eq_pdOmegaCast,
            eq_mp_self, mul_comm]
      | succ j =>
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast, eq_mp_eq_pdOmegaCast,
            pdOmegaCast_coe_transport, one_smul]
  | succ i =>
      cases j with
      | zero =>
          apply Subtype.ext
          simp [pdOmegaMul, pdOmegaCast, eq_mp_eq_pdOmegaCast,
            pdOmegaCast_coe_transport, one_smul]
      | succ j =>
          apply Subtype.ext
          rw [eq_mp_eq_pdOmegaCast]
          rw [pdOmegaCast_coe_transport]
          rw [← Int.cast_smul_eq_zsmul
            (R := TruncatedWittVector p n S)]
          rw [Submodule.coe_smul]
          rw [pdOmegaMul_coe, pdOmegaMul_coe]
          rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
          exact exterior_commute_homogeneous
            (A := TruncatedWittVector p n R)
            (B := TruncatedWittVector p n S)
            (γ := truncVerschiebungIdealPD n hZ) i j
            x.1 x.property y.1 y.property
          all_goals omega
          <;> omega

/-- Degree-zero scalars are central in the raw PD de Rham algebra. -/
theorem rawPDLevel_central (n : ℕ) {i : ℕ}
    (ω : (rawPDLevel p hR hZ n).P i)
    (a : TruncatedWittVector p n S) :
    Eq.mp (congrArg (rawPDLevel p hR hZ n).P (by omega : 0 + i = i))
      ((rawPDLevel p hR hZ n).mul ω ((rawPDLevel p hR hZ n).scalar a)) =
        a • ω := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  cases i with
  | zero =>
      dsimp [rawPDLevel] at ω ⊢
      exact mul_comm ω a
  | succ i =>
      dsimp [rawPDLevel] at ω ⊢
      have houter : 0 + (i + 1) = i + 1 := by omega
      rw [pdOmegaMul_succ_zero]
      have hinner : (by omega : i + 1 = 0 + (i + 1)) = houter.symm :=
        Subsingleton.elim _ _
      rw [hinner]
      exact eq_mp_congrArg_symm' houter (a • ω)

/-- The raw PD de Rham differential is relative to the base Witt algebra.
This is the base-relative law that the first and second quotient stages must
inherit. -/
theorem rawPDLevel_relative (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (r : TruncatedWittVector p n R) :
    pdDeRhamDifferential (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0
      (algebraMap (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) r) = 0 := by
  rw [pdDeRhamDifferential_zero, universalPDDerivation_algebraMap]
  exact @ιMulti_one_zero (TruncatedWittVector p n R)
    (TruncatedWittVector p n S) _ _ _ _ (truncVerschiebungIdealPD n hZ)

/-- The raw PD de Rham level satisfies the defining PD-derivation formula on
its divided-power ideal. This is the concrete raw-stage instance of the
paper's Lemma 5.4 and will be the seed for transporting the law through the
two quotient stages. -/
theorem rawPDLevel_pd (n : ℕ)
    [Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S)]
    (b : truncVerschiebungIdeal n hZ) (k : ℕ) :
    pdDeRhamDifferential (TruncatedWittVector p n R)
        (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0
        ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b) =
      ((truncVerschiebungIdealPD n hZ).gamma k b : TruncatedWittVector p n S) •
        pdDeRhamDifferential (TruncatedWittVector p n R)
          (TruncatedWittVector p n S) (truncVerschiebungIdealPD n hZ) 0
          (b : TruncatedWittVector p n S) := by
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero,
    ← ιMulti_one_smul]
  congr 1
  funext i
  exact universalPDDerivation_pd
    (A := TruncatedWittVector p n R) (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD n hZ) b k
