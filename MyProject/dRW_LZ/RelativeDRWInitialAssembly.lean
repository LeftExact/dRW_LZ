import MyProject.dRW_LZ.Standard
import MyProject.dRW_LZ.RecursiveFiniteStage
import MyProject.dRW_LZ.OddSquare

namespace DRW

noncomputable section

universe v

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- The level-indexed I/J quotient witness for the recursive construction.
The fields are the actual quotient maps, not placeholders for global complexes. -/
noncomputable def recursiveLevelStandardStep (n : ℕ) :
    LevelStandardConstructionStep (p := p) (R := R) (S := S) n where
  previous := (recursiveDegreeOneSuccessorData hR hZ n).stage.prev.level
  raw := rawPDLevel p hR hZ (n + 1)
  overline := stageOverlineLevel p hR hZ n
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
  final := algebraFinalLevelAt hR hZ n
    (recursiveDegreeOneSuccessorData hR hZ n).stage
  raw_to_overline := stageOverlineQuotHom p hR hZ n
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
  overline_to_final := finalQuotHom p
    (stageOverlineLevel p hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
    (recursiveDegreeOneSuccessorData hR hZ n).stage.prev.level
    (stageVerschiebungMap p hR hZ n
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
    (stageFrobeniusAlgebraOverline p hR hZ
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
      (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun
  raw_to_overline_surjective := fun i =>
    LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
      (p := p) (C := rawPDLevel p hR hZ (n + 1))
      (stageVerschiebungIdeal p hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev) i
  overline_to_final_surjective := fun i => by
    exact LevelDGA.HomogeneousDGAIdeal.quotientHom_surjective
      (p := p) (C := stageOverlineLevel p hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
      (projectionFormulaIdeal p
      (stageOverlineLevel p hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
      (recursiveDegreeOneSuccessorData hR hZ n).stage.prev.level
      (stageVerschiebungMap p hR hZ n
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev)
      (stageFrobeniusAlgebraOverline p hR hZ
        (recursiveDegreeOneSuccessorData hR hZ n).stage.prev
        (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw
        (recursiveDegreeOneSuccessorData hR hZ n).stage.Fraw_kills_I).toFun) i

theorem recursiveLevelStandardStep_previous (n : ℕ) :
    (recursiveLevelStandardStep hR hZ n).previous =
      recursivePreviousLevel hR hZ n := by
  exact (recursivePreviousLevel_eq_stage_prev hR hZ n).symm

theorem recursiveLevelStandardStep_final (n : ℕ) :
    (recursiveLevelStandardStep hR hZ n).final =
      recursivePreviousLevel hR hZ (n + 1) := by
  exact (recursivePreviousLevel_succ_eq_stage hR hZ n).symm

/-- The canonical global family of finite levels; no stabilization choice is
used in this definition. -/
abbrev relativeDRWLevel (n : ℕ) : LevelDGA p S n :=
  recursivePreviousLevel hR hZ n

/-- The recursively constructed finite level inherits the signed graded
commutativity law from its raw PD presentation. The comparison map is the
actual composite of the two quotient projections and is degreewise
surjective. -/
theorem relativeDRWLevel_graded_comm (n : ℕ) {i j : ℕ}
    (x : (relativeDRWLevel hR hZ n).P i)
    (y : (relativeDRWLevel hR hZ n).P j) :
    (relativeDRWLevel hR hZ n).mul x y =
      Eq.mp (congrArg (relativeDRWLevel hR hZ n).P (Nat.add_comm i j))
        (((-1 : ℤ) ^ (i * j)) • (relativeDRWLevel hR hZ n).mul y x) := by
  let f := recursivePreviousFactor hR hZ n
  have hsurj : ∀ k, Function.Surjective (f.toFun k) := by
    intro k
    cases n with
    | zero =>
        exact Function.surjective_id
    | succ n =>
        simpa [f, recursivePreviousFactor, recursivePreviousLevel] using
          (algebraFinalQuotHom_surjective hR hZ n k
            (recursiveDegreeOneSuccessorData hR hZ n).stage)
  simpa [relativeDRWLevel, f, recursivePreviousFactor,
      recursivePreviousLevel] using
    (LevelDGA.Hom.map_graded_comm_of_surjective f hsurj
      (fun {a b} u v => rawPDLevel_graded_comm p hR hZ n u v) x y)

/-- Strict graded commutativity of every level of the tower: odd-degree
elements square to zero.  It descends from the raw PD de Rham level along
the surjective quotient factor. -/
theorem relativeDRWLevel_odd_sq (n : ℕ) {i : ℕ} (hi : Odd i)
    (x : (relativeDRWLevel hR hZ n).P i) :
    (relativeDRWLevel hR hZ n).mul x x = 0 := by
  let f := recursivePreviousFactor hR hZ n
  have hsurj : ∀ k, Function.Surjective (f.toFun k) := by
    intro k
    cases n with
    | zero =>
        exact Function.surjective_id
    | succ n =>
        simpa [f, recursivePreviousFactor, recursivePreviousLevel] using
          (algebraFinalQuotHom_surjective hR hZ n k
            (recursiveDegreeOneSuccessorData hR hZ n).stage)
  exact LevelDGA.Hom.map_odd_sq_of_surjective f hsurj
    (fun {_} h u => rawPDLevel_odd_sq hR hZ n h u) hi x

/-- The adjacent restriction in the canonical recursive tower. -/
noncomputable def relativeDRWRestriction (n : ℕ) :
    LevelDGA.CrossLevelHom (relativeDRWLevel hR hZ (n + 1))
      (relativeDRWLevel hR hZ n) :=
  (recursiveRestrictionStep hR hZ n).map

/-- The canonical pro-complex obtained from the recursive quotient tower. -/
noncomputable def relativeDRWComplex : FVProComplex p R S where
  P := fun n i => (relativeDRWLevel hR hZ n).P i
  addCommGroup := fun n i => (relativeDRWLevel hR hZ n).addCommGroup i
  module := fun n i => (relativeDRWLevel hR hZ n).module i
  mul := fun {n i j} => (relativeDRWLevel hR hZ n).mul (i := i) (j := j)
  one := fun n => (relativeDRWLevel hR hZ n).one
  d := fun {n i} => (relativeDRWLevel hR hZ n).d (i := i)
  R := fun {n i} => (relativeDRWRestriction hR hZ n).toFun i
  R_zero := by intro n i; exact (relativeDRWRestriction hR hZ n).map_zero
  R_neg := by intro n i x; exact (relativeDRWRestriction hR hZ n).map_neg x
  R_add := by intro n i x y; exact (relativeDRWRestriction hR hZ n).map_add x y
  R_mul := by intro n i j x y; exact (relativeDRWRestriction hR hZ n).map_mul x y
  R_one := by intro n; exact (relativeDRWRestriction hR hZ n).map_one
  R_d := by intro n i x; exact (relativeDRWRestriction hR hZ n).map_d x
  F := fun {n i} => (recursiveEdgeExtension hR hZ n).toFun i
  V := fun {n i} => recursiveEdgeV hR hZ n i
  R_F := by intro n i x; exact recursiveRestrictionStep_R_F hR hZ x
  R_V := by intro n i x; exact recursiveRestrictionStep_R_V hR hZ (n := n + 1) x
  scalar := fun n => (relativeDRWLevel hR hZ n).scalar
  R_scalar := by
    intro n x
    exact (relativeDRWRestriction hR hZ n).map_scalar x
  scalar_mul := by intro n x y; exact (relativeDRWLevel hR hZ n).scalar_mul x y
  scalar_one := by intro n; exact (relativeDRWLevel hR hZ n).scalar_one
  d_sq := by intro n i x; exact (relativeDRWLevel hR hZ n).d_sq x
  d_add := by intro n i x y; exact (relativeDRWLevel hR hZ n).d_add x y
  mul_add := by intro n i j x y z; exact (relativeDRWLevel hR hZ n).mul_add x y z
  add_mul := by intro n i j x y z; exact (relativeDRWLevel hR hZ n).add_mul x y z
  one_mul := by intro n i x; exact (relativeDRWLevel hR hZ n).one_mul x
  mul_one := by intro n i x; exact (relativeDRWLevel hR hZ n).mul_one x
  mul_assoc := by intro n i j k x y z; exact (relativeDRWLevel hR hZ n).mul_assoc x y z
  d_mul := by intro n i j x y; exact (relativeDRWLevel hR hZ n).d_mul x y
  F_add := by intro n i x y; exact (recursiveEdgeExtension hR hZ n).map_add x y
  V_add := by intro n i x y; exact recursiveEdgeV_add hR hZ n i x y
  F_mul := by intro n i j x y; exact (recursiveEdgeExtension hR hZ n).map_mul x y
  FV := by intro n i x; exact recursiveEdge_FV hR hZ n i x
  FdV := by intro n i x; exact recursiveEdge_FdV hR hZ n i x
  proj := by intro n i j x y; exact recursiveEdge_proj hR hZ n x y
  FdTeich := by intro n a; exact recursiveEdge_FdTeich hR hZ n a
  scalar_mul' := by intro n i a x; exact (relativeDRWLevel hR hZ n).scalar_mul' a x
  d_scalar_p := by intro n; exact recursiveLevel_d_scalar_p hR hZ n
  dV_one_zero := by intro n; exact recursiveEdge_dV_one_zero hR hZ n
  F_scalar := by intro n x; exact recursiveEdge_F_scalar hR hZ n x
  V_scalar := by intro n x; exact recursiveEdge_V_scalar hR hZ n x

/-- The public assembled complex is relative over the canonical truncated
Witt algebra. The proof first reduces its operations to the recursive final
level, where the raw-to-quotient factor already transports the law. -/
theorem relativeDRWComplex_relative_formula (n : ℕ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    ∀ r : TruncatedWittVector p n R,
      (relativeDRWComplex hR hZ).d
        ((relativeDRWComplex hR hZ).scalar n
          (algebraMap (TruncatedWittVector p n R)
            (TruncatedWittVector p n S) r)) = 0 := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change ∀ r : TruncatedWittVector p n R,
    (relativeDRWLevel hR hZ n).d
      ((relativeDRWLevel hR hZ n).scalar
        (algebraMap (TruncatedWittVector p n R)
          (TruncatedWittVector p n S) r)) = 0
  exact recursiveLevel_relative hR hZ n

/-- The public assembled complex has the PD-derivation identity on the
canonical divided-power ideal, descended through both quotient stages. -/
theorem relativeDRWComplex_pd_formula (n : ℕ) :
    letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
      truncatedWittAlg p hR hZ n
    ∀ (b : truncVerschiebungIdeal n hZ) (k : ℕ),
      (relativeDRWComplex hR hZ).d
          ((relativeDRWComplex hR hZ).scalar n
            ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b)) =
        ((truncVerschiebungIdealPD n hZ).gamma k b :
          TruncatedWittVector p n S) •
          (relativeDRWComplex hR hZ).d
            ((relativeDRWComplex hR hZ).scalar n
              (b : TruncatedWittVector p n S)) := by
  letI : Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
    truncatedWittAlg p hR hZ n
  change ∀ (b : truncVerschiebungIdeal n hZ) (k : ℕ),
    (relativeDRWLevel hR hZ n).d
        ((relativeDRWLevel hR hZ n).scalar
          ((truncVerschiebungIdealPD n hZ).gamma (k + 1) b)) =
      ((truncVerschiebungIdealPD n hZ).gamma k b :
        TruncatedWittVector p n S) •
        (relativeDRWLevel hR hZ n).d
          ((relativeDRWLevel hR hZ n).scalar
            (b : TruncatedWittVector p n S))
  exact recursiveLevel_pd hR hZ n

/-- Degree-zero scalars act centrally on the public assembled complex; this
is the recursive quotient centrality theorem expressed on the FV carrier. -/
theorem relativeDRWComplex_central_formula (n : ℕ) :
    ∀ {i : ℕ} (ω : (relativeDRWComplex hR hZ).P n i)
      (a : TruncatedWittVector p n S),
      Eq.mp (congrArg ((relativeDRWComplex hR hZ).P n)
        (by omega : 0 + i = i))
        ((relativeDRWComplex hR hZ).mul ω
          ((relativeDRWComplex hR hZ).scalar n a)) = a • ω := by
  intro i ω a
  exact recursiveLevel_central hR hZ n ω a

/-- Degree-one exterior alternation on the public assembled complex, obtained
from the independent square-zero and skew-symmetry laws on the raw stage. -/
theorem relativeDRWComplex_alternating_formula (n : ℕ) :
    HasAlternatingMulDegreeOne (relativeDRWLevel hR hZ n) :=
  recursiveLevel_alternating hR hZ n


/-! ## R5.2 Degree-zero identification

Target: `(relativeDRWComplex hR hZ).P n 0 ≃ TruncatedWittVector p n S`.
Degree 0 of `rawPDLevel` is definitionally truncated Witt vectors. The
remaining work is to show both quotient ideals vanish in degree 0.
-/

/-- Degree 0 of the raw PD de Rham level is definitionally truncated Witt vectors. -/
theorem rawPDLevel_P_zero (n : ℕ) :
    (rawPDLevel p hR hZ n).P 0 = TruncatedWittVector p n S :=
  rfl

/-- The raw scalar map is the identity on truncated Witt vectors. -/
theorem rawPDLevel_scalar_eq (n : ℕ) (x : TruncatedWittVector p n S) :
    (rawPDLevel p hR hZ n).scalar x = x :=
  rfl

/-- The base recursive level is the raw PD level. -/
theorem relativeDRWLevel_zero :
    relativeDRWLevel (p := p) (S := S) hR hZ 0 = rawPDLevel p hR hZ 0 :=
  rfl

/-- R5.2 base case: degree 0 of the assembled complex at Witt level 0. -/
noncomputable def relativeDRWComplex_degree_zero_of_zero :
    (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P 0 0 ≃
      TruncatedWittVector p 0 S :=
  Equiv.cast (by
    change (rawPDLevel p hR hZ 0).P 0 = TruncatedWittVector p 0 S
    rfl)

/-- If every degree-0 seed is zero, the generated homogeneous ideal is trivial
in degree 0. -/
theorem LevelDGA.HomogeneousDGAIdeal.carrier_zero_eq_bot_of_seeds
    {n : ℕ} {C : LevelDGA p S n}
    (seeds : ∀ i, Submodule (TruncatedWittVector p n S) (C.P i))
    (hseeds : ∀ x : C.P 0, x ∈ seeds 0 → x = 0) :
    (LevelDGA.HomogeneousDGAIdeal.fromSeeds C seeds).carrier 0 = ⊥ := by
  ext x
  constructor
  · intro hx
    change LevelDGA.DGAIdealMember C seeds 0 x at hx
    have H : ∀ i (y : C.P i), LevelDGA.DGAIdealMember C seeds i y →
        i = 0 → y = 0 := by
      intro i y hy
      induction hy with
      | ofSeed z hz =>
          intro hi; cases hi; exact hseeds z hz
      | zero =>
          intro; rfl
      | add a b _ _ iha ihb =>
          intro hi; cases hi
          simp [iha rfl, ihb rfl]
      | neg a _ iha =>
          intro hi; cases hi
          simp [iha rfl]
      | smul c a _ iha =>
          intro hi; cases hi
          simp [iha rfl]
      | @mulLeft i j y a _ iha =>
          intro hi
          rcases Nat.eq_zero_of_add_eq_zero hi with ⟨hi0, hj0⟩
          cases hi0; cases hj0
          simp [iha rfl, LevelDGA.mul_zero]
      | @mulRight i j a y _ iha =>
          intro hi
          rcases Nat.eq_zero_of_add_eq_zero hi with ⟨hi0, hj0⟩
          cases hi0; cases hj0
          simp [iha rfl, LevelDGA.zero_mul]
      | @dMem i a _ =>
          intro hi
          exact (Nat.succ_ne_zero i hi).elim
    exact (Submodule.mem_bot _).2 (H 0 x hx rfl)
  · intro hx
    have hx0 : x = 0 := (Submodule.mem_bot _).1 hx
    subst hx0
    exact LevelDGA.DGAIdealMember.zero

/-- Truncated Verschiebung kills zero. -/
theorem truncVerschiebung_zero (n : ℕ) :
    TruncatedWittVector.truncVerschiebung (p := p) (R := S) n
        (0 : TruncatedWittVector p n S) =
      (0 : TruncatedWittVector p (n + 1) S) := by
  have h := TruncatedWittVector.truncVerschiebung_add (p := p) (R := S) n
    (0 : TruncatedWittVector p n S) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

/-- On degree 0, evaluating a Verschiebung expression is truncated Verschiebung of
the evaluated coefficient expression. -/
theorem evalRaw_VexprAcc_degree_zero (n : ℕ)
    (c : TruncatedWittVector p n S) :
    (e : RawFormExpr p R S n 0) →
      evalRaw (p := p) (R := R) (S := S) hR hZ (n + 1) 0 (VexprAcc p 0 c e) =
        TruncatedWittVector.truncVerschiebung (p := p) (R := S) n
          (c * evalRaw (p := p) (R := R) (S := S) hR hZ n 0 e)
  | .zero => by
      simp [VexprAcc, evalRaw, mul_zero, truncVerschiebung_zero]
  | .add a b => by
      simp only [VexprAcc, evalRaw]
      rw [evalRaw_VexprAcc_degree_zero n c a, evalRaw_VexprAcc_degree_zero n c b,
        mul_add, TruncatedWittVector.truncVerschiebung_add]
  | .neg a => by
      simp only [VexprAcc, evalRaw]
      rw [evalRaw_VexprAcc_degree_zero n c a, mul_neg,
        show TruncatedWittVector.truncVerschiebung (p := p) (R := S) n (-(c *
            evalRaw (p := p) (R := R) (S := S) hR hZ n 0 a)) =
          -TruncatedWittVector.truncVerschiebung (p := p) (R := S) n
            (c * evalRaw (p := p) (R := R) (S := S) hR hZ n 0 a) by
          simpa using TruncatedWittVector.truncVerschiebung_zsmul (p := p) (R := S) n (-1)
            (c * evalRaw (p := p) (R := R) (S := S) hR hZ n 0 a)]
  | .smul d a => by
      simpa [VexprAcc, evalRaw, mul_assoc] using
        evalRaw_VexprAcc_degree_zero n (c * d) a
  | .coeff b => by
      simp [VexprAcc, evalRaw]

/-- If a degree-0 expression evaluates to zero, its Verschiebung image is zero. -/
theorem evalRaw_Vexpr_degree_zero_of_eval_zero (n : ℕ)
    (e : RawFormExpr p R S n 0)
    (he : evalRaw (p := p) (R := R) (S := S) hR hZ n 0 e = 0) :
    evalRaw (p := p) (R := R) (S := S) hR hZ (n + 1) 0 (Vexpr p 0 e) = 0 := by
  simpa [Vexpr, he, mul_zero, truncVerschiebung_zero] using
    evalRaw_VexprAcc_degree_zero (hR := hR) (hZ := hZ) n
      (1 : TruncatedWittVector p n S) e


/-- Degree-0 Verschiebung seeds (raw previous evaluation) form the zero submodule. -/
theorem verschiebungSeeds_degree_zero_eq_bot (n : ℕ) :
    verschiebungSeeds (p := p) (R := R) (S := S) hR hZ n 0 = ⊥ := by
  rw [verschiebungSeeds, Submodule.span_eq_bot]
  intro x hx
  obtain ⟨⟨e, he⟩, rfl⟩ := hx
  exact evalRaw_Vexpr_degree_zero_of_eval_zero (hR := hR) (hZ := hZ) n e he

/-- Degree-0 Verschiebung seeds are zero as elements. -/
theorem verschiebungSeeds_degree_zero_eq_zero (n : ℕ)
    (x : (rawPDLevel p hR hZ (n + 1)).P 0)
    (hx : x ∈ verschiebungSeeds (p := p) (R := R) (S := S) hR hZ n 0) :
    x = 0 :=
  (Submodule.mem_bot _).1
    (verschiebungSeeds_degree_zero_eq_bot (hR := hR) (hZ := hZ) n ▸ hx)

/-- The first LZ ideal is trivial in degree 0. -/
theorem verschiebungIdealLZ_carrier_zero (n : ℕ) :
    (verschiebungIdealLZ (p := p) (R := R) (S := S) hR hZ n).carrier 0 = ⊥ :=
  LevelDGA.HomogeneousDGAIdeal.carrier_zero_eq_bot_of_seeds
    (verschiebungSeeds (p := p) (R := R) (S := S) hR hZ n)
    (verschiebungSeeds_degree_zero_eq_zero (hR := hR) (hZ := hZ) n)



/-- Stage Verschiebung seeds vanish in degree 0 once the previous-level factor
is injective in degree 0. -/
theorem stageVerschiebungSeeds_degree_zero_eq_bot
    (n : ℕ) (D : PreviousLevelFactorData p hR hZ n)
    (hinj : Function.Injective (D.factor.toFun 0)) :
    stageVerschiebungSeeds p hR hZ n D.toPreviousLevelData 0 = ⊥ := by
  rw [stageVerschiebungSeeds, Submodule.span_eq_bot]
  intro x hx
  obtain ⟨⟨e, he⟩, rfl⟩ := hx
  have heRaw : evalRaw (p := p) (R := R) (S := S) hR hZ n 0 e = 0 := by
    have h : D.factor.toFun 0
        (evalRawLevel (p := p) (R := R) (S := S) hR hZ n 0 e) = 0 := by
      rw [← PreviousLevelFactorData.eval_eq]
      exact he
    have heq :
        evalRawLevel (p := p) (R := R) (S := S) hR hZ n 0 e =
          evalRaw (p := p) (R := R) (S := S) hR hZ n 0 e := by
      simp only [evalRawLevel]; rfl
    have h' : D.factor.toFun 0
        (evalRaw (p := p) (R := R) (S := S) hR hZ n 0 e) = 0 := by
      rwa [← heq]
    have h0 : D.factor.toFun 0 (0 : (rawPDLevel p hR hZ n).P 0) = 0 :=
      LevelDGA.Hom.map_zero D.factor
    exact hinj (h'.trans h0.symm)
  exact evalRaw_Vexpr_degree_zero_of_eval_zero (hR := hR) (hZ := hZ) n e heRaw

/-- Under degree-0 injectivity of the previous factor, the stage ideal `I` is
trivial in degree 0. -/
theorem stageVerschiebungIdeal_carrier_zero
    (n : ℕ) (D : PreviousLevelFactorData p hR hZ n)
    (hinj : Function.Injective (D.factor.toFun 0)) :
    (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData).carrier 0 = ⊥ :=
  LevelDGA.HomogeneousDGAIdeal.carrier_zero_eq_bot_of_seeds _
    (fun _ hx =>
      (Submodule.mem_bot _).1
        (stageVerschiebungSeeds_degree_zero_eq_bot (hR := hR) (hZ := hZ) n D hinj ▸
          hx))


/-! ### R5.2 continued: J vanishes in degree 0, scalar bijectivity, R6 packaging -/

/-- `Quotient.mk` is injective when the submodule is trivial. -/
theorem quotient_mk_injective_of_bot
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : N = ⊥) :
    Function.Injective (Submodule.Quotient.mk (p := N)) := by
  intro x y hxy
  have : x - y ∈ N := (Submodule.Quotient.eq N).mp hxy
  rw [hN, Submodule.mem_bot] at this
  exact sub_eq_zero.mp this

/-- The ideal quotient map is injective in degree `i` once the carrier is `⊥`. -/
theorem LevelDGA.HomogeneousDGAIdeal.quotientHom_injective_of_carrier_bot
    {n : ℕ} {C : LevelDGA p S n}
    (I : LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n) C)
    (i : ℕ) (h : I.carrier i = ⊥) :
    Function.Injective (I.quotientHom.toFun i) :=
  quotient_mk_injective_of_bot (I.carrier i) h

/-- On degree 0 the factor equals the level scalar (raw scalar is the identity). -/
theorem PreviousLevelFactorData.factor_degree_zero_eq_scalar
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (x : TruncatedWittVector p n S) :
    D.factor.toFun 0 x = D.level.scalar x := by
  have h := D.factor.map_scalar x
  -- map_scalar : factor (raw.scalar x) = level.scalar x
  rw [rawPDLevel_scalar_eq (hR := hR) (hZ := hZ) n x] at h
  exact h

/-- Injectivity of the degree-0 factor follows from injectivity of the scalar. -/
theorem PreviousLevelFactorData.factor_degree_zero_injective_of_scalar
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (hinj : Function.Injective D.level.scalar) :
    Function.Injective (D.factor.toFun 0) := by
  intro x y hxy
  apply hinj
  have hx :=
    PreviousLevelFactorData.factor_degree_zero_eq_scalar (hR := hR) (hZ := hZ) D x
  have hy :=
    PreviousLevelFactorData.factor_degree_zero_eq_scalar (hR := hR) (hZ := hZ) D y
  rwa [← hx, ← hy]

/-- Quotient scalar is `Quotient.mk` of the source scalar. -/
theorem LevelDGA.HomogeneousDGAIdeal.qScalar_eq
    {n : ℕ} {C : LevelDGA p S n}
    (I : LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n) C)
    (a : TruncatedWittVector p n S) :
    (I.quotientLevel).scalar a =
      Submodule.Quotient.mk (p := I.carrier 0) (C.scalar a) :=
  rfl

/-- Raw degree-0 scalar is the identity, hence bijective. -/
theorem rawPDLevel_scalar_bijective (n : ℕ) :
    Function.Bijective (rawPDLevel p hR hZ n).scalar := by
  change Function.Bijective (fun x : TruncatedWittVector p n S => x)
  exact Function.bijective_id

/-- If the degree-0 carrier vanishes and the source scalar is bijective, so is the
quotient scalar. -/
theorem LevelDGA.HomogeneousDGAIdeal.quotient_scalar_bijective_of_carrier_bot
    {n : ℕ} {C : LevelDGA p S n}
    (I : LevelDGA.HomogeneousDGAIdeal p (S := S) (n := n) C)
    (hbot : I.carrier 0 = ⊥)
    (hC : Function.Bijective C.scalar) :
    Function.Bijective I.quotientLevel.scalar := by
  have hmk :
      Function.Bijective (Submodule.Quotient.mk (p := I.carrier 0)) :=
    ⟨quotient_mk_injective_of_bot _ hbot, Quotient.mk_surjective⟩
  change Function.Bijective
    (fun a => Submodule.Quotient.mk (p := I.carrier 0) (C.scalar a))
  exact hmk.comp hC

/-- Stage Verschiebung on scalars is truncated Verschiebung of the coefficient. -/
theorem stageVerschiebungMap_scalar
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (x : TruncatedWittVector p n S) :
    stageVerschiebungMap p hR hZ n D.toPreviousLevelData 0 (D.level.scalar x) =
      (stageOverlineLevel p hR hZ n D.toPreviousLevelData).scalar
        (TruncatedWittVector.truncVerschiebung n x) := by
  have hx : D.toPreviousLevelData.eval 0 (.coeff x) = D.level.scalar x := by
    change D.factor.toFun 0 ((rawPDLevel p hR hZ n).scalar x) = D.level.scalar x
    rw [D.factor.map_scalar]
  rw [stageVerschiebungMap_eq p hR hZ n 0 D.toPreviousLevelData (.coeff x)
    (D.level.scalar x) hx]
  unfold stageVgenClass
  have heval :
      evalRaw p hR hZ (n + 1) 0 (Vexpr p 0 (.coeff x)) =
        (rawPDLevel p hR hZ (n + 1)).scalar
          (TruncatedWittVector.truncVerschiebung n x) := by
    simp [Vexpr, VexprAcc, evalRaw, evalRawLevel, rawPDLevel]
  rw [heval]
  exact (stageOverlineQuotHom p hR hZ n D.toPreviousLevelData).map_scalar _

/-- Overline scalar is bijective once `I` vanishes in degree 0. -/
theorem stageOverlineLevel_scalar_bijective
    {n : ℕ} (prev : PreviousLevelData p hR hZ n)
    (hI : (stageVerschiebungIdeal p hR hZ n prev).carrier 0 = ⊥) :
    Function.Bijective (stageOverlineLevel p hR hZ n prev).scalar :=
  LevelDGA.HomogeneousDGAIdeal.quotient_scalar_bijective_of_carrier_bot
    (stageVerschiebungIdeal p hR hZ n prev) hI
    (rawPDLevel_scalar_bijective (hR := hR) (hZ := hZ) (n + 1))

/-- Projection-formula seeds vanish in degree 0 under `I = ⊥` and surjectivity of
the previous scalar. -/
theorem projRelSeeds_degree_zero_eq_bot
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData).carrier 0 = ⊥)
    (hprev : Function.Surjective D.level.scalar) :
    let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
    let overline := stageOverlineLevel p hR hZ n data.stage.prev
    let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I
    projRelSeeds p overline data.stage.prev.level
      (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun 0 = ⊥ := by
  dsimp only
  let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
  let overline := stageOverlineLevel p hR hZ n data.stage.prev
  let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
    data.stage.Fraw data.stage.Fraw_kills_I
  have hprev_eq : data.stage.prev = D.toPreviousLevelData := data.stage_prev_eq
  have hover_scalar_surj : Function.Surjective overline.scalar := by
    have : (stageVerschiebungIdeal p hR hZ n data.stage.prev).carrier 0 = ⊥ := by
      rw [hprev_eq]; exact hI
    exact (stageOverlineLevel_scalar_bijective (hR := hR) (hZ := hZ)
      data.stage.prev this).surjective
  rw [projRelSeeds, Submodule.span_eq_bot]
  intro x hx
  obtain ⟨j, hj, ω, η, rfl⟩ := hx
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
  subst hj0
  change
      cast (congrArg overline.P (by omega : 0 + 0 = 0))
          (stageVerschiebungMap p hR hZ n data.stage.prev (0 + 0)
            (data.stage.prev.level.mul ω (Fbar.toFun 0 η))) -
        cast (congrArg overline.P (by omega : 0 + 0 = 0))
          (overline.mul
            (stageVerschiebungMap p hR hZ n data.stage.prev 0 ω) η) = 0
  simp only [cast_eq]
  obtain ⟨a, ha⟩ :=
    (show Function.Surjective data.stage.prev.level.scalar by
      rw [hprev_eq]; exact hprev) ω
  obtain ⟨b, hb⟩ := hover_scalar_surj η
  subst ha
  rw [← hb]
  have hF :
      Fbar.toFun 0 (overline.scalar b) =
        data.stage.prev.level.scalar
          (TruncatedWittVector.truncFrobenius n b) :=
    Fbar.map_scalar b
  rw [hF, data.stage.prev.level.scalar_mul]
  have hV (c : TruncatedWittVector p n S) :
      stageVerschiebungMap p hR hZ n data.stage.prev 0
          (data.stage.prev.level.scalar c) =
        overline.scalar (TruncatedWittVector.truncVerschiebung n c) := by
    have h :
        stageVerschiebungMap p hR hZ n D.toPreviousLevelData 0
            (D.toPreviousLevelData.level.scalar c) =
          (stageOverlineLevel p hR hZ n D.toPreviousLevelData).scalar
            (TruncatedWittVector.truncVerschiebung n c) := by
      -- `toPreviousLevelData.level` is definitionally `D.level`.
      change stageVerschiebungMap p hR hZ n D.toPreviousLevelData 0
          (D.level.scalar c) = _
      exact stageVerschiebungMap_scalar (hR := hR) (hZ := hZ) D c
    have h' :=
      Eq.rec
        (motive := fun (prev : PreviousLevelData p hR hZ n) _ =>
          stageVerschiebungMap p hR hZ n prev 0 (prev.level.scalar c) =
            (stageOverlineLevel p hR hZ n prev).scalar
              (TruncatedWittVector.truncVerschiebung n c))
        h hprev_eq.symm
    simpa [overline] using h'
  rw [hV (a * TruncatedWittVector.truncFrobenius n b), hV a, overline.scalar_mul]
  have hWitt :
      TruncatedWittVector.truncVerschiebung n
          (a * TruncatedWittVector.truncFrobenius n b) =
        TruncatedWittVector.truncVerschiebung n a * b := by
    change DRWWittVector.truncVerschiebung n
        (a * DRWWittVector.truncFrobenius n b) =
      DRWWittVector.truncVerschiebung n a * b
    exact DRWWittVector.truncVerschiebung_mul_truncFrobenius
      (p := p) (R := S) n a b
  rw [hWitt, sub_self]

/-- The projection-formula ideal `J` is trivial in degree 0 under the same
hypotheses. -/
theorem projectionFormulaIdeal_carrier_zero
    {n : ℕ} (D : PreviousLevelFactorData p hR hZ n)
    (φ : FrobeniusDegreeOneData p hR hZ n)
    (hI : (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData).carrier 0 = ⊥)
    (hprev : Function.Surjective D.level.scalar) :
    let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
    let overline := stageOverlineLevel p hR hZ n data.stage.prev
    let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
      data.stage.Fraw data.stage.Fraw_kills_I
    (projectionFormulaIdeal p overline data.stage.prev.level
      (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun).carrier 0 = ⊥ := by
  dsimp only
  refine LevelDGA.HomogeneousDGAIdeal.carrier_zero_eq_bot_of_seeds _ ?_
  intro x hx
  have hbot :=
    projRelSeeds_degree_zero_eq_bot (hR := hR) (hZ := hZ) D φ hI hprev
  exact (Submodule.mem_bot _).1 (hbot ▸ hx)

/-- Degree-0 scalar of every assembled recursive level is bijective. -/
theorem relativeDRWLevel_scalar_bijective (n : ℕ) :
    Function.Bijective (relativeDRWLevel hR hZ n).scalar := by
  induction n with
  | zero =>
      change Function.Bijective (rawPDLevel p hR hZ 0).scalar
      exact rawPDLevel_scalar_bijective (hR := hR) (hZ := hZ) 0
  | succ n ih =>
      let D := recursivePreviousLevelFactorData hR hZ n
      let φ := frobeniusDegreeOneData' hR hZ n
      let data := DegreeOneSuccessorData.mkAuto hR hZ D φ
      have hDlevel : D.level = relativeDRWLevel hR hZ n := by
        change D.level = recursivePreviousLevel hR hZ n
        have h1 := recursiveData_prev_factorData hR hZ n
        have h2 := recursiveData_prev_level hR hZ n
        calc
          D.level
              = (recursiveDegreeOneSuccessorData hR hZ n).prev.level := by
                rw [h1]
          _ = recursivePreviousLevel hR hZ n := h2
      have hinj : Function.Injective (D.factor.toFun 0) :=
        PreviousLevelFactorData.factor_degree_zero_injective_of_scalar
          (hR := hR) (hZ := hZ) D (by rw [hDlevel]; exact ih.injective)
      have hI :
          (stageVerschiebungIdeal p hR hZ n D.toPreviousLevelData).carrier 0 = ⊥ :=
        stageVerschiebungIdeal_carrier_zero (hR := hR) (hZ := hZ) n D hinj
      have hprev : Function.Surjective D.level.scalar := by
        rw [hDlevel]; exact ih.surjective
      have hJ :=
        projectionFormulaIdeal_carrier_zero (hR := hR) (hZ := hZ) D φ hI hprev
      change Function.Bijective
        (algebraFinalLevelAt hR hZ n
          (recursiveDegreeOneSuccessorData hR hZ n).stage).scalar
      have hstage :
          (recursiveDegreeOneSuccessorData hR hZ n).stage = data.stage := by
        simp only [data, D, φ, recursiveDegreeOneSuccessorData,
          DegreeOneSuccessorData.mkAuto, recursivePreviousLevelFactorData]
        cases n <;> rfl
      let overline := stageOverlineLevel p hR hZ n data.stage.prev
      let Fbar := stageFrobeniusAlgebraOverline p hR hZ data.stage.prev
        data.stage.Fraw data.stage.Fraw_kills_I
      have hI' :
          (stageVerschiebungIdeal p hR hZ n data.stage.prev).carrier 0 = ⊥ := by
        rw [data.stage_prev_eq]; exact hI
      have hoverline_bijective : Function.Bijective overline.scalar :=
        stageOverlineLevel_scalar_bijective (hR := hR) (hZ := hZ)
          data.stage.prev hI'
      have hJ' :
          (projectionFormulaIdeal p overline data.stage.prev.level
            (stageVerschiebungMap p hR hZ n data.stage.prev)
            Fbar.toFun).carrier 0 = ⊥ := hJ
      have hfinal :
          Function.Bijective
            (finalLevel p overline data.stage.prev.level
              (stageVerschiebungMap p hR hZ n data.stage.prev)
              Fbar.toFun).scalar :=
        LevelDGA.HomogeneousDGAIdeal.quotient_scalar_bijective_of_carrier_bot
          (projectionFormulaIdeal p overline data.stage.prev.level
            (stageVerschiebungMap p hR hZ n data.stage.prev) Fbar.toFun)
          hJ' hoverline_bijective
      have hdef :
          algebraFinalLevelAt hR hZ n
              (recursiveDegreeOneSuccessorData hR hZ n).stage =
            finalLevel p overline data.stage.prev.level
              (stageVerschiebungMap p hR hZ n data.stage.prev)
              Fbar.toFun := by
        rw [hstage]
        rfl
      rw [hdef]
      exact hfinal

/-- R5.2: degree 0 of the assembled complex is truncated Witt vectors. -/
noncomputable def relativeDRWComplex_degree_zero (n : ℕ) :
    (relativeDRWComplex (p := p) (R := R) (S := S) hR hZ).P n 0 ≃
      TruncatedWittVector p n S :=
  (Equiv.ofBijective (relativeDRWLevel hR hZ n).scalar
    (relativeDRWLevel_scalar_bijective (hR := hR) (hZ := hZ) n)).symm

/-! ### R6 packaging: the recursive I/J step is the level witness -/

/-- R6: alias packaging the genuine I/J quotient step already constructed as
`recursiveLevelStandardStep`. -/
noncomputable abbrev relativeDRWStep (n : ℕ) :
    LevelStandardConstructionStep (p := p) (R := R) (S := S) n :=
  recursiveLevelStandardStep hR hZ n

theorem relativeDRWStep_previous (n : ℕ) :
    (relativeDRWStep hR hZ n).previous = relativeDRWLevel hR hZ n :=
  recursiveLevelStandardStep_previous hR hZ n

theorem relativeDRWStep_final (n : ℕ) :
    (relativeDRWStep hR hZ n).final = relativeDRWLevel hR hZ (n + 1) :=
  recursiveLevelStandardStep_final hR hZ n

end

end DRW
