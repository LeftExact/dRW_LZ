import MyProject.dRW_LZ.PDDeRham
import MyProject.dRW_LZ.ExteriorPowerFun
import MyProject.dRW_LZ.PDOmegaGradedAlgebra

/-!
# PD-compatible morphisms and induced maps

This file formalises PD-compatible morphisms between `PDStructure`s and the
induced map on the PD de Rham complex, following [LZ, §1].
-/

open scoped TensorProduct
open exteriorPower

set_option maxHeartbeats 800000

noncomputable section

namespace DRW

universe u v w

/-- A PD-compatible morphism from `(B, γ)` to `(B', γ')`. -/
structure PDMap (A B B' : Type*) [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] {I : Ideal B} (γ : PDStructure I)
    {J : Ideal B'} (γ' : PDStructure J) where
  toAlgHom : B →ₐ[A] B'
  map_ideal : ∀ b ∈ I, toAlgHom b ∈ J
  map_gamma : ∀ (n : ℕ) (b : I),
      toAlgHom (γ.gamma (n + 1) b) =
        γ'.gamma (n + 1) ⟨toAlgHom b, map_ideal b b.property⟩

namespace PDMap

variable {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A B']
  {I : Ideal B} {γ : PDStructure I}
  {J : Ideal B'} {γ' : PDStructure J}

/-- The `B`-algebra structure on `B'` given by `f`. -/
@[reducible] def algInst (f : PDMap A B B' γ γ') : Algebra B B' := f.toAlgHom.toRingHom.toAlgebra

/-- `B'` is a tower over `B` over `A`. -/
@[reducible] def towerInst (f : PDMap A B B' γ γ') : by
    letI := algInst f
    exact IsScalarTower A B B' := by
  letI := algInst f
  exact IsScalarTower.of_algebraMap_eq (by
    intro a; change algebraMap A B' a = f.toAlgHom (algebraMap A B a)
    exact (AlgHom.map_algebraMap f.toAlgHom a).symm)

/-- `A` and `B` actions on `B'` commute. -/
@[reducible] def smulCommInst (f : PDMap A B B' γ γ') : by
    letI := algInst f
    exact SMulCommClass A B B' := by
  letI := algInst f
  letI := towerInst f
  classical
  exact ⟨by intro a b x; change a • (b • x) = b • (a • x); simp only [Algebra.smul_def]; ring⟩

/-- The `B`-module structure on `Ω[B'⁄A]` (restriction of scalars). -/
@[reducible] def kaehlerModuleInst (f : PDMap A B B' γ γ') : by
    letI := algInst f
    letI := towerInst f
    letI := smulCommInst f
    exact Module B (Ω[B'⁄A]) := by
  letI := algInst f
  letI := towerInst f
  letI := smulCommInst f
  exact Module.compHom (Ω[B'⁄A]) (algebraMap B B')

/-- `IsScalarTower B B' (Ω[B'⁄A])`. -/
@[reducible] def kaehlerTowerInst (f : PDMap A B B' γ γ') : by
    letI := algInst f
    letI := towerInst f
    letI := smulCommInst f
    exact IsScalarTower B B' (Ω[B'⁄A]) := by
  letI := algInst f
  letI := towerInst f
  letI := smulCommInst f
  exact KaehlerDifferential.isScalarTower_of_tower (R := A) (S := B') (R₁ := B) (R₂ := B')

/-- `B`-module structure on `PDDifferential A γ'` via restriction of scalars. -/
@[instance_reducible] noncomputable def pdDiffModuleInst
    (f : PDMap A B B' γ γ') : Module B (PDDifferential A γ') := by
  letI := algInst f
  exact Module.compHom (PDDifferential A γ') (algebraMap B B')

/-- `IsScalarTower B B' (PDDifferential A γ')`. -/
@[instance_reducible] noncomputable def pdDiffTowerInst
    (f : PDMap A B B' γ γ') : by
    letI := algInst f
    exact IsScalarTower B B' (PDDifferential A γ') := by
  letI := algInst f
  letI : Module B (PDDifferential A γ') := pdDiffModuleInst f
  show IsScalarTower B B' (PDDifferential A γ')
  exact IsScalarTower.of_compHom B B' (PDDifferential A γ')

/-- `Ω[B⁄A] →ₗ[B] Ω[B'⁄A]`, sending `db ↦ d(f b)`. -/
def kaehlerMap (f : PDMap A B B' γ γ') : by
    letI := algInst f
    letI := towerInst f
    letI := smulCommInst f
    exact Ω[B⁄A] →ₗ[B] Ω[B'⁄A] := by
  letI := algInst f
  letI := towerInst f
  letI := smulCommInst f
  exact KaehlerDifferential.map A A B B'

/-- `kaehlerMap` sends `db` to `d(f b)`. -/
theorem kaehlerMap_D (f : PDMap A B B' γ γ') (x : B) :
    kaehlerMap f (KaehlerDifferential.D A B x) =
      KaehlerDifferential.D A B' (f.toAlgHom x) := by
  letI := algInst f
  letI := towerInst f
  letI := smulCommInst f
  exact KaehlerDifferential.map_D A A B B' x

/-- The PD-relations are transported: `kaehlerMap` sends `pdRelation A γ`
into `pdRelation A γ'`. -/
theorem pdRelation_map (f : PDMap A B B' γ γ') :
    ∀ x ∈ pdRelation A γ, kaehlerMap f x ∈ pdRelation A γ' := by
  letI := algInst f
  letI := towerInst f
  letI := smulCommInst f
  intro x hx
  refine Submodule.span_induction (p := fun z _ => kaehlerMap f z ∈ pdRelation A γ')
    ?mem ?zero ?add ?smul hx
  · rintro ω ⟨b, n, rfl⟩
    -- The image of an A-generator of `pdRelation A γ` must land in `pdRelation A γ'`.
    -- `kaehlerMap f` sends `D b ↦ D (algebraMap B B' b)`, and `map_gamma` witnesses
    -- `f (D γ_{n+1}(b)) = D γ'_{n+1}(f b)`.  Matching the resulting difference with
    -- the corresponding generator of `pdRelation A γ'` requires the PD-structure
    -- compatibility of the scalar step (below: `gamma_zero` for `n = 0`,
    -- `map_gamma` for `n = m + 1`).
    have hbJ : f.toAlgHom ↑b ∈ J := f.map_ideal b b.2
    refine Submodule.subset_span ⟨⟨f.toAlgHom b, hbJ⟩, n, ?_⟩
    simp only [map_sub, map_smul, PDMap.kaehlerMap_D, f.map_gamma n b]
    congr 1
    show (γ.gamma n b : B) • (KaehlerDifferential.D A B') (f.toAlgHom ↑b) =
      γ'.gamma n ⟨f.toAlgHom b, hbJ⟩ • (KaehlerDifferential.D A B') (f.toAlgHom ↑b)
    cases n with
    | zero => simp [PDStructure.gamma_zero]
    | succ m =>
      change (algebraMap B B' (γ.gamma (m + 1) b)) •
        (KaehlerDifferential.D A B') (f.toAlgHom ↑b) =
        γ'.gamma (m + 1) ⟨f.toAlgHom ↑b, hbJ⟩ •
        (KaehlerDifferential.D A B') (f.toAlgHom ↑b)
      rw [show algebraMap B B' (γ.gamma (m + 1) b) = f.toAlgHom (γ.gamma (m + 1) b) from rfl]
      rw [f.map_gamma m b]
  · simp
  · intro x hx y hy hx' hy'
    simp only [map_add]
    exact Submodule.add_mem _ hx' hy'
  · intro a x hx hx'
    -- kaehlerMap is B-linear; the target γ' is a B'-submodule, so the
    -- scalar must be transported along `algebraMap B B'`.
    rw [map_smul]
    exact Submodule.smul_mem (pdRelation A γ') (algebraMap B B' a) (by simpa using hx')

end PDMap
end DRW

/-! ## Induced map on PD-differentials -/

namespace DRW

universe u v w

variable {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A B']
  {I : Ideal B} {γ : PDStructure I}
  {J : Ideal B'} {γ' : PDStructure J}
  (f : PDMap A B B' γ γ')

/-- The induced map on PD-differentials: `PDDifferential A γ →ₗ[B] PDDifferential A γ'`.
It is obtained by descending `kaehlerMap f` (the A-Kaehler map on differentials) to
quotients by the corresponding PD-relations.  The target is viewed as a `B`-module
via restriction of scalars along `algebraMap B B'`. -/
noncomputable def pdDifferentialMap : by
    letI := PDMap.algInst f
    letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
    exact PDDifferential A γ →ₗ[B] PDDifferential A γ' := by
  letI := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  -- Lift: compose kaehlerMap f with target quotient, then descend through source
  let phi : Ω[B⁄A] →ₗ[B] PDDifferential A γ' :=
    { toFun := fun x => (pdRelation A γ').mkQ (PDMap.kaehlerMap f x)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by
        simp only [PDMap.kaehlerMap, map_smul]
        exact (pdRelation A γ').mkQ.map_smul (algebraMap B B' c) _ }
  exact (pdRelation A γ).liftQ phi
    (fun x hx => by
      show (pdRelation A γ').mkQ (PDMap.kaehlerMap f x) = 0
      exact (Submodule.Quotient.mk_eq_zero (pdRelation A γ')).mpr (PDMap.pdRelation_map f x hx))

/-- `pdDifferentialMap` sends `db` to `d(f b)` on the quotient. -/
theorem pdDifferentialMap_D (b : B) :
    pdDifferentialMap f (Submodule.Quotient.mk (KaehlerDifferential.D A B b)) =
      Submodule.Quotient.mk (KaehlerDifferential.D A B' (f.toAlgHom b)) := by
  letI := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  show (pdRelation A γ).liftQ _ _ (Submodule.Quotient.mk (KaehlerDifferential.D A B b)) =
    Submodule.Quotient.mk (KaehlerDifferential.D A B' (f.toAlgHom b))
  rw [Submodule.liftQ_apply]
  show (pdRelation A γ').mkQ (PDMap.kaehlerMap f (KaehlerDifferential.D A B b)) =
    Submodule.Quotient.mk (KaehlerDifferential.D A B' (f.toAlgHom b))
  rw [PDMap.kaehlerMap_D f b]
  exact (Submodule.mkQ_apply ..).symm

/-- The induced map commutes with the universal PD-derivation. -/
theorem pdDifferentialMap_universalPDDerivation (b : B) :
    pdDifferentialMap f (universalPDDerivation A γ b) =
      universalPDDerivation A γ' (f.toAlgHom b) := by
  show pdDifferentialMap f (Submodule.Quotient.mk (KaehlerDifferential.D A B b)) =
    Submodule.Quotient.mk (KaehlerDifferential.D A B' (f.toAlgHom b))
  exact pdDifferentialMap_D f b

/-- The positive-degree part of `pdOmegaMap` (LZ Prop 1.3): the cross-ring
exterior-power map induced by `pdDifferentialMap f` at degree `q + 1`.

The `B`-module and scalar-tower structures on the target PD-differentials
are passed *explicitly*: typeclass synthesis cannot use a locally introduced
`Algebra B B'` for the class arguments of `IsScalarTower B B' M` (in
particular `SMul B B'` is a class parameter of `IsScalarTower`), so relying
on instance search at the call site fails.  Passing the instances by hand is
robust. -/
noncomputable def pdOmegaMapSucc (f : PDMap A B B' γ γ') (q : ℕ) :
    PDOmega A B γ (q + 1) → PDOmega A B' γ' (q + 1) := by
  letI := PDMap.algInst f
  let tower : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  exact fun x : PDOmega A B γ (q + 1) =>
    (@exteriorPowerCrossMap B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
      (q + 1) (PDMap.pdDiffModuleInst f) tower (pdDifferentialMap f)) x

/-- The induced map on the PD de Rham complex (LZ Prop 1.3): a
PD-compatible algebra map `f : B →ₐ[A] B'` induces a graded algebra map
`Ω^•_{B/A,γ} → Ω^•_{B'/A,γ'}`.

At degree `0` this is the underlying algebra map `f`; at degree `q + 1`
it is the cross-ring exterior-power map `exteriorPowerCrossMap (q + 1)`
applied to the induced map on PD-differentials (`pdDifferentialMap f`),
whose defining property on exact 1-forms is
`pdDifferentialMap_universalPDDerivation`.

The target PD-differentials are viewed as a `B`-module by restriction of
scalars along `algebraMap B B'` (the instances are built locally, so no
ambient `Algebra B B'` is needed).
-/
noncomputable def pdOmegaMap (f : PDMap A B B' γ γ') :
    ∀ q : ℕ, PDOmega A B γ q → PDOmega A B' γ' q
  | 0 => f.toAlgHom
  | q + 1 => pdOmegaMapSucc f q

/-- The induced map on the PD de Rham complex is additive in every degree. -/
theorem pdOmegaMap_add (f : PDMap A B B' γ γ') (q : ℕ) (x y : PDOmega A B γ q) :
    pdOmegaMap f q (x + y) = pdOmegaMap f q x + pdOmegaMap f q y := by
  cases q with
  | zero => exact map_add f.toAlgHom x y
  | succ q =>
    change pdOmegaMapSucc f q (x + y) = pdOmegaMapSucc f q x + pdOmegaMapSucc f q y
    unfold pdOmegaMapSucc
    simp

/-- The induced map on the PD de Rham complex preserves zero. -/
theorem pdOmegaMap_zero (f : PDMap A B B' γ γ') (q : ℕ) :
    pdOmegaMap f q (0 : PDOmega A B γ q) = (0 : PDOmega A B' γ' q) := by
  cases q with
  | zero => exact map_zero f.toAlgHom
  | succ q =>
    change pdOmegaMapSucc f q (0 : PDOmega A B γ (q + 1)) =
      (0 : PDOmega A B' γ' (q + 1))
    unfold pdOmegaMapSucc
    simp

/-- The induced map on the PD de Rham complex preserves negation. -/
theorem pdOmegaMap_neg (f : PDMap A B B' γ γ') (q : ℕ) (x : PDOmega A B γ q) :
    pdOmegaMap f q (-x) = -pdOmegaMap f q x := by
  cases q with
  | zero => exact map_neg f.toAlgHom x
  | succ q =>
    change pdOmegaMapSucc f q (-x) = -pdOmegaMapSucc f q x
    unfold pdOmegaMapSucc
    simp

/-- The induced map preserves the unit in degree `0`. -/
theorem pdOmegaMap_one (f : PDMap A B B' γ γ') :
    pdOmegaMap f 0 (1 : PDOmega A B γ 0) = (1 : PDOmega A B' γ' 0) := by
  exact map_one f.toAlgHom

/-- The defining property of `pdOmegaMap` on exterior-power monomials:
`pdOmegaMap f (q+1) (ιMulti B (q+1) v) = ιMulti B' (q+1) (pdDifferentialMap f ∘ v)`. -/
theorem pdOmegaMap_ιMulti (f : PDMap A B B' γ γ') (q : ℕ)
    (v : Fin (q + 1) → PDDifferential A γ) :
    pdOmegaMap f (q + 1) (ιMulti B (q + 1) v) =
      ιMulti B' (q + 1) (fun i => pdDifferentialMap f (v i)) := by
  change pdOmegaMapSucc f q (ιMulti B (q + 1) v) =
      ιMulti B' (q + 1) (fun i => pdDifferentialMap f (v i))
  unfold pdOmegaMapSucc
  letI := PDMap.algInst f
  rw [@exteriorPowerCrossMap_ιMulti B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
    (q + 1) (PDMap.pdDiffModuleInst f) (PDMap.pdDiffTowerInst f) (pdDifferentialMap f) v]

/-- `pdOmegaMap` commutes with the exterior derivative in degree `0 → 1`:
`d'(f(b)) = pdOmegaMap f 1 (d b)` (i.e. `pdDifferentialMap_universalPDDerivation`
read inside `ιMulti 1`). -/
theorem pdOmegaMap_d_zero (f : PDMap A B B' γ γ') (b : B) :
    pdOmegaMap f 1 (pdDeRhamDifferential A B γ 0 b) =
      pdDeRhamDifferential A B' γ' 0 (f.toAlgHom b) := by
  rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero]
  change pdOmegaMapSucc f 0 (ιMulti B 1 (fun _ => universalPDDerivation A γ b)) =
    ιMulti B' 1 (fun _ => universalPDDerivation A γ' (f.toAlgHom b))
  unfold pdOmegaMapSucc
  letI := PDMap.algInst f
  rw [@exteriorPowerCrossMap_ιMulti B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
    1 (PDMap.pdDiffModuleInst f) (PDMap.pdDiffTowerInst f) (pdDifferentialMap f)
      (fun _ => universalPDDerivation A γ b)]
  congr 1
  funext i
  exact pdDifferentialMap_universalPDDerivation f b

/-- The induced map sends the PD-differential of a constant `a : A` to zero
in degree `1` (both the source and the target PD-derivations annihilate the
constants). -/
theorem pdOmegaMap_d_constant (f : PDMap A B B' γ γ') (a : A) :
    pdOmegaMap f 1 (pdDeRhamDifferential A B γ 0 (algebraMap A B a)) = 0 := by
  rw [pdOmegaMap_d_zero]
  rw [show f.toAlgHom (algebraMap A B a) = algebraMap A B' a from
    (AlgHom.map_algebraMap f.toAlgHom a)]
  rw [pdDeRhamDifferential_zero]
  rw [universalPDDerivation_algebraMap]
  exact ιMulti_one_zero A B' γ'

/-- `pdOmegaMap` is `B`-linear at positive degrees (the scalar `b : B` acts
on the target through `algebraMap B B' = f`).  This is the `(0, j+1)` case
of graded multiplicativity. -/
theorem pdOmegaMap_smul (f : PDMap A B B' γ γ') (q : ℕ) (b : B)
    (x : PDOmega A B γ (q + 1)) :
    pdOmegaMap f (q + 1) (b • x) =
      f.toAlgHom b • pdOmegaMap f (q + 1) x := by
  change pdOmegaMapSucc f q (b • x) = f.toAlgHom b • pdOmegaMapSucc f q x
  unfold pdOmegaMapSucc
  letI := PDMap.algInst f
  let L : PDOmega A B γ (q + 1) →ₗ[B] PDOmega A B' γ' (q + 1) :=
    @exteriorPowerCrossMap B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
      (q + 1) (PDMap.pdDiffModuleInst f) (PDMap.pdDiffTowerInst f) (pdDifferentialMap f)
  change L (b • x) = f.toAlgHom b • L x
  rw [map_smul]
  -- the B-action on the target exterior power is through algebraMap B B' = f:
  change (algebraMap B B' b) • L x = f.toAlgHom b • L x
  congr 1

/-- Restriction of scalars on exterior powers. -/
noncomputable def exteriorPower.restrictScalars
    {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    (M : Type*) [AddCommGroup M] [Module B' M]
    [Module B M] [IsScalarTower B B' M]
    (n : ℕ)
    : ⋀[B]^n M →ₗ[B] ⋀[B']^n M := by
  letI : Module B (⋀[B']^n M) := Module.compHom _ (algebraMap B B')
  letI : IsScalarTower B B' (⋀[B']^n M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact exteriorPower.alternatingMapLinearEquiv
    { toMultilinearMap :=
        (exteriorPower.ιMulti B' n).toMultilinearMap.restrictScalars B
      map_eq_zero_of_eq' := fun v i j hv hij =>
        (exteriorPower.ιMulti B' n).map_eq_zero_of_eq' v i j hv hij }

/-! ## Commutativity with the de Rham differential

This section proves that `pdOmegaMap f` is a map of complexes
(`pdOmegaMap_d`): `pdOmegaMap f (q + 1) (d ω) = d (pdOmegaMap f q ω)`.
The proof runs by induction over the span of exact wedges, using the
graded Leibniz rule for the differential (smul case).  The auxiliary
extra-algebra lift `pdOmegaMapExt` shows that the positive-degree maps
agree with an algebra homomorphism on coefficients, which gives the
graded multiplicativity `pdOmegaMap_mul_d1` used in the smul step.

These statements require `A`, `B` and `B'` to live in one universe,
since the wedge product `pdOmegaMul` (from `PDOmegaGradedAlgebra`) is
only available in that setting. -/

section pdOmegaDifferentialZero

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {I : Ideal B} {γ : PDStructure I}

/-- The differential kills zero at every degree. -/
theorem pdDeRhamDifferential_zero_of_zero {n : ℕ} :
    pdDeRhamDifferential A B γ n (0 : PDOmega A B γ n) = 0 := by
  cases n with
  | zero =>
      change pdDeRhamDifferential A B γ 0 (0 : B) = 0
      simp only [pdDeRhamDifferential]
      rw [show (fun _ : Fin 1 => universalPDDerivation A γ (0 : B)) =
          (0 : Fin 1 → PDDifferential A γ) from by
        funext i; exact map_zero (universalPDDerivation A γ)]
      exact ιMulti_one_zero A B γ
  | succ n => simp [pdDeRhamDifferential]

/-- The differential is additive at every degree. -/
theorem pdDeRhamDifferential_add (γ : PDStructure I) (n : ℕ) (u v : PDOmega A B γ n) :
    pdDeRhamDifferential A B γ n (u + v) =
      pdDeRhamDifferential A B γ n u + pdDeRhamDifferential A B γ n v := by
  cases n with
  | zero =>
      change pdDeRhamDifferential A B γ 0 (u + v) =
        pdDeRhamDifferential A B γ 0 u + pdDeRhamDifferential A B γ 0 v
      rw [pdDeRhamDifferential_zero, pdDeRhamDifferential_zero, pdDeRhamDifferential_zero,
        universalPDDerivation_add]
      exact ιMulti_one_add A B γ (fun _ => universalPDDerivation A γ u)
        (fun _ => universalPDDerivation A γ v)
  | succ n => simp [pdDeRhamDifferential]

end pdOmegaDifferentialZero

section pdOmegaMapD

variable {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
  [Algebra A B] [Algebra A B']
  {I : Ideal B} {γ : PDStructure I}
  {J : Ideal B'} {γ' : PDStructure J}

/-- The induced algebra map on exterior algebras, bundled as an `AlgHom`. -/
noncomputable def pdOmegaMapExtHom (f : PDMap A B B' γ γ') : by
    letI : Algebra B B' := PDMap.algInst f
    exact ExteriorAlgebra B (PDDifferential A γ) →ₐ[B] ExteriorAlgebra B' (PDDifferential A γ') := by
  letI : Algebra B B' := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  let ιB : PDDifferential A γ' →ₗ[B] ExteriorAlgebra B' (PDDifferential A γ') :=
    { toFun := fun y => ExteriorAlgebra.ι B' y
      map_add' := by intro y z; exact map_add (ExteriorAlgebra.ι B') y z
      map_smul' := by
        intro b y
        change ExteriorAlgebra.ι B' (b • y) = b • ExteriorAlgebra.ι B' y
        change ExteriorAlgebra.ι B' (algebraMap B B' b • y) =
          algebraMap B B' b • ExteriorAlgebra.ι B' y
        exact map_smul (ExteriorAlgebra.ι (R := B') (M := PDDifferential A γ'))
          (algebraMap B B' b) y }
  let φ : PDDifferential A γ →ₗ[B] ExteriorAlgebra B' (PDDifferential A γ') :=
    ιB.comp (pdDifferentialMap f)
  exact ExteriorAlgebra.lift B ⟨φ, by
    intro m
    show φ m * φ m = 0
    simp [φ]
    exact ExteriorAlgebra.ι_sq_zero (R := B') (M := PDDifferential A γ') _⟩

/-- The induced map on exterior algebras (unbundled). -/
noncomputable def pdOmegaMapExt (f : PDMap A B B' γ γ') :
    ExteriorAlgebra B (PDDifferential A γ) → ExteriorAlgebra B' (PDDifferential A γ') := by
  letI : Algebra B B' := PDMap.algInst f
  exact (pdOmegaMapExtHom f : ExteriorAlgebra B (PDDifferential A γ) →
    ExteriorAlgebra B' (PDDifferential A γ'))

theorem pdOmegaMapExt_map_mul (f : PDMap A B B' γ γ')
    (x y : ExteriorAlgebra B (PDDifferential A γ)) :
    pdOmegaMapExt f (x * y) = pdOmegaMapExt f x * pdOmegaMapExt f y := by
  letI : Algebra B B' := PDMap.algInst f
  exact map_mul (pdOmegaMapExtHom f) x y

theorem pdOmegaMapExt_map_one (f : PDMap A B B' γ γ') :
    pdOmegaMapExt f 1 = 1 := by
  letI : Algebra B B' := PDMap.algInst f
  exact map_one (pdOmegaMapExtHom f)

theorem pdOmegaMapExt_map_zero (f : PDMap A B B' γ γ') :
    pdOmegaMapExt f 0 = 0 := by
  letI : Algebra B B' := PDMap.algInst f
  exact map_zero (pdOmegaMapExtHom f)

theorem pdOmegaMapExt_map_add (f : PDMap A B B' γ γ')
    (x y : ExteriorAlgebra B (PDDifferential A γ)) :
    pdOmegaMapExt f (x + y) = pdOmegaMapExt f x + pdOmegaMapExt f y := by
  letI : Algebra B B' := PDMap.algInst f
  exact map_add (pdOmegaMapExtHom f) x y

theorem pdOmegaMapExt_map_smul (f : PDMap A B B' γ γ') (b : B)
    (x : ExteriorAlgebra B (PDDifferential A γ)) : by
    letI : Algebra B B' := PDMap.algInst f
    letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
    letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
    exact pdOmegaMapExt f (b • x) = b • pdOmegaMapExt f x := by
  letI : Algebra B B' := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  exact map_smul (pdOmegaMapExtHom f) b x

theorem pdOmegaMapExt_ι (f : PDMap A B B' γ γ') (x : PDDifferential A γ) :
    pdOmegaMapExt f (ExteriorAlgebra.ι B x) =
      ExteriorAlgebra.ι B' (pdDifferentialMap f x) := by
  letI : Algebra B B' := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  change ((pdOmegaMapExtHom f : ExteriorAlgebra B (PDDifferential A γ) →
      ExteriorAlgebra B' (PDDifferential A γ')) (ExteriorAlgebra.ι B x)) =
      ExteriorAlgebra.ι B' (pdDifferentialMap f x)
  rw [pdOmegaMapExtHom]
  erw [ExteriorAlgebra.lift_ι_apply]
  rfl

theorem pdOmegaMapExt_ιMulti (f : PDMap A B B' γ γ') : ∀ n : ℕ,
    ∀ v : Fin n → PDDifferential A γ,
    pdOmegaMapExt f (ExteriorAlgebra.ιMulti B n v) =
      ExteriorAlgebra.ιMulti B' n (fun i => pdDifferentialMap f (v i))
  | 0, v => by
      simp [ExteriorAlgebra.ιMulti_zero_apply, pdOmegaMapExt_map_one]
  | n + 1, v => by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rw [pdOmegaMapExt_map_mul]
      rw [pdOmegaMapExt_ι]
      rw [pdOmegaMapExt_ιMulti f n (Matrix.vecTail v)]
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rfl

theorem pdOmegaMapExt_mem_fixedDegree (f : PDMap A B B' γ γ') (n : ℕ)
    {x : ExteriorAlgebra B (PDDifferential A γ)}
    (hx : x ∈ ⋀[B]^n (PDDifferential A γ)) :
    pdOmegaMapExt f x ∈ ⋀[B']^n (PDDifferential A γ') := by
  letI : Algebra B B' := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  have hspan : Submodule.span B
      (Set.range (ExteriorAlgebra.ιMulti (R := B) (n := n) (M := PDDifferential A γ))) =
      ⋀[B]^n (PDDifferential A γ) :=
    ExteriorAlgebra.ιMulti_span_fixedDegree (R := B) (n := n) (M := PDDifferential A γ)
  have hx' : x ∈ Submodule.span B
      (Set.range (ExteriorAlgebra.ιMulti (R := B) (n := n) (M := PDDifferential A γ))) := by
    exact hspan ▸ hx
  refine Submodule.span_induction
    (p := fun y (_ : y ∈ _) => pdOmegaMapExt f y ∈ ⋀[B']^n (PDDifferential A γ')) ?_ ?_ ?_ ?_ hx'
  · rintro y ⟨v, rfl⟩
    rw [pdOmegaMapExt_ιMulti]
    exact (exteriorPower.ιMulti B' n (fun i => pdDifferentialMap f (v i)) :
      ⋀[B']^n (PDDifferential A γ')).property
  · rw [pdOmegaMapExt_map_zero]
    exact zero_mem _
  · intro u v _ _ hu hv
    rw [pdOmegaMapExt_map_add]
    exact add_mem hu hv
  · intro b y _ hy
    rw [pdOmegaMapExt_map_smul]
    exact (by simpa using
      (Submodule.smul_mem ((⋀[B']^n (PDDifferential A γ')).restrictScalars B) b
        (by simpa using hy) :
        b • pdOmegaMapExt f y ∈ (⋀[B']^n (PDDifferential A γ')).restrictScalars B))

/-- At positive degrees, `pdOmegaMap` agrees with `pdOmegaMapExt` on coefficients. -/
theorem pdOmegaMap_eq_pdOmegaMapExt_succ (f : PDMap A B B' γ γ') (q : ℕ)
    (x : PDOmega A B γ (q + 1)) :
    (pdOmegaMap f (q + 1) x : ExteriorAlgebra B' (PDDifferential A γ')) =
      pdOmegaMapExt f (x : ExteriorAlgebra B (PDDifferential A γ)) := by
  change (pdOmegaMapSucc f q x : ExteriorAlgebra B' (PDDifferential A γ')) = _
  unfold pdOmegaMapSucc
  letI : Algebra B B' := PDMap.algInst f
  letI : Module B (PDDifferential A γ') := PDMap.pdDiffModuleInst f
  letI : IsScalarTower B B' (PDDifferential A γ') := PDMap.pdDiffTowerInst f
  have hspan : Submodule.span B (Set.range (exteriorPower.ιMulti B (q + 1))) =
      (⊤ : Submodule B (PDOmega A B γ (q + 1))) :=
    exteriorPower.ιMulti_span (R := B) (n := q + 1) (M := PDDifferential A γ)
  have htop : (x : PDOmega A B γ (q + 1)) ∈ (⊤ : Submodule B (PDOmega A B γ (q + 1))) := trivial
  rw [← hspan] at htop
  let L : PDOmega A B γ (q + 1) →ₗ[B] PDOmega A B' γ' (q + 1) :=
    @exteriorPowerCrossMap B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
      (q + 1) (PDMap.pdDiffModuleInst f) (PDMap.pdDiffTowerInst f) (pdDifferentialMap f)
  refine Submodule.span_induction
    (p := fun y (_ : y ∈ _) =>
      (L y : ExteriorAlgebra B' (PDDifferential A γ')) =
        pdOmegaMapExt f (y : ExteriorAlgebra B (PDDifferential A γ)))
    ?_ ?_ ?_ ?_ htop
  · rintro y ⟨v, rfl⟩
    change (L (exteriorPower.ιMulti B (q + 1) v) : ExteriorAlgebra B' (PDDifferential A γ')) =
      pdOmegaMapExt f (ExteriorAlgebra.ιMulti B (q + 1) v)
    dsimp [L]
    erw [@exteriorPowerCrossMap_ιMulti B _ B' _ _ (PDDifferential A γ') _ _ (PDDifferential A γ) _ _
      (q + 1) (PDMap.pdDiffModuleInst f) (PDMap.pdDiffTowerInst f) (pdDifferentialMap f) v]
    rw [pdOmegaMapExt_ιMulti]
    rfl
  · change (L (0 : PDOmega A B γ (q + 1)) : ExteriorAlgebra B' (PDDifferential A γ')) =
      pdOmegaMapExt f (0 : ExteriorAlgebra B (PDDifferential A γ))
    rw [pdOmegaMapExt_map_zero]
    simpa using map_zero L
  · intro u v _ _ hu hv
    change (L (u + v) : ExteriorAlgebra B' (PDDifferential A γ')) =
      pdOmegaMapExt f ((u : ExteriorAlgebra B (PDDifferential A γ)) + (v : ExteriorAlgebra B (PDDifferential A γ)))
    rw [pdOmegaMapExt_map_add]
    rw [← hu, ← hv]
    rw [map_add L]
    rfl
  · intro b y _ hy
    change (L (b • y) : ExteriorAlgebra B' (PDDifferential A γ')) =
      pdOmegaMapExt f (b • (y : ExteriorAlgebra B (PDDifferential A γ)))
    rw [pdOmegaMapExt_map_smul]
    rw [← hy]
    rw [map_smul L]
    rfl

/-- Graded multiplicativity of `pdOmegaMap` at degrees `(1, q+1)`. -/
theorem pdOmegaMap_mul_d1 (f : PDMap A B B' γ γ') (q : ℕ)
    (x : PDOmega A B γ 1) (y : PDOmega A B γ (q + 1)) :
    pdOmegaMap f (q + 2) (pdOmegaMul A B γ (i := 1) (j := q + 1) x y) =
      pdOmegaMul A B' γ' (i := 1) (j := q + 1) (pdOmegaMap f 1 x) (pdOmegaMap f (q + 1) y) := by
  apply Subtype.ext
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f (q + 1) (pdOmegaMul A B γ x y)]
  rw [pdOmegaMul_coe]
  rw [pdOmegaMul_coe]
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f 0 x]
  rw [pdOmegaMap_eq_pdOmegaMapExt_succ f q y]
  rw [pdOmegaMapExt_map_mul]

/-- The wedge `D(s) ∧ ω` equals `pdOmegaMul (d s) ω`. -/
theorem pdDSWedge_eq_pdOmegaMul (γ : PDStructure I)
    (n : ℕ) (s : B) (ω : PDOmega A B γ (n + 1)) :
    pdDSWedge A B γ n s ω =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 s) ω := by
  let f : PDOmega A B γ (n + 1) →ₗ[B] PDOmega A B γ (n + 2) :=
    pdWedgeLeft A B γ n (universalPDDerivation A γ s)
  let g : PDOmega A B γ (n + 1) →ₗ[B] PDOmega A B γ (n + 2) :=
    { toFun := fun ω => pdOmegaMul A B γ (i := 1) (j := n + 1)
        (pdDeRhamDifferential A B γ 0 s) ω
      map_add' := by
        intro x y
        exact pdOmegaMul_add A B γ (pdDeRhamDifferential A B γ 0 s) x y
      map_smul' := by
        intro b x
        apply Subtype.ext
        show
          ExteriorAlgebra.ιMulti B 1 _ * (b • x).1 =
            b • (ExteriorAlgebra.ιMulti B 1 _ * x.1)
        exact Algebra.mul_smul_comm _ _ _ }
  have hfg : f = g := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change pdWedgeLeft A B γ n (universalPDDerivation A γ s) (exteriorPower.ιMulti B (n + 1) v) =
      pdOmegaMul A B γ (i := 1) (j := n + 1)
        (pdDeRhamDifferential A B γ 0 s) (exteriorPower.ιMulti B (n + 1) v)
    rw [pdWedgeLeft_ιMulti]
    rw [pdDeRhamDifferential_zero]
    apply Subtype.ext
    rw [pdOmegaMul]
    dsimp
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp [Matrix.vecTail, Matrix.vecCons]
  dsimp [g] at hfg
  exact DFunLike.congr_fun hfg ω

/-- The exterior derivative on a scalar multiple: `d (b • u) = d b · u + b • d u`. -/
theorem pdDeRhamDifferential_smul_leibniz (γ : PDStructure I)
    (n : ℕ) (b : B) (u : PDOmega A B γ n) :
    pdDeRhamDifferential A B γ n (b • u) =
      pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 b) u +
        b • pdDeRhamDifferential A B γ n u := by
  cases n with
  | zero =>
      change pdDeRhamDifferential A B γ 0 (b * u) =
        pdOmegaMul A B γ (pdDeRhamDifferential A B γ 0 b) u +
          b • pdDeRhamDifferential A B γ 0 u
      rw [pdDeRhamDifferential_leibniz_zero (A := A) (B := B) (γ := γ) (b := b) (s := u)]
      congr 1
      apply Subtype.ext
      simp only [pdOmegaMul]
      rw [pdOmegaCast_coe_succ]
      rw [Submodule.coe_smul]
      rw [pdDeRhamDifferential_zero]
      rw [show (fun _ : Fin 1 => u • universalPDDerivation A γ b) =
          u • (fun _ => universalPDDerivation A γ b) from by
        funext; rfl]
      rw [ιMulti_one_smul]
      rw [Submodule.coe_smul]
  | succ n =>
      rw [pdDeRhamDifferential_leibniz_succ (γ := γ) (q := n) (b := b) (ω := u)]
      rw [pdDSWedge_eq_pdOmegaMul (γ := γ) (n := n) (s := b) (ω := u)]

/-- `pdOmegaMap` commutes with the de Rham differential (map of complexes). -/
theorem pdOmegaMap_d (f : PDMap A B B' γ γ') (q : ℕ) (ω : PDOmega A B γ q) :
    pdOmegaMap f (q + 1) (pdDeRhamDifferential A B γ q ω) =
      pdDeRhamDifferential A B' γ' q (pdOmegaMap f q ω) := by
  cases q with
  | zero =>
      exact pdOmegaMap_d_zero f ω
  | succ q =>
      let P : PDOmega A B γ (q + 1) → Prop := fun ω =>
        pdOmegaMap f (q + 2) (pdDeRhamDifferential A B γ (q + 1) ω) =
          pdDeRhamDifferential A B' γ' (q + 1) (pdOmegaMap f (q + 1) ω)
      have hgen : ∀ g : Fin (q + 1) → B,
          P (exteriorPower.ιMulti B (q + 1) (fun i => universalPDDerivation A γ (g i))) := by
        intro g
        unfold P
        rw [pdDeRhamDifferential_exact_iMulti A B γ q g]
        rw [pdOmegaMap_zero]
        rw [pdOmegaMap_ιMulti]
        rw [show (fun i : Fin (q + 1) => pdDifferentialMap f (universalPDDerivation A γ (g i))) =
            (fun i : Fin (q + 1) => universalPDDerivation A γ' (f.toAlgHom (g i))) from by
          funext i
          exact pdDifferentialMap_universalPDDerivation f (g i)]
        exact (pdDeRhamDifferential_exact_iMulti A B' γ' q (fun i => f.toAlgHom (g i))).symm
      have hzero : P 0 := by
        unfold P
        rw [pdDeRhamDifferential_zero_of_zero]
        rw [pdOmegaMap_zero]
        rw [pdOmegaMap_zero]
        exact (pdDeRhamDifferential_zero_of_zero (A := A) (B := B') (γ := γ') (n := q + 1)).symm
      have hadd : ∀ u v : PDOmega A B γ (q + 1), P u → P v → P (u + v) := by
        intro u v hu hv
        unfold P at hu hv ⊢
        rw [pdDeRhamDifferential_add γ (q + 1) u v]
        rw [pdOmegaMap_add]
        rw [pdOmegaMap_add]
        rw [pdDeRhamDifferential_add γ' (q + 1)]
        rw [hu, hv]
      have hsmul : ∀ b : B, ∀ u : PDOmega A B γ (q + 1), P u → P (b • u) := by
        intro b u hu
        unfold P at hu ⊢
        rw [pdDeRhamDifferential_smul_leibniz γ (q + 1) b u]
        rw [pdOmegaMap_add]
        rw [pdOmegaMap_mul_d1 f q (pdDeRhamDifferential A B γ 0 b) u]
        rw [pdOmegaMap_d_zero]
        rw [pdOmegaMap_smul f (q + 1) b (pdDeRhamDifferential A B γ (q + 1) u)]
        rw [hu]
        rw [pdOmegaMap_smul f q b u]
        rw [pdDeRhamDifferential_smul_leibniz γ' (q + 1) (f.toAlgHom b)
          (pdOmegaMap f (q + 1) u)]
      have hspan : Submodule.span B
          (Set.range fun g : Fin (q + 1) → B =>
            (exteriorPower.ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i) :
              PDOmega A B γ (q + 1))) = ⊤ :=
        span_pdOmega_exact_eq_top A B γ q
      have htop : ω ∈ (⊤ : Submodule B (PDOmega A B γ (q + 1))) := trivial
      rw [← hspan] at htop
      exact Submodule.span_induction (p := fun y (_ : y ∈ _) => P y)
        (by
          intro y hy
          rcases hy with ⟨g, rfl⟩
          exact hgen g)
        (by simpa using hzero)
        (by
          intro u v _ _ hu hv
          exact hadd u v hu hv)
        (by
          intro b u _ hu
          exact hsmul b u hu)
        htop

/- Every scalar power of a universal one-form is closed.  This is the
   Teichmuller closedness calculation needed by the finite Frobenius stage. -/
set_option maxHeartbeats 2000000 in
theorem pdDeRhamDifferential_pow_smul_universal_closed
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {I : Ideal B} (γ : PDStructure I) (m : ℕ) (a : B) :
    pdDeRhamDifferential A B γ 1
      (a ^ m • pdDeRhamDifferential A B γ 0 a) = 0 := by
  have hpow : ∀ (k : ℕ),
      universalPDDerivation (A := A) (γ := γ) (a ^ (k + 1)) =
        (k + 1 : B) • (a ^ k • universalPDDerivation (A := A) (γ := γ) a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show a ^ (k + 1 + 1) = a ^ (k + 1) * a by rw [pow_succ]]
        rw [universalPDDerivation_leibniz, ih]
        simp [Nat.cast_add, Nat.cast_one, add_smul, smul_smul,
          pow_succ, mul_add, add_mul, mul_assoc, add_assoc, add_comm,
          add_left_comm]
        module
  induction m with
  | zero =>
      simpa using
        (pdDeRhamDifferential_sq (A := A) (B := B) γ 0 a)
  | succ m ih =>
      rw [pdDeRhamDifferential_smul_leibniz (A := A) (B := B) γ 1
        (a ^ (m + 1)) (pdDeRhamDifferential A B γ 0 a)]
      rw [pdDeRhamDifferential_zero, hpow m]
      rw [pdDeRhamDifferential_sq (A := A) (B := B) γ 0 a,
        smul_zero, add_zero]
      rw [pdDeRhamDifferential_zero]
      simp [pdOmegaMul, smul_smul]

 end pdOmegaMapD

end DRW
