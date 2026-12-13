import MyProject.dRW_LZ.ExteriorPowerFun

/-!
# Cross-ring exterior algebra hom and the coe bridge lemma

M0 workhorse file for the Thm 5.6 induction-step rebuild.

Generic cross situation: ring maps `B → B'` and `φ : M →ₗ[B] N` where `M` is
a `B`-module and `N` a `B'`-module (viewed as a `B`-module by restriction).
`exteriorPowerCrossMap n φ : ⋀[B]^n M →ₗ[B] ⋀[B']^n N` is available from
`ExteriorPowerFun.lean`.

## Contents

1. `exteriorPowerCrossMapExtHom` : the induced algebra homomorphism
   `ExteriorAlgebra B M →ₐ[B] ExteriorAlgebra B' N` (analogue of
   `pdOmegaMapExtHom` in `PDFunct.lean` for a cross base change), with
   mul/one/zero/add/smul/ι/ιMulti lemmas.
2. `exteriorPowerCrossMap_coe` : at positive degrees the cross exterior-power
   map agrees with the algebra hom on the coe into the ambient exterior
   algebra.  This is the bridge consumed by the M1 lemmas
   `restrictionTransport_mul` / `restrictionTransport_d`.

All 0 `sorry`.
-/

noncomputable section

namespace DRW

universe u v w w'

section CrossExt

variable {B : Type u} [CommRing B]
variable {B' : Type v} [CommRing B'] [Algebra B B']
variable {M : Type w} [AddCommGroup M] [Module B M]
variable {N : Type w'} [AddCommGroup N] [Module B' N]

open exteriorPower

/-- The induced *algebra homomorphism* on ambient exterior algebras:
`ExteriorAlgebra B M →ₐ[B] ExteriorAlgebra B' N` lifting `x ↦ ι'(φ x)` on
degree 1. -/
def exteriorPowerCrossMapExtHom
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) :
    ExteriorAlgebra B M →ₐ[B] ExteriorAlgebra B' N := by
  -- Transport lemmas: the `B`-action on a `B'`-module with a scalar tower
  -- agrees with the action through `algebraMap B B'`.
  have hsmulN : ∀ (b : B) (y : N), b • y = (algebraMap B B' b : B') • y := by
    intro b y
    rw [Algebra.algebraMap_eq_smul_one (R := B) (A := B') b, smul_assoc, one_smul]
  have hsmulE : ∀ (b : B) (z : ExteriorAlgebra B' N),
      b • z = (algebraMap B B' b : B') • z := by
    intro b z
    rw [Algebra.algebraMap_eq_smul_one (R := B) (A := B') b, smul_assoc, one_smul]
  let ιB : N →ₗ[B] ExteriorAlgebra B' N :=
    { toFun := fun y => ExteriorAlgebra.ι B' y
      map_add' := by intro y z; exact map_add (ExteriorAlgebra.ι B') y z
      map_smul' := by
        intro b y
        simp only [RingHom.id_apply]
        show ExteriorAlgebra.ι B' (b • y) = b • ExteriorAlgebra.ι B' y
        exact (congrArg (ExteriorAlgebra.ι B') (hsmulN b y)).trans
          ((map_smul (ExteriorAlgebra.ι (R := B') (M := N)) (algebraMap B B' b) y).trans
            (hsmulE b (ExteriorAlgebra.ι B' y)).symm) }
  let φ' : M →ₗ[B] ExteriorAlgebra B' N := ιB.comp φ
  exact ExteriorAlgebra.lift B ⟨φ', by
    intro m
    show φ' m * φ' m = 0
    simp [φ']
    exact ExteriorAlgebra.ι_sq_zero (R := B') (M := N) _⟩

/-- Unbundled version of `exteriorPowerCrossMapExtHom`. -/
def exteriorPowerCrossMapExt
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) :
    ExteriorAlgebra B M → ExteriorAlgebra B' N :=
  (exteriorPowerCrossMapExtHom (B' := B') φ :
    ExteriorAlgebra B M →ₐ[B] ExteriorAlgebra B' N)

theorem exteriorPowerCrossMapExt_map_mul
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N)
    (x y : ExteriorAlgebra B M) :
    (exteriorPowerCrossMapExt (B' := B') φ (x * y) : ExteriorAlgebra B' N) =
      (exteriorPowerCrossMapExt (B' := B') φ x : ExteriorAlgebra B' N) *
      (exteriorPowerCrossMapExt (B' := B') φ y : ExteriorAlgebra B' N) :=
  map_mul (exteriorPowerCrossMapExtHom (B' := B') φ) x y

theorem exteriorPowerCrossMapExt_map_one
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) :
    (exteriorPowerCrossMapExt (B' := B') φ (1 : ExteriorAlgebra B M) :
      ExteriorAlgebra B' N) = (1 : ExteriorAlgebra B' N) :=
  map_one (exteriorPowerCrossMapExtHom (B' := B') φ)

theorem exteriorPowerCrossMapExt_map_zero
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) :
    (exteriorPowerCrossMapExt (B' := B') φ (0 : ExteriorAlgebra B M) :
      ExteriorAlgebra B' N) = (0 : ExteriorAlgebra B' N) :=
  map_zero (exteriorPowerCrossMapExtHom (B' := B') φ)

theorem exteriorPowerCrossMapExt_map_add
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N)
    (x y : ExteriorAlgebra B M) :
    (exteriorPowerCrossMapExt (B' := B') φ (x + y) : ExteriorAlgebra B' N) =
      (exteriorPowerCrossMapExt (B' := B') φ x : ExteriorAlgebra B' N) +
        (exteriorPowerCrossMapExt (B' := B') φ y : ExteriorAlgebra B' N) :=
  map_add (exteriorPowerCrossMapExtHom (B' := B') φ) x y

theorem exteriorPowerCrossMapExt_map_smul
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N)
    (b : B) (x : ExteriorAlgebra B M) :
    (exteriorPowerCrossMapExt (B' := B') φ (b • x) : ExteriorAlgebra B' N) =
      (b • (exteriorPowerCrossMapExt (B' := B') φ x : ExteriorAlgebra B' N) :
        ExteriorAlgebra B' N) :=
  map_smul (exteriorPowerCrossMapExtHom (B' := B') φ) b x

/-- On degree-1 generators the algebra hom is `ι' ∘ φ`. -/
theorem exteriorPowerCrossMapExt_ι
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N)
    (x : M) :
    (exteriorPowerCrossMapExt (B' := B') φ (ExteriorAlgebra.ι B x) :
      ExteriorAlgebra B' N) = ExteriorAlgebra.ι B' (φ x) := by
  change ((exteriorPowerCrossMapExtHom (B' := B') φ :
      ExteriorAlgebra B M →ₐ[B] ExteriorAlgebra B' N)
      (ExteriorAlgebra.ι B x)) = _
  rw [exteriorPowerCrossMapExtHom]
  erw [ExteriorAlgebra.lift_ι_apply]
  rfl

/-- On `ιMulti` generators the algebra hom is componentwise. -/
theorem exteriorPowerCrossMapExt_ιMulti
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) :
    ∀ n : ℕ, ∀ v : Fin n → M,
      (exteriorPowerCrossMapExt (B' := B') φ (ExteriorAlgebra.ιMulti B n v) :
        ExteriorAlgebra B' N) =
        ExteriorAlgebra.ιMulti B' n (fun i => φ (v i))
  | 0, v => by
      rw [ExteriorAlgebra.ιMulti_zero_apply,
        exteriorPowerCrossMapExt_map_one (B' := B') φ]
      rfl
  | n + 1, v => by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rw [exteriorPowerCrossMapExt_map_mul]
      rw [exteriorPowerCrossMapExt_ι]
      rw [exteriorPowerCrossMapExt_ιMulti φ n (Matrix.vecTail v)]
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rfl

/-- **Bridge lemma**: at positive degree `n`, the cross exterior-power map
agrees with the ambient algebra hom on the coe into `ExteriorAlgebra`.
(Analogue of `pdOmegaMap_eq_pdOmegaMapExt_succ` in `PDFunct.lean`.) -/
theorem exteriorPowerCrossMap_coe
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) (n : ℕ)
    (x : ⋀[B]^n M) :
    (exteriorPowerCrossMap (B' := B') n φ x : ExteriorAlgebra B' N) =
      (exteriorPowerCrossMapExt (B' := B') φ (x : ExteriorAlgebra B M) :
        ExteriorAlgebra B' N) := by
  have hspan : Submodule.span B (Set.range (exteriorPower.ιMulti B n)) =
      (⊤ : Submodule B (⋀[B]^n M)) :=
    exteriorPower.ιMulti_span (R := B) (n := n) (M := M)
  have hx : (x : ⋀[B]^n M) ∈ (⊤ : Submodule B (⋀[B]^n M)) := trivial
  rw [← hspan] at hx
  refine Submodule.span_induction
    (p := fun y (_ : y ∈ _) =>
      (exteriorPowerCrossMap (B' := B') n φ y : ExteriorAlgebra B' N) =
        (exteriorPowerCrossMapExt (B' := B') φ (y : ExteriorAlgebra B M) :
          ExteriorAlgebra B' N))
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨v, rfl⟩
    change (exteriorPowerCrossMap (B' := B') n φ (exteriorPower.ιMulti B n v) :
      ExteriorAlgebra B' N) =
      exteriorPowerCrossMapExt (B' := B') φ (ExteriorAlgebra.ιMulti B n v)
    rw [exteriorPowerCrossMap_ιMulti]
    rw [exteriorPowerCrossMapExt_ιMulti]
    rfl
  · change (exteriorPowerCrossMap (B' := B') n φ (0 : ⋀[B]^n M) :
      ExteriorAlgebra B' N) =
      exteriorPowerCrossMapExt (B' := B') φ (0 : ExteriorAlgebra B M)
    rw [exteriorPowerCrossMapExt_map_zero]
    simp [map_zero (exteriorPowerCrossMap (B' := B') n φ)]
  · intro y z _ _ hy hz
    change (exteriorPowerCrossMap (B' := B') n φ (y + z) : ExteriorAlgebra B' N) =
      exteriorPowerCrossMapExt (B' := B') φ
        ((y : ExteriorAlgebra B M) + (z : ExteriorAlgebra B M))
    rw [exteriorPowerCrossMapExt_map_add]
    rw [← hy, ← hz]
    rw [map_add (exteriorPowerCrossMap (B' := B') n φ)]
    rfl
  · intro b y _ hy
    change (exteriorPowerCrossMap (B' := B') n φ (b • y) : ExteriorAlgebra B' N) =
      exteriorPowerCrossMapExt (B' := B') φ (b • (y : ExteriorAlgebra B M))
    rw [exteriorPowerCrossMapExt_map_smul]
    rw [← hy]
    rw [map_smul (exteriorPowerCrossMap (B' := B') n φ)]
    rfl

theorem exteriorPowerCrossMap_coe_infer
    [Module B N] [IsScalarTower B B' N] (φ : M →ₗ[B] N) (n : ℕ)
    (x : ⋀[B]^n M) :
    (exteriorPowerCrossMap (B' := B') n φ x : ExteriorAlgebra B' N) =
      (exteriorPowerCrossMapExt (B' := B') φ (x : ExteriorAlgebra B M) :
        ExteriorAlgebra B' N) := by
  exact exteriorPowerCrossMap_coe φ n x

end CrossExt

end DRW

end
