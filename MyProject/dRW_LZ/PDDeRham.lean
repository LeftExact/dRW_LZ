import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import MyProject.dRW_LZ.PDDerivation
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The PD de Rham complex (Section 4.4 of `Short.tex`)

The PD de Rham complex Ω^•_{B/A,γ} is the exterior algebra ⋀_B(Ω¹_{B/A,γ}) equipped with
the Leibniz extension of the universal PD-derivation.

## Jet-module construction

The higher differentials are determined by the rule
`d(b₀ db₁ ∧ ⋯ ∧ dbₚ) = db₀ ∧ db₁ ∧ ⋯ ∧ dbₚ`, as for the ordinary de Rham complex
(Stacks Project, Tag 0FKF, *The de Rham complex*).  They are constructed with jet modules:

* Define `PDJet p := PDOmega (p+1) × PDOmega (p+2)` with twisted `B`-action
  `b • (α, β) = (b • α, b • β + D_PD(b) ∧ α)`.
* The map `b ↦ (D_PD(b), 0)` is an `A`-derivation into `PDJet 0` — the Leibniz defect
  `D_PD(b) ∧ D_PD(c) + D_PD(c) ∧ D_PD(b)` vanishes by antisymmetry of the wedge.
* The alternating jet wedge `(PDJet 0)^{n+1} → PDJet n` plus the `A`-linear
  second-component projection gives `d : PDOmega (q+1) → PDOmega (q+2)`.

The key identity `wedge_antidiag_cancel` makes the derivation satisfy the Leibniz rule.
-/

noncomputable section

open scoped TensorProduct Classical
open exteriorPower

namespace DRW

section PDDeRham

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
variable {I : Ideal B} (γ : PDStructure I)

/-- The degree-`q` piece of the PD de Rham complex. -/
@[reducible]
def PDOmega (γ : PDStructure I) : ℕ → Type _
  | 0 => B
  | q + 1 => ⋀[B]^(q + 1) (PDDifferential A γ)

/-- `AddCommGroup` on `PDOmega`. -/
noncomputable instance pdOmegaAddCommGroup (n : ℕ) : AddCommGroup (PDOmega A B γ n) :=
  match n with
  | 0 => inferInstance
  | _q + 1 => inferInstance

/-- `Module B` on `PDOmega`. -/
noncomputable instance pdOmegaModuleB (n : ℕ) : Module B (PDOmega A B γ n) :=
  match n with
  | 0 => inferInstance
  | _q + 1 => inferInstance

/-- Helper: the exterior-power zero. -/
noncomputable def pdHighZero (γ : PDStructure I) (n : ℕ) :
    ⋀[B]^n (PDDifferential A γ) :=
  (0 : ⋀[B]^n (PDDifferential A γ))

/-- Left-wedge a PD-1-form against an (n+1)-form. -/
noncomputable def pdWedgeLeft (n : ℕ) (a : PDDifferential A γ) :
    PDOmega A B γ (n + 1) →ₗ[B] PDOmega A B γ (n + 2) :=
  let alt := AlternatingMap.curryLeft (ιMulti B (n + 2)) a
  alternatingMapLinearEquiv alt

theorem pdWedgeLeft_smul (n : ℕ) (a : PDDifferential A γ) (b : B)
    (v : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n a (b • v) = b • pdWedgeLeft A B γ n a v :=
  (pdWedgeLeft A B γ n a).map_smul b v

theorem pdWedgeLeft_add (n : ℕ) (a : PDDifferential A γ)
    (v w : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n a (v + w) = pdWedgeLeft A B γ n a v + pdWedgeLeft A B γ n a w :=
  map_add (pdWedgeLeft A B γ n a) v w

@[simp] theorem pdWedgeLeft_zero_right (n : ℕ) (a : PDDifferential A γ) :
    pdWedgeLeft A B γ n a 0 = 0 :=
  map_zero (pdWedgeLeft A B γ n a)

/-- `pdWedgeLeft` vanishes when the first argument is zero.
    Follows from `AlternatingMap.curryLeft` being a `LinearMap` in the first argument. -/
@[simp] theorem pdWedgeLeft_zero_left (n : ℕ)
    (v : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n (0 : PDDifferential A γ) v = 0 := by
  show alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) (0 : PDDifferential A γ)) v = 0
  simp only [LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.zero_apply]

/-- `pdWedgeLeft` is additive in the first argument.
    Follows from `AlternatingMap.curryLeft` being a `LinearMap` in the first argument. -/
theorem pdWedgeLeft_add_left (n : ℕ) (a a' : PDDifferential A γ)
    (v : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n (a + a') v =
      pdWedgeLeft A B γ n a v + pdWedgeLeft A B γ n a' v := by
  show alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) (a + a')) v =
    alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) a) v +
    alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) a') v
  simp only [LinearMap.map_add, LinearEquiv.map_add, LinearMap.add_apply]

/-- `pdWedgeLeft` is homogeneous in the first argument.
    Follows from `AlternatingMap.curryLeft` being a `LinearMap` in the first argument. -/
theorem pdWedgeLeft_smul_left (n : ℕ) (c : B) (a : PDDifferential A γ)
    (v : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n (c • a) v = c • pdWedgeLeft A B γ n a v := by
  show alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) (c • a)) v =
    c • alternatingMapLinearEquiv (AlternatingMap.curryLeft (ιMulti B (n + 2)) a) v
  simp only [LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.smul_apply]

@[simp] theorem pdWedgeLeft_ιMulti (n : ℕ) (a : PDDifferential A γ)
    (v : Fin (n + 1) → PDDifferential A γ) :
    pdWedgeLeft A B γ n a (ιMulti B (n + 1) v) =
      ιMulti B (n + 2) (Fin.cons a v) := by
  simp [pdWedgeLeft, alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]

/-- `D_PD(s) ∧ ω` for `s ∈ B` and `ω ∈ PDOmega (n+1)`. -/
noncomputable def pdDSWedge (n : ℕ) (s : B)
    (ω : PDOmega A B γ (n + 1)) : PDOmega A B γ (n + 2) :=
  pdWedgeLeft A B γ n (universalPDDerivation A γ s) ω

@[simp] theorem pdDSWedge_apply (n : ℕ) (s : B)
    (ω : PDOmega A B γ (n + 1)) :
    pdDSWedge A B γ n s ω =
      pdWedgeLeft A B γ n (universalPDDerivation A γ s) ω := rfl

/-- `pdDSWedge` is additive in the `ω` argument. -/
theorem pdDSWedge_add_form (n : ℕ) (s : B) (v w : PDOmega A B γ (n + 1)) :
    pdDSWedge A B γ n s (v + w) = pdDSWedge A B γ n s v + pdDSWedge A B γ n s w :=
  pdWedgeLeft_add A B γ n _ v w

/-- `pdDSWedge` is homogeneous in the `ω` argument. -/
theorem pdDSWedge_smul_form (n : ℕ) (s b : B) (v : PDOmega A B γ (n + 1)) :
    pdDSWedge A B γ n s (b • v) = b • pdDSWedge A B γ n s v :=
  pdWedgeLeft_smul A B γ n _ b v

/-- Antisymmetry of the wedge: `a ∧ b + b ∧ a = 0` in `⋀²(B, M)`. -/
private theorem pdWedge_antisymm (a b : PDDifferential A γ) :
    ιMulti B 2 (Fin.cons a fun _ => b) +
      ιMulti B 2 (Fin.cons b fun _ => a) = 0 := by
  have hswap :
      (Fin.cons a (fun _ => b) : Fin 2 → PDDifferential A γ) ∘
        Equiv.swap (0 : Fin 2) 1 =
      Fin.cons b fun _ => a := by
    funext k; fin_cases k <;>
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.cons_zero]
  have h := AlternatingMap.map_swap (ιMulti B 2)
    (Fin.cons a fun _ => b) (i := 0) (j := 1) (by decide)
  rw [hswap] at h; rw [h, add_neg_cancel]

/-! ## Helper lemmas for `universalPDDerivation` -/

/-- Leibniz rule: `D_PD(a * b) = a • D_PD(b) + b • D_PD(a)`. -/
theorem universalPDDerivation_leibniz (a b : B) :
    universalPDDerivation A γ (a * b) =
      a • universalPDDerivation A γ b + b • universalPDDerivation A γ a := by
  show Submodule.mkQ (pdRelation A γ)
      (KaehlerDifferential.D A B (a * b)) =
    a • Submodule.mkQ (pdRelation A γ) (KaehlerDifferential.D A B b) +
      b • Submodule.mkQ (pdRelation A γ) (KaehlerDifferential.D A B a)
  rw [← (Submodule.mkQ _).map_smul, ← (Submodule.mkQ _).map_smul,
    ← (Submodule.mkQ _).map_add]
  congr 1; exact (KaehlerDifferential.D A B).leibniz a b

/-- `D_PD(1) = 0`. -/
theorem universalPDDerivation_one_eq_zero :
    universalPDDerivation A γ (1 : B) = 0 := by
  show Submodule.mkQ (pdRelation A γ) (KaehlerDifferential.D A B 1) = 0
  rw [← (Submodule.mkQ _).map_zero]
  congr 1; exact (KaehlerDifferential.D A B).map_one_eq_zero

/-- `D_PD(algebraMap r) = 0` for constants. -/
theorem universalPDDerivation_algebraMap (r : A) :
    universalPDDerivation A γ (algebraMap A B r) = 0 := by
  show Submodule.mkQ (pdRelation A γ) (KaehlerDifferential.D A B (algebraMap A B r)) = 0
  rw [← (Submodule.mkQ _).map_zero]
  congr 1; exact (KaehlerDifferential.D A B).map_algebraMap r

/-- `D_PD` is additive. -/
theorem universalPDDerivation_add (a b : B) :
    universalPDDerivation A γ (a + b) =
      universalPDDerivation A γ a + universalPDDerivation A γ b :=
  map_add (universalPDDerivation A γ) a b

/-- `D_PD` is A-linear: `D(algebraMap r • b) = algebraMap r • D(b)`. -/
theorem universalPDDerivation_smul (r : A) (b : B) :
    universalPDDerivation A γ (algebraMap A B r • b) =
      algebraMap A B r • universalPDDerivation A γ b := by
  rw [smul_eq_mul, universalPDDerivation_leibniz,
    universalPDDerivation_algebraMap, smul_zero, add_zero]

/-- `pdWedgeLeft` with a product derivation splits via Leibniz. -/
theorem pdWedgeLeft_leibniz (n : ℕ) (a b : B)
    (v : PDOmega A B γ (n + 1)) :
    pdWedgeLeft A B γ n (universalPDDerivation A γ (a * b)) v =
      a • pdWedgeLeft A B γ n (universalPDDerivation A γ b) v +
        b • pdWedgeLeft A B γ n (universalPDDerivation A γ a) v := by
  rw [universalPDDerivation_leibniz, pdWedgeLeft_add_left,
    pdWedgeLeft_smul_left, pdWedgeLeft_smul_left]

/-! ## ιMulti properties for Fin 1 via oneEquiv -/

/-- A-module action on exterior powers via algebraMap: `r • v = algebraMap A B r • v`. -/
noncomputable instance (n : ℕ) : Module A (⋀[B]^n (PDDifferential A γ)) :=
  Module.compHom (⋀[B]^n (PDDifferential A γ)) (algebraMap A B)

/-- Helper: A-smul equals algebraMap smul on exterior powers. -/
@[simp] theorem smul_A_eq_algebraMap (n : ℕ) (r : A) (v : ⋀[B]^n (PDDifferential A γ)) :
    (r • v : ⋀[B]^n (PDDifferential A γ)) = algebraMap A B r • v := rfl

/-- `ιMulti B 1` of the zero function is zero, via `oneEquiv` injectivity. -/
theorem ιMulti_one_zero :
    ιMulti B 1 (0 : Fin 1 → PDDifferential A γ) = 0 :=
  (oneEquiv B (PDDifferential A γ)).injective (by
    simp [LinearEquiv.map_zero])

/-- `ιMulti B 1` preserves addition, via `oneEquiv` injectivity. -/
theorem ιMulti_one_add (f g : Fin 1 → PDDifferential A γ) :
    ιMulti B 1 (f + g) = ιMulti B 1 f + ιMulti B 1 g :=
  (oneEquiv B (PDDifferential A γ)).injective (by
    simp [oneEquiv_ιMulti, Pi.add_apply, LinearEquiv.map_add])

/-- `ιMulti B 1` preserves scalar multiplication, via `oneEquiv` injectivity. -/
theorem ιMulti_one_smul (c : B) (f : Fin 1 → PDDifferential A γ) :
    ιMulti B 1 (c • f) = c • ιMulti B 1 f :=
  (oneEquiv B (PDDifferential A γ)).injective (by
    rw [LinearEquiv.map_smul, oneEquiv_ιMulti, oneEquiv_ιMulti, Pi.smul_apply])

/-! ## Jet module for the Leibniz extension -/

section PDJet

/-- Jet module: pairs `(α, β) : PDOmega (p+1) × PDOmega (p+2)` with twisted `B`-action
`b • (α, β) = (b • α, b • β + D_PD(b) ∧ α)` encoding the Leibniz rule. -/
@[ext]
structure PDJet (p : ℕ) where
  val : PDOmega A B γ (p + 1)
  der : PDOmega A B γ (p + 2)

namespace PDJet

variable {p : ℕ}

noncomputable instance : Zero (PDJet A B γ p) := ⟨⟨0, 0⟩⟩
noncomputable instance : Add (PDJet A B γ p) := ⟨fun x y => ⟨x.val + y.val, x.der + y.der⟩⟩
noncomputable instance : Neg (PDJet A B γ p) := ⟨fun x => ⟨-x.val, -x.der⟩⟩
noncomputable instance : Sub (PDJet A B γ p) := ⟨fun x y => ⟨x.val - y.val, x.der - y.der⟩⟩
noncomputable instance : SMul ℕ (PDJet A B γ p) := ⟨fun n x => ⟨n • x.val, n • x.der⟩⟩
noncomputable instance : SMul ℤ (PDJet A B γ p) := ⟨fun n x => ⟨n • x.val, n • x.der⟩⟩

@[simp] theorem zero_val : (0 : PDJet A B γ p).val = 0 := rfl
@[simp] theorem zero_der : (0 : PDJet A B γ p).der = 0 := rfl
@[simp] theorem add_val (x y : PDJet A B γ p) : (x + y).val = x.val + y.val := rfl
@[simp] theorem add_der (x y : PDJet A B γ p) : (x + y).der = x.der + y.der := rfl
@[simp] theorem neg_val (x : PDJet A B γ p) : (-x).val = -x.val := rfl
@[simp] theorem neg_der (x : PDJet A B γ p) : (-x).der = -x.der := rfl
@[simp] theorem mk_val (α : PDOmega A B γ (p + 1)) (β : PDOmega A B γ (p + 2)) :
    (PDJet.mk α β : PDJet A B γ p).val = α := rfl
@[simp] theorem mk_der (α : PDOmega A B γ (p + 1)) (β : PDOmega A B γ (p + 2)) :
    (PDJet.mk α β : PDJet A B γ p).der = β := rfl

private def toProd (x : PDJet A B γ p) :
    PDOmega A B γ (p + 1) × PDOmega A B γ (p + 2) := (x.val, x.der)

private theorem toProd_injective : Function.Injective (toProd A B γ (p := p)) := by
  intro x y h
  have h1 : x.val = y.val := congrArg Prod.fst h
  have h2 : x.der = y.der := congrArg Prod.snd h
  cases x; cases y; cases h1; cases h2; rfl

noncomputable instance : AddCommGroup (PDJet A B γ p) :=
  (toProd_injective A B γ).addCommGroup (toProd A B γ)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Twisted `B`-action: `b • (α, β) = (b • α, b • β + D_PD(b) ∧ α)`. -/
noncomputable instance : SMul B (PDJet A B γ p) :=
  ⟨fun b x => ⟨b • x.val, b • x.der + pdDSWedge A B γ p b x.val⟩⟩

@[simp] theorem smul_val (b : B) (x : PDJet A B γ p) :
    (b • x).val = b • x.val := rfl
@[simp] theorem smul_der (b : B) (x : PDJet A B γ p) :
    (b • x).der = b • x.der + pdDSWedge A B γ p b x.val := rfl

/-- Key identity: `D_PD(b) ∧ D_PD(c) + D_PD(c) ∧ D_PD(b) = 0`. -/
theorem wedge_antidiag_cancel (b c : B) :
    pdDSWedge A B γ 0 b (ιMulti B 1 (fun _ => universalPDDerivation A γ c)) +
      pdDSWedge A B γ 0 c (ιMulti B 1 (fun _ => universalPDDerivation A γ b)) = 0 := by
  rw [pdDSWedge_apply, pdWedgeLeft_ιMulti, pdDSWedge_apply, pdWedgeLeft_ιMulti]
  exact pdWedge_antisymm A B γ _ _

/-- The twisted `B`-action forms a `B`-module. -/
noncomputable instance : Module B (PDJet A B γ p) where
  smul := (· • ·)
  one_smul x := by
    refine PDJet.ext ?_ ?_
    · exact one_smul B x.val
    · show (1 : B) • x.der + pdWedgeLeft A B γ p (universalPDDerivation A γ 1) x.val = x.der
      rw [universalPDDerivation_one_eq_zero, pdWedgeLeft_zero_left, one_smul, add_zero]
  mul_smul b c x := by
    refine PDJet.ext ?_ ?_
    · exact mul_smul b c x.val
    · show (b * c) • x.der +
          pdWedgeLeft A B γ p (universalPDDerivation A γ (b * c)) x.val =
        b • (c • x.der + pdWedgeLeft A B γ p (universalPDDerivation A γ c) x.val) +
          pdWedgeLeft A B γ p (universalPDDerivation A γ b) (c • x.val)
      rw [universalPDDerivation_leibniz, pdWedgeLeft_add_left,
        pdWedgeLeft_smul_left, pdWedgeLeft_smul_left, pdWedgeLeft_smul,
        mul_smul, smul_add]
      abel
  smul_zero b := by
    refine PDJet.ext ?_ ?_
    · exact smul_zero b
    · show b • (0 : PDOmega A B γ (p + 2)) +
          pdWedgeLeft A B γ p (universalPDDerivation A γ b) (0 : PDOmega A B γ (p + 1)) = 0
      rw [smul_zero, pdWedgeLeft_zero_right, add_zero]
  smul_add b x y := by
    refine PDJet.ext ?_ ?_
    · exact smul_add b x.val y.val
    · show b • (x.der + y.der) +
          pdWedgeLeft A B γ p (universalPDDerivation A γ b) (x.val + y.val) =
        (b • x.der + pdWedgeLeft A B γ p (universalPDDerivation A γ b) x.val) +
          (b • y.der + pdWedgeLeft A B γ p (universalPDDerivation A γ b) y.val)
      rw [smul_add, pdWedgeLeft_add]
      abel
  add_smul b c x := by
    refine PDJet.ext ?_ ?_
    · exact add_smul b c x.val
    · show (b + c) • x.der +
          pdWedgeLeft A B γ p (universalPDDerivation A γ (b + c)) x.val =
        (b • x.der + pdWedgeLeft A B γ p (universalPDDerivation A γ b) x.val) +
          (c • x.der + pdWedgeLeft A B γ p (universalPDDerivation A γ c) x.val)
      rw [universalPDDerivation_add, pdWedgeLeft_add_left, add_smul]
      abel
  zero_smul x := by
    refine PDJet.ext ?_ ?_
    · exact zero_smul B x.val
    · show (0 : B) • x.der +
          pdWedgeLeft A B γ p (universalPDDerivation A γ 0) x.val = 0
      rw [map_zero, pdWedgeLeft_zero_left, zero_smul, add_zero]

noncomputable instance : Module A (PDJet A B γ p) := Module.compHom _ (algebraMap A B)
noncomputable instance : IsScalarTower A B (PDJet A B γ p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- Helper: the pdJetDeriv as a raw PDJet-valued function. -/
noncomputable def pdJetDerivFun (b : B) : PDJet A B γ 0 :=
  ⟨ιMulti B 1 (fun _ => universalPDDerivation A γ b), 0⟩

/-- The `A`-derivation `b ↦ (D_PD(b), 0)` into `PDJet 0`. The Leibniz defect in the
second component vanishes by antisymmetry of the wedge. -/
noncomputable def pdJetDeriv : Derivation A B (PDJet A B γ 0) :=
  { toFun := pdJetDerivFun A B γ
    map_add' b c := by
      show PDJet.mk (ιMulti B 1 (fun _ => universalPDDerivation A γ (b + c))) 0 =
        PDJet.mk (ιMulti B 1 (fun _ => universalPDDerivation A γ b) +
                   ιMulti B 1 (fun _ => universalPDDerivation A γ c)) (0 + 0)
      congr 1
      · have key : (fun _ : Fin 1 => universalPDDerivation A γ (b + c)) =
          (fun _ => universalPDDerivation A γ b) + (fun _ => universalPDDerivation A γ c) := by
          funext _; exact universalPDDerivation_add A B γ b c
        rw [key, ιMulti_one_add]
      · exact (zero_add _).symm
    map_smul' r b := by
      simp only [RingHom.id_apply]
      show PDJet.mk (ιMulti B 1 (fun _ => universalPDDerivation A γ (r • b))) 0 =
        PDJet.mk ((algebraMap A B r) • ιMulti B 1 (fun _ => universalPDDerivation A γ b))
          ((algebraMap A B r) • 0 + pdDSWedge A B γ 0 (algebraMap A B r)
            (ιMulti B 1 (fun _ => universalPDDerivation A γ b)))
      -- val component
      have hval : (r • b : B) = (algebraMap A B r * b : B) := Algebra.smul_def r b
      have hsmul : (algebraMap A B r * b : B) = (algebraMap A B r • b : B) := (smul_eq_mul ..).symm
      have key₁ : (fun _ : Fin 1 => (algebraMap A B r : B) • universalPDDerivation A γ b) =
          (algebraMap A B r : B) • (fun _ => universalPDDerivation A γ b) := by
        funext _; rfl
      -- der component: both sides reduce to 0
      congr 1
      · rw [hval, hsmul, universalPDDerivation_smul, key₁, ιMulti_one_smul]
      · rw [smul_zero]
        have hds : pdDSWedge A B γ 0 (algebraMap A B r)
            (ιMulti B 1 fun _ => universalPDDerivation A γ b) = 0 := by
          simp only [pdDSWedge_apply]
          rw [show universalPDDerivation A γ (algebraMap A B r) = 0 from
            universalPDDerivation_algebraMap A B γ r]
          exact pdWedgeLeft_zero_left A B γ _ _
        simp only [hds, zero_add]
    map_one_eq_zero' := by
      show PDJet.mk (ιMulti B 1 (fun _ => universalPDDerivation A γ 1)) 0 = 0
      congr 1
      · rw [universalPDDerivation_one_eq_zero]; exact ιMulti_one_zero A B γ
    leibniz' b c := by
      show pdJetDerivFun A B γ (b * c) = b • pdJetDerivFun A B γ c + c • pdJetDerivFun A B γ b
      unfold pdJetDerivFun
      refine PDJet.ext ?_ ?_
      · show ιMulti B 1 (fun _ => universalPDDerivation A γ (b * c)) =
          b • ιMulti B 1 (fun _ => universalPDDerivation A γ c) +
            c • ιMulti B 1 (fun _ => universalPDDerivation A γ b)
        rw [universalPDDerivation_leibniz]
        have key : (fun _ : Fin 1 => b • universalPDDerivation A γ c +
              c • universalPDDerivation A γ b) =
            (b • (fun _ => universalPDDerivation A γ c) +
              c • (fun _ => universalPDDerivation A γ b)) := by
          funext _; rfl
        rw [key, ιMulti_one_add, ιMulti_one_smul, ιMulti_one_smul]
      · show (0 : PDOmega A B γ 2) =
          (b • (⟨ιMulti B 1 fun _ => universalPDDerivation A γ c, 0⟩ : PDJet A B γ 0) +
           c • (⟨ιMulti B 1 fun _ => universalPDDerivation A γ b, 0⟩ : PDJet A B γ 0)).der
        simp only [add_der, smul_der, smul_zero, zero_add,
          pdDSWedge_apply]
        exact (wedge_antidiag_cancel A B γ b c).symm }

end PDJet
end PDJet

/-! ## Jet-module Leibniz extension

The Leibniz extension of `pdJetDeriv : B → PDJet 0` to the exterior algebra follows
the same pattern as `MyProject.DeRham.Jet`:

1. `jetOfPDDeRham : M₀ →ₗ[B] PDJet 0` — B-linear lift via universal property
2. `exteriorPower.map (q+1) jetOfPDDeRham : ⋀^{q+1}(M₀) →ₗ[B] ⋀^{q+1}(PDJet 0)`
3. `pdJetWedgeLM q : ⋀^{q+1}(PDJet 0) →ₗ[B] PDJet q` — alternating jet wedge
4. `.der : PDJet q → PDOmega (q+2)` — A-linear second-component projection

The composition gives `d : PDOmega (q+1) → PDOmega (q+2)`. -/

/-- The PD condition for `pdJetDeriv`: for `b ∈ I` and `n ≥ 0`,
`pdJetDeriv(γₙ₊₁(b)) = γₙ(b) • pdJetDeriv(b)` in the twisted B-action.

Val component: follows from `universalPDDerivation_pd`.
Der component: `pdDSWedge 0 (γₙ(b)) v = pdWedgeLeft 0 (universalPDDerivation (γₙ(b))) v`.
For `n = 0`: `universalPDDerivation 1 = 0`, so vanishes.
For `n ≥ 1`: `universalPDDerivation (γₙ(b)) = γₙ₋₁(b) • uPD b`,
so `pdWedgeLeft0 (γₙ₋₁(b) • uPD b) v = γₙ₋₁(b) • (uPD b ∧ uPD b) = 0`
since `a ∧ a = 0` in exterior powers. -/
private theorem pdJetDeriv_pd (b : I) (n : ℕ) :
    PDJet.pdJetDeriv A B γ (γ.gamma (n + 1) b : B) =
      (γ.gamma n b : B) • PDJet.pdJetDeriv A B γ (b : B) := by
  refine PDJet.ext ?_ ?_
  · -- val component: universalPDDerivation_pd
    show ιMulti B 1 (fun _ => universalPDDerivation A γ (γ.gamma (n + 1) b : B)) =
      (γ.gamma n b : B) • ιMulti B 1 (fun _ => universalPDDerivation A γ (b : B))
    have key : (fun _ : Fin 1 => universalPDDerivation A γ (γ.gamma (n + 1) b : B)) =
      (γ.gamma n b : B) • (fun _ => universalPDDerivation A γ (b : B)) := by
      funext _; exact universalPDDerivation_pd A γ b n
    rw [key, ιMulti_one_smul]
  · -- der component: pdDSWedge vanishes because a ∧ a = 0
    show (0 : PDOmega A B γ 2) =
      (γ.gamma n b : B) • (0 : PDOmega A B γ 2) + pdDSWedge A B γ 0 (γ.gamma n b : B)
        (ιMulti B 1 (fun _ => universalPDDerivation A γ (b : B)))
    rw [smul_zero, zero_add]
    -- Goal: pdDSWedge A B γ 0 (γ.gamma n b) (ιMulti B 1 (fun _ => uPD b)) = 0
    cases n with
    | zero =>
      -- n = 0: γ₀(b) = 1, so uPD(1) = 0, pdWedgeLeft 0 0 v = 0
      rw [pdDSWedge_apply, γ.gamma_zero, universalPDDerivation_one_eq_zero,
        pdWedgeLeft_zero_left]
    | succ m =>
      -- n = m+1: uPD(γₘ₊₁(b)) = γₘ(b) • uPD(b)
      rw [pdDSWedge_apply, universalPDDerivation_pd A γ b m,
        pdWedgeLeft_smul_left, pdWedgeLeft_ιMulti]
      -- Goal: γₘ(b) • ιMulti B 2 (Fin.cons (uPD b) (fun _ => uPD b)) = 0
      suffices h : (ιMulti B 2 (Fin.cons (universalPDDerivation A γ (b : B))
            (fun _ => universalPDDerivation A γ (b : B))) : PDOmega A B γ 2) = 0 by
        rw [h, smul_zero]
      -- The function sends both 0 and 1 to the same value, so ιMulti = 0
      -- Prove: Fin.cons a (fun _ => a) = fun _ => a, then ιMulti of const = 0
      have key : (Fin.cons (universalPDDerivation A γ (b : B))
          (fun _ => universalPDDerivation A γ (b : B))) =
        (fun _ => universalPDDerivation A γ (b : B) : Fin 2 → PDDifferential A γ) := by
        funext i; fin_cases i <;> rfl
      rw [key]
      exact (ιMulti B 2).map_eq_zero_of_eq
        (fun (_ : Fin 2) => universalPDDerivation A γ (b : B)) rfl Fin.zero_ne_one

/-- The B-linear jet lift of a PD-1-form into PDJet 0.

From `pdJetDeriv` via the universal property of Kähler differentials
(the PD quotient is handled by the fact that `pdJetDeriv` factors through
the PD relation ideal). -/
noncomputable def jetOfPDDeRham : PDDifferential A γ →ₗ[B] PDJet A B γ 0 :=
  PDDerivation.toLinearMap A γ (PDJet A B γ 0)
    ⟨PDJet.pdJetDeriv A B γ, pdJetDeriv_pd A B γ⟩

/-- `jetOfPDDeRham` maps the exact PD-differential `uPD(g)` to the exact jet
`⟨uPD(g), 0⟩` (the val-component is the length-1 monomial `ιMulti B 1 uPD(g)`). -/
theorem jetOfPDDeRham_D (g : B) :
    jetOfPDDeRham A B γ (universalPDDerivation A γ g) =
      (⟨ιMulti B 1 (fun _ => universalPDDerivation A γ g), 0⟩ : PDJet A B γ 0) := by
  dsimp [jetOfPDDeRham]
  rw [PDDerivation.toLinearMap_apply]
  rfl

/-- Wedge a 2-form against an n-form via the exterior algebra product. -/
noncomputable def pdWedgeLeftTwoForm : ∀ (n : ℕ),
    PDOmega A B γ 2 → PDOmega A B γ n → PDOmega A B γ (n + 2)
  | 0, β, s => (Nat.zero_add 2).symm ▸ (s • β)
  | n + 1, β, ω =>
    let raw := (β : ExteriorAlgebra B (PDDifferential A γ)) *
               (ω : ExteriorAlgebra B (PDDifferential A γ))
    have hmem : raw ∈ ⋀[B]^(2 + (n + 1)) (PDDifferential A γ) :=
      SetLike.mul_mem_graded β.property ω.property
    ⟨raw, (Nat.add_comm 2 (n + 1)) ▸ hmem⟩

/-- Value of the jet wedge: `val₀ ∧ ⋯ ∧ val_q` where `val_i = oneEquiv(v_i.val)`. -/
noncomputable def pdJetWedgeVal (q : ℕ)
    (v : Fin (q + 1) → PDJet A B γ 0) : PDOmega A B γ (q + 1) :=
  ιMulti B (q + 1) fun i => oneEquiv B (PDDifferential A γ) (v i).val

/-- Bridge between `ιMulti B n` (which gives `↥(⋀[B]^n ...)`) and `PDOmega A B γ n`. -/
noncomputable def pdIotaMultiOmega (n : ℕ) (v : Fin n → PDDifferential A γ) : PDOmega A B γ n :=
  match n with
  | 0 => exteriorPower.zeroEquiv B (PDDifferential A γ) (ιMulti B 0 v)
  | n + 1 => ιMulti B (n + 1) v

/-- Derivative of the jet wedge: `Σᵢ (-1)^i der_i ∧ (other vals)`. -/
noncomputable def pdJetWedgeDer (q : ℕ)
    (v : Fin (q + 1) → PDJet A B γ 0) : PDOmega A B γ (q + 2) :=
  ∑ i : Fin (q + 1),
    ((-1 : B) ^ (i : ℕ)) •
      pdWedgeLeftTwoForm A B γ q (v i).der
        (pdIotaMultiOmega A B γ q fun j =>
          oneEquiv B (PDDifferential A γ)
            (i.removeNth (fun k => (v k).val) j))

/-- Combined jet-wedge on vectors. -/
noncomputable def pdJetWedgeOnVectors (q : ℕ)
    (v : Fin (q + 1) → PDJet A B γ 0) : PDJet A B γ q where
  val := pdJetWedgeVal A B γ q v
  der := pdJetWedgeDer A B γ q v

/-! ### Linearity lemmas for pdWedgeLeftTwoForm -/

@[simp] theorem pdWedgeLeftTwoForm_zero_left (q : ℕ) (ω : PDOmega A B γ q) :
    pdWedgeLeftTwoForm A B γ q (0 : PDOmega A B γ 2) ω = 0 := by
  match q with
  | 0 => simp [pdWedgeLeftTwoForm]
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm])

theorem pdWedgeLeftTwoForm_add_left (q : ℕ) (a b : PDOmega A B γ 2)
    (ω : PDOmega A B γ q) :
    pdWedgeLeftTwoForm A B γ q (a + b) ω =
      pdWedgeLeftTwoForm A B γ q a ω + pdWedgeLeftTwoForm A B γ q b ω := by
  match q with
  | 0 => simp [pdWedgeLeftTwoForm, smul_add]
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm, add_mul])

theorem pdWedgeLeftTwoForm_smul_left (q : ℕ) (c : B) (a : PDOmega A B γ 2)
    (ω : PDOmega A B γ q) :
    pdWedgeLeftTwoForm A B γ q (c • a) ω =
      c • pdWedgeLeftTwoForm A B γ q a ω := by
  match q with
  | 0 => show ω • c • a = c • (ω • a); exact (smul_comm c ω a).symm
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm])

@[simp] theorem pdWedgeLeftTwoForm_zero_right (q : ℕ)
    (β : PDOmega A B γ 2) :
    pdWedgeLeftTwoForm A B γ q β (0 : PDOmega A B γ q) = 0 := by
  match q with
  | 0 => simp [pdWedgeLeftTwoForm]
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm])

theorem pdWedgeLeftTwoForm_add_right (q : ℕ) (β : PDOmega A B γ 2)
    (v w : PDOmega A B γ q) :
    pdWedgeLeftTwoForm A B γ q β (v + w) =
      pdWedgeLeftTwoForm A B γ q β v + pdWedgeLeftTwoForm A B γ q β w := by
  match q with
  | 0 => show (v + w) • β = v • β + w • β; exact add_smul v w β
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm, mul_add])

theorem pdWedgeLeftTwoForm_smul_right (q : ℕ) (β : PDOmega A B γ 2)
    (c : B) (ω : PDOmega A B γ q) :
    pdWedgeLeftTwoForm A B γ q β (c • ω) =
      c • pdWedgeLeftTwoForm A B γ q β ω := by
  match q with
  | 0 => show (c * ω) • β = c • ω • β; exact mul_smul c ω β
  | q + 1 => exact Subtype.ext (by simp [pdWedgeLeftTwoForm])

/-- Left-wedge by a fixed 2-form, as a `B`-linear map. -/
noncomputable def pdWedgeLeftTwoFormLM (q : ℕ) (β : PDOmega A B γ 2) :
    PDOmega A B γ q →ₗ[B] PDOmega A B γ (q + 2) where
  toFun := pdWedgeLeftTwoForm A B γ q β
  map_add' := pdWedgeLeftTwoForm_add_right A B γ q β
  map_smul' t ω := by simp only [RingHom.id_apply, pdWedgeLeftTwoForm_smul_right]

/-! ### pdIotaMultiOmega lemmas -/

theorem pdIotaMultiOmega_succ (q : ℕ) (v : Fin (q + 1) → PDDifferential A γ) :
    pdIotaMultiOmega A B γ (q + 1) v = ιMulti B (q + 1) v := rfl

theorem pdIotaMultiOmega_update_add' {n : ℕ} [DecidableEq (Fin n)]
    (u : Fin n → PDDifferential A γ)
    (i : Fin n) (a b : PDDifferential A γ) :
    pdIotaMultiOmega A B γ n (Function.update u i (a + b)) =
      pdIotaMultiOmega A B γ n (Function.update u i a) +
        pdIotaMultiOmega A B γ n (Function.update u i b) := by
  rcases n with _ | n
  · exact Fin.elim0 i
  · simp only [pdIotaMultiOmega_succ, AlternatingMap.map_update_add]

theorem pdIotaMultiOmega_update_smul' {n : ℕ} [DecidableEq (Fin n)]
    (u : Fin n → PDDifferential A γ)
    (i : Fin n) (c : B) (a : PDDifferential A γ) :
    pdIotaMultiOmega A B γ n (Function.update u i (c • a)) =
      c • pdIotaMultiOmega A B γ n (Function.update u i a) := by
  rcases n with _ | n
  · exact Fin.elim0 i
  · simp only [pdIotaMultiOmega_succ, AlternatingMap.map_update_smul]

theorem pdIotaMultiOmega_update_add_succ (q : ℕ) [DecidableEq (Fin (q + 1))]
    (u : Fin (q + 1) → PDDifferential A γ)
    (i : Fin (q + 1)) (a b : PDDifferential A γ) :
    pdIotaMultiOmega A B γ (q + 1) (Function.update u i (a + b)) =
      pdIotaMultiOmega A B γ (q + 1) (Function.update u i a) +
        pdIotaMultiOmega A B γ (q + 1) (Function.update u i b) := by
  simp only [pdIotaMultiOmega_succ, AlternatingMap.map_update_add]

theorem pdIotaMultiOmega_update_smul_succ (q : ℕ) [DecidableEq (Fin (q + 1))]
    (u : Fin (q + 1) → PDDifferential A γ)
    (i : Fin (q + 1)) (c : B) (a : PDDifferential A γ) :
    pdIotaMultiOmega A B γ (q + 1) (Function.update u i (c • a)) =
      c • pdIotaMultiOmega A B γ (q + 1) (Function.update u i a) := by
  simp only [pdIotaMultiOmega_succ, AlternatingMap.map_update_smul]

/-! ### removeNth helper -/

theorem removeNth_update_succAbove (q : ℕ) [DecidableEq (Fin (q + 1))]
    [DecidableEq (Fin q)]
    (v : Fin (q + 1) → PDJet A B γ 0)
    (i : Fin (q + 1)) (z : Fin q) (w : PDJet A B γ 0) :
    (fun j => oneEquiv B (PDDifferential A γ)
        (i.removeNth (fun k => (Function.update v (i.succAbove z) w k).val) j)) =
      Function.update
        (fun j => oneEquiv B (PDDifferential A γ) (i.removeNth (fun k => (v k).val) j)) z
        (oneEquiv B (PDDifferential A γ) w.val) := by
  funext j
  simp only [Fin.removeNth]
  by_cases hj : j = z
  · subst hj; simp [Function.update_self]
  · have hne : i.succAbove j ≠ i.succAbove z := (Fin.succAbove_right_injective).ne hj
    simp [Function.update_of_ne hj, Function.update_of_ne hne]

/-! ### pdJetWedgeVal update lemmas -/

private theorem pdJetWedgeVal_update_add (q : ℕ) (v : Fin (q + 1) → PDJet A B γ 0)
    (i : Fin (q + 1)) (x y : PDJet A B γ 0) :
    pdJetWedgeVal A B γ q (Function.update v i (x + y)) =
      pdJetWedgeVal A B γ q (Function.update v i x) +
        pdJetWedgeVal A B γ q (Function.update v i y) := by
  dsimp [pdJetWedgeVal]
  have hvals :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i (x + y) k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i
          (oneEquiv B (PDDifferential A γ) x.val + oneEquiv B (PDDifferential A γ) y.val) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self, PDJet.add_val, map_add]
    · simp only [Function.update_of_ne hk]
  have hx :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i x k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i
          (oneEquiv B (PDDifferential A γ) x.val) := by
    funext k; by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  have hy :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i y k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i
          (oneEquiv B (PDDifferential A γ) y.val) := by
    funext k; by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  rw [hvals, hx, hy, AlternatingMap.map_update_add]

private theorem pdJetWedgeVal_update_smul (q : ℕ) [DecidableEq (Fin (q + 1))]
    (v : Fin (q + 1) → PDJet A B γ 0)
    (i : Fin (q + 1)) (c : B) (x : PDJet A B γ 0) :
    pdJetWedgeVal A B γ q (Function.update v i (c • x)) =
      c • pdJetWedgeVal A B γ q (Function.update v i x) := by
  dsimp [pdJetWedgeVal]
  have h :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i (c • x) k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i
          (c • oneEquiv B (PDDifferential A γ) x.val) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, PDJet.smul_val, map_smul]
    · simp [Function.update_of_ne hk]
  have hx :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i x k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i
          (oneEquiv B (PDDifferential A γ) x.val) := by
    funext k; by_cases hk : k = i <;> simp [hk, Function.update_self, Function.update_of_ne]
  rw [h, hx, AlternatingMap.map_update_smul]

/-! ### pdJetWedgeDer update lemmas -/

private theorem pdJetWedgeDer_update_add (q : ℕ)
    [DecidableEq (Fin (q + 1))] [DecidableEq (Fin q)]
    (v : Fin (q + 1) → PDJet A B γ 0)
    (i₀ : Fin (q + 1)) (x y : PDJet A B γ 0) :
    pdJetWedgeDer A B γ q (Function.update v i₀ (x + y)) =
      pdJetWedgeDer A B γ q (Function.update v i₀ x) +
        pdJetWedgeDer A B γ q (Function.update v i₀ y) := by
  dsimp [pdJetWedgeDer]
  simp_rw [← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hi : i = i₀
  · subst hi
    have hrem (w : PDJet A B γ 0) :
        (fun j => oneEquiv B (PDDifferential A γ)
            (i.removeNth (fun k => (Function.update v i w k).val) j)) =
          (fun j => oneEquiv B (PDDifferential A γ) (i.removeNth (fun k => (v k).val) j)) := by
      funext j; simp [Fin.removeNth]
    simp only [Function.update_self, PDJet.add_der, hrem]
    exact pdWedgeLeftTwoForm_add_left A B γ q x.der y.der _
  · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    simp only [Function.update_of_ne hi, removeNth_update_succAbove, PDJet.add_val, map_add]
    rw [pdIotaMultiOmega_update_add', pdWedgeLeftTwoForm_add_right]

private theorem pdJetWedgeDer_update_smul (q : ℕ)
    [DecidableEq (Fin (q + 1))] [DecidableEq (Fin q)]
    (v : Fin (q + 1) → PDJet A B γ 0)
    (i₀ : Fin (q + 1)) (c : B) (x : PDJet A B γ 0) :
    pdJetWedgeDer A B γ q (Function.update v i₀ (c • x)) =
      c • pdJetWedgeDer A B γ q (Function.update v i₀ x) +
        ((-1 : B) ^ (i₀ : ℕ)) •
          pdWedgeLeftTwoForm A B γ q (pdDSWedge A B γ 0 c x.val)
            (pdIotaMultiOmega A B γ q fun j =>
              oneEquiv B (PDDifferential A γ)
                (i₀.removeNth (fun k => (v k).val) j)) := by
  have hrem0 (w : PDJet A B γ 0) :
      (fun j => oneEquiv B (PDDifferential A γ)
          (i₀.removeNth (fun k => (Function.update v i₀ w k).val) j)) =
        (fun j => oneEquiv B (PDDifferential A γ) (i₀.removeNth (fun k => (v k).val) j)) := by
    funext j; simp [Fin.removeNth]
  let term (w : PDJet A B γ 0) (i : Fin (q + 1)) : PDOmega A B γ (q + 2) :=
    ((-1 : B) ^ (i : ℕ)) •
      pdWedgeLeftTwoForm A B γ q (Function.update v i₀ w i).der
        (pdIotaMultiOmega A B γ q fun j =>
          oneEquiv B (PDDifferential A γ)
            (i.removeNth (fun k => (Function.update v i₀ w k).val) j))
  have hterm (i : Fin (q + 1)) :
      term (c • x) i =
        c • term x i +
          if i = i₀ then
            ((-1 : B) ^ (i₀ : ℕ)) •
              pdWedgeLeftTwoForm A B γ q (pdDSWedge A B γ 0 c x.val)
                (pdIotaMultiOmega A B γ q fun j =>
                  oneEquiv B (PDDifferential A γ)
                    (i₀.removeNth (fun k => (v k).val) j))
          else 0 := by
    by_cases hi : i = i₀
    · subst hi
      simp only [term, Function.update_self, PDJet.smul_der, hrem0, ↓reduceIte]
      rw [pdWedgeLeftTwoForm_add_left, pdWedgeLeftTwoForm_smul_left, smul_add, smul_comm c]
    · simp only [term, hi, ↓reduceIte, add_zero]
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      rw [removeNth_update_succAbove, removeNth_update_succAbove]
      simp only [Function.update_of_ne hi, PDJet.smul_val, map_smul]
      rw [pdIotaMultiOmega_update_smul', pdWedgeLeftTwoForm_smul_right, smul_comm]
  dsimp only [pdJetWedgeDer]
  change ∑ i, term (c • x) i =
      c • ∑ i, term x i +
        ((-1 : B) ^ (i₀ : ℕ)) •
          pdWedgeLeftTwoForm A B γ q (pdDSWedge A B γ 0 c x.val)
            (pdIotaMultiOmega A B γ q fun j =>
              oneEquiv B (PDDifferential A γ)
                (i₀.removeNth (fun k => (v k).val) j))
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

/-! ### pdWedgeLeftTwoForm_ιMulti (product identity) -/

theorem pdWedgeLeftTwoForm_ιMulti (q : ℕ) (a b : PDDifferential A γ)
    (v : Fin q → PDDifferential A γ) :
    pdWedgeLeftTwoForm A B γ q
        (ιMulti B 2 (Fin.cons a fun _ => b)) (pdIotaMultiOmega A B γ q v) =
      ιMulti B (q + 2) (Fin.cons a (Fin.cons b v)) := by
  match q with
  | 0 =>
    simp only [pdIotaMultiOmega, pdWedgeLeftTwoForm, one_smul, zeroEquiv_ιMulti]
    congr 1
    funext i
    fin_cases i <;> rfl
  | q + 1 =>
    apply Subtype.ext
    change
        (ιMulti B 2 (Fin.cons a fun _ => b) : ExteriorAlgebra B (PDDifferential A γ)) *
          (ιMulti B (q + 1) v : ExteriorAlgebra B (PDDifferential A γ)) =
        (ιMulti B (q + 1 + 2) (Fin.cons a (Fin.cons b v)) : ExteriorAlgebra B (PDDifferential A γ))
    simp only [exteriorPower.ιMulti_apply_coe]
    have htail_ab : Matrix.vecTail (Fin.cons a fun _ : Fin 1 => b) = fun _ : Fin 1 => b := rfl
    have htail_a : Matrix.vecTail (Fin.cons a (Fin.cons b v)) = Fin.cons b v := rfl
    have htail_b : Matrix.vecTail (Fin.cons b v) = v := rfl
    rw [ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons a fun _ => b), htail_ab,
      ExteriorAlgebra.ιMulti_succ_apply (v := fun _ : Fin 1 => b),
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, Fin.cons_zero,
      ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons a (Fin.cons b v)), htail_a,
      Fin.cons_zero,
      ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons b v), htail_b, Fin.cons_zero,
      mul_assoc]

/-! ### pdJetWedgeOnVectors exact jets (for d²=0) -/

private theorem pdJetWedgeOnVectors_exact_val (q : ℕ) (g : Fin (q + 1) → B) :
    (pdJetWedgeOnVectors A B γ q fun i =>
        (⟨ιMulti B 1 (fun _ => universalPDDerivation A γ (g i)), 0⟩ : PDJet A B γ 0)).val =
      ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i) := by
  dsimp [pdJetWedgeOnVectors, pdJetWedgeVal]
  congr 1
  funext i
  show oneEquiv B (PDDifferential A γ) (ιMulti B 1 (fun _ => universalPDDerivation A γ (g i))) = universalPDDerivation A γ (g i)
  exact oneEquiv_ιMulti _

private theorem pdJetWedgeOnVectors_exact_der (q : ℕ) (g : Fin (q + 1) → B) :
    (pdJetWedgeOnVectors A B γ q fun i =>
        (⟨ιMulti B 1 (fun _ => universalPDDerivation A γ (g i)), 0⟩ : PDJet A B γ 0)).der = 0 := by
  dsimp [pdJetWedgeOnVectors, pdJetWedgeDer]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [pdWedgeLeftTwoForm_zero_left]

/-! ### derivScalarWedge identity -/

/-- `oneEquiv.symm` recovers the length-1 exterior monomial (a 1-vector from `PDOmega 1`). -/
private theorem oneEquiv_symm_eq_ιMulti (a : PDDifferential A γ) :
    (oneEquiv B (PDDifferential A γ)).symm a = ιMulti B 1 (fun _ => a) := by
  apply (oneEquiv B (PDDifferential A γ)).injective
  simp [oneEquiv_ιMulti]

/-- The Leibniz defect from the twisted B-action on the jet wedge, at generator level:
wedging `uPD(s)` with a monomial whose `i`-th vector is `a` equals `(-1)^i` times the
2-form wedge of `a` with the `i`-th slot removed. -/
private theorem derivScalarWedge_ιMulti_update (q : ℕ) [DecidableEq (Fin (q + 1))]
    (s : B) (u : Fin (q + 1) → PDDifferential A γ) (i : Fin (q + 1)) (a : PDDifferential A γ) :
    pdDSWedge A B γ q s (pdIotaMultiOmega A B γ (q + 1) (Function.update u i a)) =
      ((-1 : B) ^ (i : ℕ)) •
        pdWedgeLeftTwoForm A B γ q (pdDSWedge A B γ 0 s ((oneEquiv B (PDDifferential A γ)).symm a))
          (pdIotaMultiOmega A B γ q (i.removeNth u)) := by
  have h2 : pdDSWedge A B γ 0 s ((oneEquiv B (PDDifferential A γ)).symm a) =
      ιMulti B 2 (Fin.cons (universalPDDerivation A γ s) fun _ => a) := by
    rw [oneEquiv_symm_eq_ιMulti]
    simp only [pdDSWedge_apply]
    exact pdWedgeLeft_ιMulti A B γ 0 (universalPDDerivation A γ s) (fun _ => a)
  have hupd : Function.update u i a = i.insertNth a (i.removeNth u) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      simp
  have hsign :
      (-1 : ℤ) ^ (i : ℕ) • ιMulti B (q + 1) (Matrix.vecCons a (i.removeNth u)) =
        ((-1 : B) ^ (i : ℕ)) • ιMulti B (q + 1) (Matrix.vecCons a (i.removeNth u)) := by
    first
    | rfl
    | rw [← Int.cast_smul_eq_zsmul (R := B), Int.cast_pow, Int.cast_neg, Int.cast_one]
  -- unfold `pdIotaMultiOmega (q+1)` to `ιMulti (q+1)` on the LHS, then use
  -- `i.insertNth = update` and `AlternatingMap.map_insertNth` to move `a` to the front
  -- with a `(-1)^i` sign.
  rw [pdIotaMultiOmega_succ, hupd, AlternatingMap.map_insertNth (ιMulti B (q + 1)) i a (i.removeNth u)]
  rw [hsign, pdDSWedge_smul_form]
  rw [show Matrix.vecCons a (i.removeNth u) = Fin.cons a (i.removeNth u) from rfl]
  rw [h2]
  rw [pdDSWedge_apply, pdWedgeLeft_ιMulti]
  congr 1
  exact (pdWedgeLeftTwoForm_ιMulti A B γ q (universalPDDerivation A γ s) a (i.removeNth u)).symm

/-- The Leibniz defect from the twisted B-action on the jet wedge: wedging `uPD(c)` with the
    jet-val of the updated function equals `(-1)^{i₀}` times the 2-form wedge of the removed tail.
    Follows from anticommutativity of ιMulti (moving `x.val` past `i₀` other val-components). -/
private theorem derivScalarWedge (q : ℕ) [DecidableEq (Fin (q + 1))] [DecidableEq (Fin q)]
    (v : Fin (q + 1) → PDJet A B γ 0)
    (i₀ : Fin (q + 1)) (c : B) (x : PDJet A B γ 0) :
    pdDSWedge A B γ q c (pdJetWedgeVal A B γ q (Function.update v i₀ x)) =
      ((-1 : B) ^ (i₀ : ℕ)) •
        pdWedgeLeftTwoForm A B γ q (pdDSWedge A B γ 0 c x.val)
          (pdIotaMultiOmega A B γ q fun j =>
            oneEquiv B (PDDifferential A γ)
              (i₀.removeNth (fun k => (v k).val) j)) := by
  dsimp only [pdJetWedgeVal]
  have hvals :
      (fun k => oneEquiv B (PDDifferential A γ) (Function.update v i₀ x k).val) =
        Function.update (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i₀
          (oneEquiv B (PDDifferential A γ) x.val) := by
    funext k
    by_cases hk : k = i₀ <;> simp [hk, Function.update_self, Function.update_of_ne]
  rw [hvals]
  have h :=
    derivScalarWedge_ιMulti_update (A := A) (B := B) (γ := γ) q c
      (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i₀ (oneEquiv B (PDDifferential A γ) x.val)
  convert h <;> first | rw [LinearEquiv.symm_apply_apply] | rfl

/-! ### Alternating map and linear map -/

set_option maxHeartbeats 0 in
noncomputable def pdJetWedgeAlternating (q : ℕ) :
    PDJet A B γ 0 [⋀^Fin (q + 1)]→ₗ[B] PDJet A B γ q where
  toFun := pdJetWedgeOnVectors A B γ q
  map_update_add' v i x y := by
    refine PDJet.ext ?_ ?_
    · dsimp [pdJetWedgeOnVectors]
      convert pdJetWedgeVal_update_add A B γ q v i x y
    · dsimp [pdJetWedgeOnVectors]
      convert pdJetWedgeDer_update_add A B γ q v i x y
  map_update_smul' v i c x := by
    refine PDJet.ext ?_ ?_
    · dsimp [pdJetWedgeOnVectors]
      convert pdJetWedgeVal_update_smul A B γ q v i c x
    · show (pdJetWedgeOnVectors A B γ q (Function.update v i (c • x))).der =
          (c • pdJetWedgeOnVectors A B γ q (Function.update v i x)).der
      unfold pdJetWedgeOnVectors
      simp only [PDJet.smul_der]
      rw [pdJetWedgeDer_update_smul, derivScalarWedge]
  map_eq_zero_of_eq' v i j hv hij := by
    refine PDJet.ext ?_ ?_
    · dsimp [pdJetWedgeOnVectors, pdJetWedgeVal]
      have hval : (v i).val = (v j).val := congrArg PDJet.val hv
      have h : (fun k => oneEquiv B (PDDifferential A γ) (v k).val) i =
          (fun k => oneEquiv B (PDDifferential A γ) (v k).val) j := by simp [hval]
      exact (ιMulti B (q + 1)).map_eq_zero_of_eq _ h hij
    · dsimp [pdJetWedgeOnVectors, pdJetWedgeDer]
      match q with
      | 0 => fin_cases i; fin_cases j; exact (hij rfl).elim
      | q + 1 =>
        let vals : Fin (q + 2) → PDDifferential A γ :=
          fun k => oneEquiv B (PDDifferential A γ) (v k).val
        have hvals : vals i = vals j := by simp [vals, congrArg PDJet.val hv]
        have hder : (v i).der = (v j).der := congrArg PDJet.der hv
        let f : PDDifferential A γ [⋀^Fin (q + 1)]→ₗ[B] PDOmega A B γ (q + 3) :=
          (pdWedgeLeftTwoFormLM A B γ (q + 1) (v i).der).compAlternatingMap
            (ιMulti B (q + 1))
        have hpair : ((-1 : B) ^ (i : ℕ)) • f (i.removeNth vals) +
            ((-1 : B) ^ (j : ℕ)) • f (j.removeNth vals) = 0 := by
          have h :=
            AlternatingMap.neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq
              (R := B) (f := f) (v := vals) hvals hij
          convert h using 2
          · first | rfl |
            rw [← Int.cast_smul_eq_zsmul (R := B), Int.cast_pow, Int.cast_neg, Int.cast_one]
          · first | rfl |
            rw [← Int.cast_smul_eq_zsmul (R := B), Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hother (k : Fin (q + 2)) (hki : k ≠ i) (hkj : k ≠ j) :
            ((-1 : B) ^ (k : ℕ)) •
                pdWedgeLeftTwoForm A B γ (q + 1) (v k).der
                  (pdIotaMultiOmega A B γ (q + 1) (k.removeNth vals)) = 0 := by
          obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hki)
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hkj)
          have hij' : i' ≠ j' := by
            intro heq; exact hij (by rw [← hi', ← hj', heq])
          have hι : pdIotaMultiOmega A B γ (q + 1) (k.removeNth vals) = 0 := by
            simp only [pdIotaMultiOmega_succ]
            refine (ιMulti B (q + 1)).map_eq_zero_of_eq (k.removeNth vals) ?_ hij'
            simp only [Fin.removeNth, hi', hj', hvals]
          rw [hι, pdWedgeLeftTwoForm_zero_right, smul_zero]
        have hf (k : Fin (q + 2)) :
            f (k.removeNth vals) =
              pdWedgeLeftTwoForm A B γ (q + 1) (v i).der
                (ιMulti B (q + 1) (k.removeNth vals)) :=
          LinearMap.compAlternatingMap_apply _ _ _
        have hsum :
            (∑ k : Fin (q + 2),
                ((-1 : B) ^ (k : ℕ)) •
                  pdWedgeLeftTwoForm A B γ (q + 1) (v k).der
                    (pdIotaMultiOmega A B γ (q + 1) (k.removeNth vals))) =
              ((-1 : B) ^ (i : ℕ)) • f (i.removeNth vals) +
                ((-1 : B) ^ (j : ℕ)) • f (j.removeNth vals) := by
          refine (Fintype.sum_eq_add i j hij fun k ⟨hki, hkj⟩ => hother k hki hkj).trans ?_
          simp only [pdIotaMultiOmega_succ, hf, ← hder]
        have hder_eq :
            (∑ k : Fin (q + 2),
                ((-1 : B) ^ (k : ℕ)) •
                  pdWedgeLeftTwoForm A B γ (q + 1) (v k).der
                    (pdIotaMultiOmega A B γ (q + 1) fun t =>
                      oneEquiv B (PDDifferential A γ)
                        (k.removeNth (fun u => (v u).val) t))) =
              ∑ k : Fin (q + 2),
                ((-1 : B) ^ (k : ℕ)) •
                  pdWedgeLeftTwoForm A B γ (q + 1) (v k).der
                    (pdIotaMultiOmega A B γ (q + 1) (k.removeNth vals)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 2
        exact hder_eq.trans <| hsum.trans hpair

/-- Linear map `⋀^{q+1}(PDJet 0) →ₗ[B] PDJet q` from the alternating jet wedge. -/
noncomputable def pdJetWedgeLM (q : ℕ) :
    ↥(⋀[B]^(q + 1) (PDJet A B γ 0)) →ₗ[B] PDJet A B γ q :=
  alternatingMapLinearEquiv (pdJetWedgeAlternating A B γ q)

@[simp] theorem pdJetWedgeLM_ιMulti (q : ℕ) (v : Fin (q + 1) → PDJet A B γ 0) :
    pdJetWedgeLM A B γ q (ιMulti B (q + 1) v) = pdJetWedgeOnVectors A B γ q v :=
  alternatingMapLinearEquiv_apply_ιMulti _ _

/-! ### The jet-lift identity (`val ∘ jetWedge ∘ exteriorPower.map jetOfPDDeRham = id`) -/

/-- The `val` projection of `PDJet` is `B`-linear (the twisted `B`-action only
affects the `der` component, so `(b • x).val = b • x.val`). -/
noncomputable def pdJetValLM (q : ℕ) : PDJet A B γ q →ₗ[B] PDOmega A B γ (q + 1) where
  toFun := fun x => x.val
  map_add' := by intro x y; rfl
  map_smul' := by intro b x; rfl

/-- The `der` projection of `PDJet` is `A`-linear: the twisted action defect
`pdDSWedge (algebraMap r) x.val` vanishes on constants, so `(r • x).der = r • x.der`. -/
noncomputable def pdJetDerLM (q : ℕ) : PDJet A B γ q →ₗ[A] PDOmega A B γ (q + 2) where
  toFun := fun x => x.der
  map_add' := by intro x y; rfl
  map_smul' := by
    intro r x
    change (algebraMap A B r • x : PDJet A B γ q).der = r • x.der
    rw [PDJet.smul_der]
    rw [show pdDSWedge A B γ q (algebraMap A B r) x.val = 0 by
      rw [pdDSWedge_apply, universalPDDerivation_algebraMap]
      exact pdWedgeLeft_zero_left A B γ q x.val]
    rw [add_zero, smul_A_eq_algebraMap]

/-- The image of the universal PD-derivation spans `PDDifferential A γ` as a `B`-module
(restated here since `PDDPresentation.universalPDDerivation_span` is not in the build graph). -/
lemma span_universalPDDerivation :
    Submodule.span B (Set.range (universalPDDerivation A γ)) = ⊤ := by
  let q : Ω[B⁄A] →ₗ[B] PDDifferential A γ := Submodule.mkQ (pdRelation A γ)
  have hrange : Set.range (universalPDDerivation A γ) =
      q '' Set.range (KaehlerDifferential.D A B) := by
    ext ω
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨KaehlerDifferential.D A B b, ⟨b, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
  rw [hrange]
  rw [← Submodule.map_span]
  rw [KaehlerDifferential.span_range_derivation]
  rw [Submodule.map_top]
  rw [Submodule.range_mkQ]

/-- Exact-jets-of-PD-differentials span `PDOmega (q + 1)` as a `B`-module:
`{ιMulti (q+1) (fun i => uPD (g i)) : g : Fin (q+1) → B}`. -/
lemma span_pdOmega_exact_eq_top (q : ℕ) :
    Submodule.span B
      (Set.range fun g : Fin (q + 1) → B =>
        (ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i) : PDOmega A B γ (q + 1))) = ⊤ := by
  classical
  -- `h : span B (ιMulti B (q+1) '' {a | range a ⊆ range uPD}) = ⊤`.  The set of clean exact
  -- wedges generates the same submodule as `ιMulti (q+1) '' {a | range a ⊆ range uPD}`;
  -- switching the order of these spans gives us `⊤`.
  let S : Set (PDOmega A B γ (q + 1)) :=
    Set.range fun g : Fin (q + 1) → B =>
      (ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i) : PDOmega A B γ (q + 1))
  have h :=
    ιMulti_span_of_span (R := B) (M := PDDifferential A γ) (n := q + 1)
      (span_universalPDDerivation A B γ)
  apply le_antisymm
  · -- `span S ⊆ span (ιMulti '' {a | range a ⊆ range uPD}) ⊆ ⊤`
    refine (Submodule.span_mono ?_).trans (le_of_eq h)
    rintro _ ⟨g, rfl⟩
    exact ⟨fun i => universalPDDerivation A γ (g i), by
      intro y hy
      obtain ⟨i, rfl⟩ := hy
      exact ⟨g i, rfl⟩, rfl⟩
  · -- `⊤ ≤ span S`: after rewriting `⊤` back to `span (ιMulti '' {a | range a ⊆ range uPD})`,
    -- it suffices that the `ιMulti`-image set lies inside `span S`.
    rw [← h]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨a, ha, rfl⟩
      choose g hg using fun i => (ha (Set.mem_range_self i))
      exact Submodule.subset_span ⟨g, by
        apply congrArg (ιMulti B (q + 1))
        funext i
        exact hg i⟩)

/-- The jet-lift map: `ω ↦ (pdJetWedgeLM q (exteriorPower.map (q+1) jetOfPDDeRham ω)).val`,
a `B`-linear endomorphism of `PDOmega (q + 1)` that recovers `ω` (proved below). -/
noncomputable def pdJetLiftLM (q : ℕ) : PDOmega A B γ (q + 1) →ₗ[B] PDOmega A B γ (q + 1) :=
  (pdJetValLM A B γ q).comp
    ((pdJetWedgeLM A B γ q).comp (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ)))

/-- The jet-lift identity: `val` of `jetWedge` of `exteriorPower.map jetOfPDDeRham` recovers
`ω`.  Reduce to the spanning set of exact wedges where it follows from
`jetOfPDDeRham (uPD (g i)) = ⟨ιMulti B 1 (fun _ => uPD (g i)), 0⟩` and `oneEquiv_ιMulti`. -/
theorem pdJetLiftLM_id (q : ℕ) : pdJetLiftLM A B γ q = 1 := by
  classical
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (span_pdOmega_exact_eq_top A B γ q)]
  rintro ⟨ω, hmem⟩
  simp only [Set.mem_range] at hmem
  obtain ⟨g, rfl⟩ := hmem
  dsimp [pdJetLiftLM, pdJetValLM]
  simp only [exteriorPower.map_apply_ιMulti,
    pdJetWedgeLM_ιMulti, pdJetWedgeOnVectors, pdJetWedgeVal, PDJet.mk_val]
  congr 1
  funext i
  simp [jetOfPDDeRham_D A B γ, oneEquiv_ιMulti]

/-- The exact wedge `uPD(g₀) ∧ ⋯ ∧ uPD(gₙ)`, regarded as an element of `PDOmega n`. -/
noncomputable def pdExactWedge : ∀ (n : ℕ), (Fin n → B) → PDOmega A B γ n
  | q + 1, g => ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i)
  | 0, _ => (0 : B)

/-- Exact wedges of PD-differentials, with a `B`-scalar, **A-span** `PDOmega (q + 1)`:
monomials `c • uPD(g₀) ∧ ⋯ ∧ uPD(gₐ)`.  The exact wedges `B`-span (from
`span_pdOmega_exact_eq_top`); the extra scalar-close argument (`A`-span is `B`-stable)
promotes this to an `A`-span. -/
lemma span_pdOmega_monomial_eq_top (q : ℕ) :
    Submodule.span A
      {ω : PDOmega A B γ (q + 1) |
        ∃ (c : B) (g : Fin (q + 1) → B), ω = c • pdExactWedge A B γ (q + 1) g} = ⊤ := by
  let gens : Set (PDOmega A B γ (q + 1)) :=
    {ω | ∃ (c : B) (g : Fin (q + 1) → B), ω = c • pdExactWedge A B γ (q + 1) g}
  -- Each `c • pdExactWedge g` is in `gens`, and gens is B-stable
  have gens_smul (t : B) {x : PDOmega A B γ (q + 1)} (hx : x ∈ gens) : t • x ∈ gens := by
    obtain ⟨c, g, rfl⟩ := hx
    exact ⟨t * c, g, by simp [pdExactWedge, mul_smul]⟩
  -- `Submodule.span A gens` is B-stable (key step for the extension)
  have span_B_stable (t : B) {x : PDOmega A B γ (q + 1)}
      (hx : x ∈ Submodule.span A gens) : t • x ∈ Submodule.span A gens := by
    refine Submodule.span_induction
      (p := fun (y : PDOmega A B γ (q + 1)) (_ : y ∈ Submodule.span A gens) =>
        t • y ∈ Submodule.span A gens)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span (gens_smul t hy)
    · simp [smul_zero]
    · intro u v _ _ hu hv; rw [smul_add]; exact add_mem hu hv
    · intro a y _ hy
      -- `t • (a • y) = a • (t • y)` via commutativity of B.
      -- The A-module structure is `r • m = algebraMap(r) •_B m`, so
      -- `t • (algebraMap(a) •_B y) = algebraMap(a) •_B (t •_B y)`.
      suffices h : t • (a • y) = a • (t • y) from h ▸ Submodule.smul_mem _ a hy
      show t • (algebraMap A B a • y) = algebraMap A B a • (t • y)
      exact smul_comm t (algebraMap A B a) y
  -- Each exact wedge lives in gens (with scalar c = 1)
  have pdExactWedge_in_gens : ∀ g : Fin (q + 1) → B,
      pdExactWedge A B γ (q + 1) g ∈ gens := by
    intro g
    exact ⟨1, g, by simp [pdExactWedge]⟩
  -- Main: the exact wedges B-span (by `span_pdOmega_exact_eq_top`),
  -- and gens is B-stable, so `Submodule.span A gens` contains the B-span of exact wedges.
  refine eq_top_iff.mpr ?_
  intro x _
  have hx : x ∈ Submodule.span B
      (Set.range fun g : Fin (q + 1) → B => pdExactWedge A B γ (q + 1) g) := by
    simp only [pdExactWedge]
    rw [span_pdOmega_exact_eq_top A B γ q]; trivial
  exact Submodule.span_induction
    (p := fun (y : PDOmega A B γ (q + 1)) (_ : y ∈ _) => y ∈ Submodule.span A gens)
    (fun y hy => by obtain ⟨g, rfl⟩ := hy; exact Submodule.subset_span (pdExactWedge_in_gens g))
    (zero_mem _)
    (fun u v _ _ hu hv => add_mem hu hv)
    (fun t y _ hy => span_B_stable t hy)
    hx

/-! ## The exterior derivative -/


/-- The exterior derivative of the PD de Rham complex.

Degree 0→1: the universal PD-derivation via `ιMulti`.
Degree q+1→q+2: the Leibniz extension via the jet-module construction:
  `PDOmega (q+1) --map jetOfPDDeRham→ ⋀^{q+1}(PDJet 0) --pdJetWedgeLM→ PDJet q --der→ PDOmega (q+2)`.

This is `A`-linear by construction (the `.der` projection kills the
`algebraMap` Leibniz defect). -/
noncomputable def pdDeRhamDifferential (γ : PDStructure I) :
    (q : ℕ) → PDOmega A B γ q → PDOmega A B γ (q + 1)
  | 0 => fun b => ιMulti B 1 (fun _ => universalPDDerivation A γ b)
  | q + 1 => fun ω =>
      (pdJetWedgeLM A B γ q
        (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) ω)).der

/-- The degree-0→1 differential is the universal PD-derivation. -/
theorem pdDeRhamDifferential_zero (b : B) :
    pdDeRhamDifferential A B γ 0 b =
      ιMulti B 1 (fun _ => universalPDDerivation A γ b) := rfl

/-- `d` vanishes on exact ιMulti monomials: for any `h : Fin (n+1) → B`,
    `d_{n+1}(ιMulti (n+1) (fun i => D_PD(h i))) = 0`. -/
theorem pdDeRhamDifferential_exact_iMulti (n : ℕ) (h : Fin (n + 1) → B) :
    pdDeRhamDifferential A B γ (n + 1)
      (ιMulti B (n + 1) (fun i => universalPDDerivation A γ (h i))) = 0 := by
  simp only [pdDeRhamDifferential]
  rw [exteriorPower.map_apply_ιMulti, pdJetWedgeLM_ιMulti]
  set_option maxHeartbeats 400000 in
  change (pdJetWedgeOnVectors A B γ n
      (fun i => jetOfPDDeRham A B γ (universalPDDerivation A γ (h i)))).der = 0
  simp only [jetOfPDDeRham_D]
  exact pdJetWedgeOnVectors_exact_der A B γ n h

/-- `Fin.cons` of `universalPDDerivation` commutes with pointwise application:
    `Fin.cons (uPD c) (uPD ∘ g) i = uPD ((Fin.cons c g) i)`. -/
private theorem Fin_cons_uPD_eq (n : ℕ) (c : B) (g : Fin (n + 1) → B) :
    (Fin.cons (universalPDDerivation A γ c) (fun i => universalPDDerivation A γ (g i))
      : Fin (n + 2) → PDDifferential A γ) =
    (universalPDDerivation A γ) ∘ (Fin.cons c g) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, _⟩ => rfl

/-- d² = 0. The proof uses the alternating jet wedge identity: the der component
of `jetWedge` of exact jets `(D_PD(gᵢ), 0)` vanishes. -/
theorem pdDeRhamDifferential_sq (γ : PDStructure I) (q : ℕ) :
    ∀ ω : PDOmega A B γ q,
      pdDeRhamDifferential A B γ (q + 1) (pdDeRhamDifferential A B γ q ω) = 0 := by
  intro ω
  cases q with
  | zero =>
    -- Degree-0 case: d²(b) = d(ιMulti B 1 (fun _ => uPD b)) = 0
    -- pdDeRhamDifferential 0 b unfolds to ιMulti B 1 (fun _ => uPD b),
    -- then pdDeRhamDifferential 1 of that unfolds via the jet-module construction.
    -- exteriorPower.map sends ιMulti to ιMulti of jetOfPDDeRham,
    -- pdJetWedgeLM_ιMulti reduces to pdJetWedgeOnVectors,
    -- jetOfPDDeRham(uPD b) = pdJetDerivFun b (exact jet, zero der),
    -- so pdJetWedgeOnVectors_exact_der gives the result.
    -- d(d(b)): inner d unfolds via pdDeRhamDifferential_zero to
    -- ιMulti B 1 (fun _ => uPD b), outer d unfolds to the jet-module form.
    -- exteriorPower.map sends ιMulti to ιMulti of jetOfPDDeRham,
    -- pdJetWedgeLM_ιMulti reduces to pdJetWedgeOnVectors,
    -- jetOfPDDeRham(uPD b) = pdJetDerivFun b (exact jet, zero der).
    change
      pdDeRhamDifferential A B γ 1
        (ιMulti B 1 fun _ => universalPDDerivation A γ ω) = 0
    simp only [pdDeRhamDifferential]
    rw [exteriorPower.map_apply_ιMulti, pdJetWedgeLM_ιMulti]
    change (pdJetWedgeOnVectors A B γ 0
        (fun i => jetOfPDDeRham A B γ (universalPDDerivation A γ ω))).der = 0
    simp only [jetOfPDDeRham_D]
    exact pdJetWedgeOnVectors_exact_der A B γ 0 (fun _ => ω)
  | succ q =>
    -- d at positive degrees satisfies the Leibniz rule (proved from jet-module definitions):
    -- d(b · ω) = pdDSWedge q b ω + b · d(ω)
    have d_leibniz : ∀ (b : B) (u : PDOmega A B γ (q + 1)),
        pdDeRhamDifferential A B γ (q + 1) (b • u) =
          pdDSWedge A B γ q b u + b • pdDeRhamDifferential A B γ (q + 1) u := by
      intro b u
      show (pdJetWedgeLM A B γ q
        (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) (b • u))).der =
        pdDSWedge A B γ q b u +
        b • (pdJetWedgeLM A B γ q
          (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) u)).der
      rw [LinearMap.map_smul, LinearMap.map_smul, PDJet.smul_der]
      rw [show (pdJetWedgeLM A B γ q
          (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) u)).val = u from
        DFunLike.congr_fun (pdJetLiftLM_id A B γ q) u]
      abel
    -- d is additive (proved by unfolding and using map_add)
    have d_add : ∀ u v : PDOmega A B γ (q + 1),
        pdDeRhamDifferential A B γ (q + 1) (u + v) =
          pdDeRhamDifferential A B γ (q + 1) u + pdDeRhamDifferential A B γ (q + 1) v := by
      intro u v
      show (pdJetWedgeLM A B γ q
        (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) (u + v))).der =
        (pdJetWedgeLM A B γ q
          (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) u)).der +
        (pdJetWedgeLM A B γ q
          (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) v)).der
      rw [LinearMap.map_add, LinearMap.map_add]
      exact (pdJetDerLM A B γ q).map_add _ _
    -- d(algebraMap(a) · ω) = algebraMap(a) · d(ω) (D_PD(algebraMap(a)) = 0)
    have d_algebraMap : ∀ (a : A) (u : PDOmega A B γ (q + 1)),
        pdDeRhamDifferential A B γ (q + 1) (algebraMap A B a • u) =
          algebraMap A B a • pdDeRhamDifferential A B γ (q + 1) u := by
      intro a u
      rw [d_leibniz (algebraMap A B a) u]
      show pdDSWedge A B γ q (algebraMap A B a) u + _ = _
      rw [pdDSWedge_apply, universalPDDerivation_algebraMap, pdWedgeLeft_zero_left, zero_add]
    -- d² inherits additivity and A-linearity
    have d2_add : ∀ u v : PDOmega A B γ (q + 1),
        pdDeRhamDifferential A B γ (q + 2)
          (pdDeRhamDifferential A B γ (q + 1) (u + v)) =
        pdDeRhamDifferential A B γ (q + 2) (pdDeRhamDifferential A B γ (q + 1) u) +
        pdDeRhamDifferential A B γ (q + 2) (pdDeRhamDifferential A B γ (q + 1) v) := by
      intro u v; rw [d_add u v]
      show (pdJetWedgeLM A B γ (q + 1)
        (exteriorPower.map (q + 2) (jetOfPDDeRham A B γ)
          (_ + _))).der = _ + _
      rw [LinearMap.map_add, LinearMap.map_add]
      exact (pdJetDerLM A B γ (q + 1)).map_add _ _
    -- d_leibniz at degree q+2 (same proof as d_leibniz but using pdJetLiftLM_id at q+1)
    have d_leibniz_q2 : ∀ (b : B) (v : PDOmega A B γ (q + 2)),
        pdDeRhamDifferential A B γ (q + 2) (b • v) =
          pdDSWedge A B γ (q + 1) b v + b • pdDeRhamDifferential A B γ (q + 2) v := by
      intro b v
      show (pdJetWedgeLM A B γ (q + 1)
        (exteriorPower.map (q + 2) (jetOfPDDeRham A B γ) (b • v))).der =
        pdDSWedge A B γ (q + 1) b v +
        b • (pdJetWedgeLM A B γ (q + 1)
          (exteriorPower.map (q + 2) (jetOfPDDeRham A B γ) v)).der
      rw [LinearMap.map_smul, LinearMap.map_smul, PDJet.smul_der]
      rw [show (pdJetWedgeLM A B γ (q + 1)
          (exteriorPower.map (q + 2) (jetOfPDDeRham A B γ) v)).val = v from
        DFunLike.congr_fun (pdJetLiftLM_id A B γ (q + 1)) v]
      abel
    have d2_algebraMap : ∀ (a : A) (u : PDOmega A B γ (q + 1)),
        pdDeRhamDifferential A B γ (q + 2)
          (pdDeRhamDifferential A B γ (q + 1) (algebraMap A B a • u)) =
        algebraMap A B a • pdDeRhamDifferential A B γ (q + 2)
          (pdDeRhamDifferential A B γ (q + 1) u) := by
      intro a u
      -- d₂(algebraMap a • u) = algebraMap a • d₂(u)
      -- Step 1: Expand inner d using d_leibniz at degree q+1
      rw [d_leibniz (algebraMap A B a) u]
      -- Step 2: pdDSWedge q (algebraMap a) u = 0
      show pdDeRhamDifferential A B γ (q + 2)
          (pdDSWedge A B γ q (algebraMap A B a) u +
            algebraMap A B a • pdDeRhamDifferential A B γ (q + 1) u) = _
      rw [pdDSWedge_apply, universalPDDerivation_algebraMap, pdWedgeLeft_zero_left, zero_add]
      -- Step 3: Expand outer d using d_leibniz_q2
      rw [d_leibniz_q2 (algebraMap A B a) (pdDeRhamDifferential A B γ (q + 1) u)]
      -- Step 4: pdDSWedge (q+1) (algebraMap a) d(u) = 0
      show pdDSWedge A B γ (q + 1) (algebraMap A B a) _ + _ = _
      rw [pdDSWedge_apply, universalPDDerivation_algebraMap, pdWedgeLeft_zero_left, zero_add]
    -- d² vanishes on monomials c · pdExactWedge g
    have d2_monomial : ∀ (c : B) (g : Fin (q + 1) → B),
        pdDeRhamDifferential A B γ (q + 2)
          (pdDeRhamDifferential A B γ (q + 1) (c • pdExactWedge A B γ (q + 1) g)) = 0 := by
      intro c g
      rw [d_leibniz c (pdExactWedge A B γ (q + 1) g)]
      -- d(pdExactWedge g) = 0 by the exact-jet argument
      have hd0 : pdDeRhamDifferential A B γ (q + 1) (pdExactWedge A B γ (q + 1) g) = 0 := by
        simp only [pdDeRhamDifferential, pdExactWedge]
        rw [exteriorPower.map_apply_ιMulti, pdJetWedgeLM_ιMulti]
        change (pdJetWedgeOnVectors A B γ q
            (fun i => jetOfPDDeRham A B γ (universalPDDerivation A γ (g i)))).der = 0
        simp only [jetOfPDDeRham_D]
        exact pdJetWedgeOnVectors_exact_der A B γ q g
      rw [hd0, smul_zero, add_zero]
      -- Goal: d₂(pdDSWedge q c (pdExactWedge g)) = 0
      -- pdDSWedge q c (pdExactWedge g) = pdWedgeLeft q (uPD c) (pdExactWedge g)
      show pdDeRhamDifferential A B γ (q + 2)
            (pdWedgeLeft A B γ q (universalPDDerivation A γ c)
              (pdExactWedge A B γ (q + 1) g)) = 0
      -- pdExactWedge g = ιMulti (q+1) (uPD ∘ g)
      rw [show pdExactWedge A B γ (q + 1) g = ιMulti B (q + 1) (fun i => universalPDDerivation A γ (g i)) from by
        simp [pdExactWedge]]
      -- pdWedgeLeft q (uPD c) (ιMulti (q+1) (uPD ∘ g)) = ιMulti (q+2) (Fin.cons (uPD c) (uPD ∘ g))
      rw [pdWedgeLeft_ιMulti]
      -- Goal: pdDeRhamDifferential (q+2) (ιMulti B (q+2) (Fin.cons (uPD c) (uPD ∘ g))) = 0
      -- Bridge: Fin.cons (uPD c) (uPD ∘ g) = fun i => uPD ((Fin.cons c g) i)
      rw [Fin_cons_uPD_eq A B γ q c g]
      exact pdDeRhamDifferential_exact_iMulti A B γ (q + 1) (Fin.cons c g)
    -- d² = 0 on the A-spanning set, hence on all of PDOmega(q+1)
    suffices hgens : ∀ z ∈ Submodule.span A
        {ω : PDOmega A B γ (q + 1) |
          ∃ (c : B) (g : Fin (q + 1) → B), ω = c • pdExactWedge A B γ (q + 1) g},
      pdDeRhamDifferential A B γ (q + 2)
        (pdDeRhamDifferential A B γ (q + 1) z) = 0 from by
      rw [span_pdOmega_monomial_eq_top] at hgens
      exact hgens ω trivial
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨c, g, rfl⟩; exact d2_monomial c g
    · simp [pdDeRhamDifferential, map_zero]
    · intro u v _ _ hu hv; rw [d2_add, hu, hv, add_zero]
    · intro a u _ hu
      show pdDeRhamDifferential A B γ (q + 2)
          (pdDeRhamDifferential A B γ (q + 1) (a • u)) = 0
      -- a • u = algebraMap A B a • u in the A-module structure
      rw [show (a • u : PDOmega A B γ (q + 1)) = (algebraMap A B a : B) • u from rfl,
        d2_algebraMap, hu, smul_zero]

/-- Leibniz rule at degree 0: `d(b * s) = s · D_PD(b) + b · D_PD(s)`.
Follows from the Leibniz rule for the universal PD-derivation. -/
theorem pdDeRhamDifferential_leibniz_zero (γ : PDStructure I) (b s : B) :
    pdDeRhamDifferential A B γ 0 (b * s) =
      ιMulti B 1 (fun _ => s • universalPDDerivation A γ b) +
      b • pdDeRhamDifferential A B γ 0 s := by
  -- Reduce to the Leibniz rule for universalPDDerivation
  simp only [pdDeRhamDifferential]
  -- Reduce to PDDifferential level via oneEquiv
  apply (oneEquiv B (PDDifferential A γ)).injective
  simp only [map_add, map_smul, oneEquiv_ιMulti]
  -- Goal: uPD(b * s) = s • uPD b + b • uPD s
  rw [universalPDDerivation_leibniz]; abel

/-- Leibniz rule at degree q+1: `d(b · ω) = D_PD(b) ∧ ω + b · d(ω)`.
The wedge term `D_PD(b) ∧ ω` is `pdDSWedge q b ω`.
Follows from the twisted B-action on PDJet: `(b • x).der = b • x.der + pdDSWedge q b x.val`.
Since `pdJetWedgeLM` is B-linear, the twisted action distributes, producing the Leibniz defect. -/
theorem pdDeRhamDifferential_leibniz_succ (γ : PDStructure I) (q : ℕ)
    (b : B) (ω : PDOmega A B γ (q + 1)) :
    pdDeRhamDifferential A B γ (q + 1) (b • ω) =
      pdDSWedge A B γ q b ω + b • pdDeRhamDifferential A B γ (q + 1) ω := by
  show (pdJetWedgeLM A B γ q (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) (b • ω))).der =
    pdDSWedge A B γ q b ω +
      b • (pdJetWedgeLM A B γ q (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) ω)).der
  simp only [LinearMap.map_smul]
  simp only [PDJet.smul_der]
  -- After these simps: `b • X.der + pdDSWedge q b X.val = pdDSWedge q b ω + b • X.der`
  -- where X = pdJetWedgeLM q (exteriorPower.map (q+1) jetOfPDDeRham ω)
  -- The jet-lift identity `X.val = ω` closes this.
  -- Prove by abel then showing X.val = ω
  abel_nf
  -- Goal: pdDSWedge A B γ q b (pdJetWedgeLM A B γ q (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) ω)).val = pdDSWedge A B γ q b ω
  suffices hval : (pdJetWedgeLM A B γ q (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ) ω)).val = ω by
    rw [hval]
  -- Jet-lift val identity: pdJetWedgeLM q (exteriorPower.map (q+1) jetOfPDDeRham ω).val = ω
  -- Proved by spanning set: ιMulti (q+1) (fun i => uPD(g i)) spans PDOmega (q+1),
  -- and on such elements, jetOfPDDeRham (uPD(g i)) = pdJetDerivFun(g i) with
  -- pdJetWedgeVal of exact jets recovering uPD(g i) via oneEquiv_ιMulti.
  suffices hval : ∀ (g : Fin (q + 1) → B),
      (pdJetWedgeLM A B γ q
        (exteriorPower.map (q + 1) (jetOfPDDeRham A B γ)
          (ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i)))).val =
        ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i) from by
    -- Extending from the spanning set of exact wedges to all of `PDOmega (q + 1)`
    -- by `B`-linearity: the map `ω ↦ (pdJetWedgeLM q (exteriorPower.map jetOfPDDeRham ω)).val`
    -- is exactly `pdJetLiftLM`, and `pdJetLiftLM_id` proves it is the identity.
    exact DFunLike.congr_fun (pdJetLiftLM_id A B γ q) ω
  intro g
  simp only [exteriorPower.map_apply_ιMulti, pdJetWedgeLM_ιMulti, pdJetWedgeOnVectors]
  show pdJetWedgeVal A B γ q (fun i => jetOfPDDeRham A B γ (universalPDDerivation A γ (g i))) =
    ιMulti B (q + 1) fun i => universalPDDerivation A γ (g i)
  have hjet : ∀ i, jetOfPDDeRham A B γ (universalPDDerivation A γ (g i)) =
      (⟨ιMulti B 1 (fun _ => universalPDDerivation A γ (g i)), 0⟩ : PDJet A B γ 0) := by
    intro i
    dsimp [jetOfPDDeRham]
    rw [PDDerivation.toLinearMap_apply]
    rfl
  simp only [pdJetWedgeVal, hjet, PDJet.mk_val, oneEquiv_ιMulti]

end PDDeRham
end DRW
