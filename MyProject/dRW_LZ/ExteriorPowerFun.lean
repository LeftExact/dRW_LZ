import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Functoriality of exterior powers across base rings

Given a ring map `B → B'` (i.e. `B'` is a `B`-algebra), a `B`-module `M`, a
`B'`-module `N` (viewed as a `B`-module by restriction of scalars), and a
`B`-linear map `φ : M →ₗ[B] N`, this file constructs the induced map on the
`n`-th exterior powers

`exteriorPowerCrossMap n φ : ⋀[B]^n M →ₗ[B] ⋀[B']^n N`.

This is the cross-ring analogue of `exteriorPower.map` (which only works
when source and target exterior powers are taken over the *same* ring).  It
is the missing ingredient for the higher degrees of the functoriality of
the PD de Rham complex (`PDFunct.lean`), where the induced map must land in
`⋀[B']^q (Ω¹_{B'/A,γ'})` — an exterior power over the *target* ring.

## Construction

1. `extAlg`: `ExteriorAlgebra B' N` is a `B`-algebra via the composite
   `B → B' → ExteriorAlgebra B' N` (using `RingHom.toAlgebra'` — the plain
   `RingHom.toAlgebra` would require `ExteriorAlgebra B' N` to be a
   `CommSemiring`, which it is not).

2. `extTower` / `extPowerTower`: the towers
   `IsScalarTower B B' (ExteriorAlgebra B' N)` and
   `IsScalarTower B B' (⋀[B']^n N)`, which give `⋀[B']^n N` its
   `B`-module structure.

3. `altRestrict`: `ιMulti B' n` reinterpreted as a `B`-alternating map
   (restricting the scalar action from `B'` to `B`).

4. `exteriorPowerCrossMap`: compose with `φ`, then use the universal
   property of `⋀[B]^n M` (`exteriorPower.alternatingMapLinearEquiv`).

`exteriorPowerCrossMap_ιMulti` records the defining property:
`exteriorPowerCrossMap n φ (ιMulti B n m) = ιMulti B' n (φ ∘ m)`.

Everything is proved with 0 `sorry`s.
-/

noncomputable section

namespace DRW

universe u v w w'

section CrossExteriorPower

variable {B : Type u} [CommRing B]
variable {B' : Type v} [CommRing B'] [Algebra B B']
variable {N : Type w} [AddCommGroup N] [Module B' N]

/-- The `B`-algebra structure on `ExteriorAlgebra B' N` via the given
`Algebra B B'`.  (`RingHom.toAlgebra'` is needed: `ExteriorAlgebra B' N` is
not a `CommSemiring`, so the plain `RingHom.toAlgebra` does not apply.)

These are declared as global `instance`s (not `letI`-local ones): the
`Module B (⋀[B']^n N)` structure needed on the exterior powers is derived by
typeclass search from `Submodule.module'`, which must find the *same*
`Algebra`/`IsScalarTower` instances here as at every use site. -/
instance (priority := low) extAlg : Algebra B (ExteriorAlgebra B' N) :=
  RingHom.toAlgebra' ((algebraMap B' (ExteriorAlgebra B' N)).comp (algebraMap B B')) (by
    intro c x
    exact Algebra.commutes (R := B') (A := ExteriorAlgebra B' N) (algebraMap B B' c) x)

/-- The tower `IsScalarTower B B' (ExteriorAlgebra B' N)`: the `B`-action
on the exterior algebra agrees with the `B'`-action through
`algebraMap B B'`. -/
instance (priority := low) extTower : IsScalarTower B B' (ExteriorAlgebra B' N) :=
  IsScalarTower.of_algebraMap_eq (by
    intro b
    change ((algebraMap B' (ExteriorAlgebra B' N)).comp (algebraMap B B')) b =
      algebraMap B' (ExteriorAlgebra B' N) (algebraMap B B' b)
    rfl)

/-- The tower on the exterior powers: `IsScalarTower B B' (⋀[B']^n N)`
(`⋀[B']^n N` is a submodule of `ExteriorAlgebra B' N`). -/
instance (priority := low) extPowerTower (n : ℕ) : IsScalarTower B B' (⋀[B']^n N) :=
  Submodule.isScalarTower (S := B) (R := B')
    (M := ExteriorAlgebra B' N) (p := ⋀[B']^n N)

/-- `ιMulti B' n : N → ⋀[B']^n N` reinterpreted as a `B`-alternating map
(restricting the scalar action from `B'` to `B`). -/
def altRestrict (n : ℕ) [Module B N] [IsScalarTower B B' N] :
    AlternatingMap B N (⋀[B']^n N) (Fin n) :=
  { toMultilinearMap := (exteriorPower.ιMulti B' n).toMultilinearMap.restrictScalars B
    map_eq_zero_of_eq' := fun v i j hij hij' =>
      (exteriorPower.ιMulti B' n).map_eq_zero_of_eq v (i := i) (j := j) hij hij' }

variable {M : Type w'} [AddCommGroup M] [Module B M]

/-- The induced map on `n`-th exterior powers across the base change
`B → B'`: given `φ : M →ₗ[B] N` (where `N` is a `B'`-module, hence a
`B`-module by restriction), we get
`⋀[B]^n M →ₗ[B] ⋀[B']^n N`. -/
def exteriorPowerCrossMap (n : ℕ) [Module B N] [IsScalarTower B B' N]
    (φN : M →ₗ[B] N) : ⋀[B]^n M →ₗ[B] ⋀[B']^n N :=
  let alt : AlternatingMap B M (⋀[B']^n N) (Fin n) :=
    AlternatingMap.compLinearMap (altRestrict n) φN
  (exteriorPower.alternatingMapLinearEquiv (R := B) (M := M)
    (n := n) (N := ⋀[B']^n N)) alt

/-- The defining property: `exteriorPowerCrossMap n φ (ιMulti B n m) =
ιMulti B' n (φ ∘ m)`. -/
theorem exteriorPowerCrossMap_ιMulti (n : ℕ) [Module B N] [IsScalarTower B B' N]
    (φN : M →ₗ[B] N) (m : Fin n → M) :
    exteriorPowerCrossMap n φN (exteriorPower.ιMulti B n m) =
      exteriorPower.ιMulti B' n (fun i => φN (m i)) := by
  dsimp [exteriorPowerCrossMap]
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl



end CrossExteriorPower

end DRW
