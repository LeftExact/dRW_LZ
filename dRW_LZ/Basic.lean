import dRW_LZ.DividedPowers
import dRW_LZ.PDDerivation
import dRW_LZ.PDDeRham
import dRW_LZ.ExteriorPowerFun
import dRW_LZ.FVProComplex
import dRW_LZ.Standard
import dRW_LZ.PDOmegaGradedAlgebra
import dRW_LZ.PDFunct
import dRW_LZ.LevelOne

/-!
# de Rham–Witt complex (following Langer–Zink)

The folder `dRW_LZ` formalizes the relative de Rham–Witt complex in
the sense of Langer–Zink.  Section and statement numbers such as
"Theorem 5.6" refer to the author's notes `Short.tex`; Theorem 5.6 is
Langer–Zink Proposition 1.6.

## Main files

* `DividedPowers.lean` (Section 3): divided power structures `PDStructure`,
  the basic properties (`n!·γₙ(a) = aⁿ`, `γₙ(0) = 0`), the canonical
  PD-structure on the Verschiebung ideal, and the function `αₚ`.
* `PDDerivation.lean` (Section 4.1–4.3): PD-derivations `PDDerivation`, the
  module of PD-differentials `Ω¹_{B/A,γ}`, and its universal property
  `pdDerivationEquiv`.
* `PDDeRham.lean` (Section 4.4): the PD de Rham complex `Ω^•_{B/A,γ}`
  with its differential and `d² = 0`.
* `PDOmegaGradedAlgebra.lean`: the graded algebra structure (wedge product,
  unit, associativity, distributivity) on the PD de Rham complex.
* `PDFunct.lean` (LZ Proposition 1.3): functoriality of the PD de Rham
  complex for PD-compatible algebra maps (`PDMap`, `pdDifferentialMap`,
  `pdOmegaMap`, `pdOmegaMap_d`).
* `ExteriorPowerFun.lean`: the map on exterior powers
  `exteriorPowerCrossMap n φ : ⋀[B]^n M →ₗ[B] ⋀[B']^n N` induced by a
  `B`-linear map `φ : M →ₗ[B] N` into a `B'`-module.
* `FVProComplex.lean` (Section 5.1): `F`-`V`-pro-complexes (Definition 5.1)
  and the consequences `Vd`, `dF`, `dVd`, `dFd` of Proposition 5.3.
* `QuotientComplex.lean`: the quotient of an `FVProComplex` by a graded
  differential ideal, with its universal property.
* `LevelOne.lean`: the trivial divided-power structure on the zero ideal,
  for which the PD de Rham complex is the de Rham complex
  (`pdDifferentialEquivKaehler`, `pdOmegaEquivDeRham`), and the
  degree-zero pro-complex `wittRingComplex`.
* `Standard.lean` (Sections 5.2–5.4): the quotient-stage interface
  (`LevelStandardConstructionStep`) and the étale base-change interface
  `EtaleBaseChangeData`.
* `RelativeDRWInitial.lean`: the main theorem `DRW.relativeDRW_isInitial`.

## Sources cited

The de Rham foundations (the universal derivation into Kähler differentials,
the exterior-algebra construction of the algebraic de Rham complex, and the
universal property `Hom_B(Ω¹_{B/A}, M) ≃ Der_A(B, M)`) follow the Stacks
Project (Tag 0FKF, *The de Rham complex*) and mathlib
(`Mathlib.RingTheory.Kaehler.Basic`, and
`Mathlib.Algebra.Category.ModuleCat.Differentials.Basic` by Joël Riou).
-/

noncomputable section

namespace DRW

end DRW
