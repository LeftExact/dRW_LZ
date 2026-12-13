import MyProject.dRW_LZ.DividedPowers
import MyProject.dRW_LZ.PDDerivation
import MyProject.dRW_LZ.PDDeRham
import MyProject.dRW_LZ.ExteriorPowerFun
import MyProject.dRW_LZ.FVProComplex
import MyProject.dRW_LZ.Standard
import MyProject.dRW_LZ.PDOmegaGradedAlgebra
import MyProject.dRW_LZ.PDFunct
import MyProject.dRW_LZ.LevelOne

/-!
# de Rham–Witt complex (following Langer–Zink)

This folder `MyProject.dRW_LZ` is the home of the Lean formalization of the
relative de Rham–Witt complex in the sense of Langer–Zink, following the
notes `MyProject/dRW_LZ/Short.tex`.

## File layout (mirroring `Short.tex`)

* `DividedPowers.lean` (Section 3): divided power structures `PDStructure`,
  the basic properties (`n!·γₙ(a) = aⁿ`, `γₙ(0) = 0`), the canonical
  PD-structure on the Verschiebung ideal, and the function `αₚ`.
* `PDDerivation.lean` (Section 4.1–4.3): PD-derivations `PDDerivation`, the
  module of PD-differentials `Ω¹_{B/A,γ}`, and its universal property
  `pdDerivationEquiv`.
* `PDDeRham.lean` (Section 4.4): the PD de Rham complex `Ω^•_{B/A,γ}`
  with its differential and `d² = 0`.
* `FVProComplex.lean` (Section 5.1): the `F`-`V`-pro-complex structure
  (Definition 5.1) -- now bundled with the full dga axiom set
  (`one_mul`, `mul_one`, `mul_assoc`, `d_mul`, additivity and
  distributivity, `F_mul`, `scalar_mul'`, and the axiom-(ii) shadows
  `d_scalar_p`/`dV_one_zero`), and the four consequences `Vd`, `dF`,
  `dVd`, `dFd` of Proposition 5.3 are **proved** (no `sorry`s left in
  this file).
* `PDOmegaGradedAlgebra.lean`: the concrete graded algebra on the PD
  de Rham pieces `PDOmega` (wedge, unit, associativity, distributivity --
  all proved, 0 `sorry`s), the algebraic core of the raw object
  `Ω̄_{Wₙ(S)/Wₙ(R)}` of each induction step.
* `QuotientComplex.lean`: for any `FVProComplex` `C` and graded
differential ideal `I`, the quotient `FVProComplex` `C ⧸ I` with all
~45 axioms proved, the quotient morphism, the universal property, and
the bundled `QuotientPresentation` (0 `sorry`s).  This is the machinery
for both quotient stages `raw → overline` and `overline → final` of
every recursive level.
* `Standard.lean` (Sections 5.2–5.4): the abstract stage interface for the
  relative de Rham–Witt complex (`StandardConstructionStep`,
  `QuotientPresentation`, legacy `standardConstruction_of_data`).  That
  trivial-admissibility packaging is **not** Theorem 5.6; the public result
  is `DRW.relativeDRW_isInitial` / `RelativeDRWConclusion` (see `RelativeDRWInitial.lean`).  The
  projective-limit projections and the étale base-change theorem are
  formalized from explicit levelwise `EtaleBaseChangeData`.
* `ExteriorPowerFun.lean`: the generic functoriality of exterior powers
  across base rings: for `B'` a `B`-algebra, a `B`-module `M`, a `B'`-module
  `N` and `φ : M →ₗ[B] N`, the induced map
  `exteriorPowerCrossMap n φ : ⋀[B]^n M →ₗ[B] ⋀[B']^n N` (the cross-ring
  analogue of `exteriorPower.map`), built via the alternating-map universal
  property.  This is the engine behind the higher degrees of the
  functoriality of the PD de Rham complex (0 `sorry`s).
* `PDFunct.lean` (LZ Proposition 1.3): the *functoriality* of
  the PD de Rham complex.  `PDMap` bundles the data of a PD-compatible
  algebra map `f : B →ₐ[A] B'` (it transports the PD ideal and preserves
  the divided powers).  The induced map on PD-differentials
  `Ω¹_{B/A,γ} → Ω¹_{B'/A,γ'}` (`pdDifferentialMap`, descending
  `KaehlerDifferential.map` through the PD-relation quotients) and the
  induced map on the whole complex `Ω•_{B/A,γ} → Ω•_{B'/A,γ'}` in all
  degrees (`pdOmegaMap`) are fully proved (0 `sorry`s): the transport of
  the PD-relations (`pdRelation_map`), the compatibility with the
  universal PD-derivations (`pdDifferentialMap_D`,
  `pdDifferentialMap_universalPDDerivation`) and with the degree-`0→1`
  differential (`pdOmegaMap_d`) are all recorded.  The codomain module
  instances (`pdDiffModuleInst`, `pdDiffTowerInst`) are chosen to coincide
  definitionally with the global quotient-module instances, which is what
  makes the `pdOmegaMap_d` proof go through.  This is the
  engine behind the Frobenius/Verschiebung/restriction maps of the
  construction; the compositionality `pdOmegaMap (g ∘ f)` is not formalized.
* `LevelOne.lean` (Theorem 5.6, base case `n = 1`): the first *concrete*
  instance of the standard construction.  The trivial divided-power
  structure on the zero ideal (`botPDStructure`, `Short.tex` Example 3.6)
  makes the PD-relations empty, so `PDDifferential` is the ordinary module
  of Kähler differentials (`pdDifferentialEquivKaehler`) and the PD de
  Rham complex is the ordinary algebraic de Rham complex
  (`pdOmegaEquivDeRham`), with the degree-`0→1` differential identified
  with the universal derivation (`pdDeRhamDifferential_zero_eq`).  This is
  the paper's `Ω•_{W₁(S)/W₁(R),γ} = Ω•_{S/R}`.  `wittRingComplex` is the
  first genuine `FVProComplex` instance: `P n 0 = Wₙ(S)`, `P n i = 0` for
  `i > 0`, with every axiom proved (0 `sorry`s) from the truncated-Witt
  identities of `MyProject.Witt_n.TruncatedFV`.  Finally
  `zeroGradedDGAIdeal` + `zeroQuotientPresentation` run the whole
  `QuotientComplex` pipeline end-to-end on a concrete complex (the
  quotient by the zero ideal, the base-case `I = J = 0`), and
  `wittRingStep` is the first concrete `StandardConstructionStep`: the
  base of the recursion with `previous = raw = overline = final` the
  degree-zero pro-complex and both quotient stages the identity
  presentation (`zeroQuotientPresentationSelf`), 0 `sorry`s.

## Status

Theorem 5.6 of `Short.tex` (LZ Proposition 1.6) is proved without `sorry`
as `DRW.relativeDRW_isInitial` in `RelativeDRWInitial.lean`, and depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(see `RelativeDRWInitialAudit.lean`).  The polynomial theorem
(Section 5.5) and the étale base-change comparison are not formalized.

## Sources cited

The de Rham foundations used throughout this folder -- the universal
derivation into Kähler differentials, the exterior-algebra construction of
the algebraic de Rham complex, and the universal property
`Hom_B(Ω¹_{B/A}, M) ≃ Der_A(B, M)` -- follow the Stacks Project
(Tag 0FKF, *The de Rham complex*) and mathlib
(`Mathlib.RingTheory.Kaehler.Basic`, and
`Mathlib.Algebra.Category.ModuleCat.Differentials.Basic` by Joël Riou).
-/

noncomputable section

namespace DRW

end DRW
