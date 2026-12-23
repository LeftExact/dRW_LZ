# Relative de Rham–Witt complexes in Lean 4

[![CI](https://github.com/LeftExact/dRW_LZ/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/LeftExact/dRW_LZ/actions/workflows/lean_action_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133864.svg)](https://doi.org/10.5281/zenodo.25133864)

The accompanying article, *A Lean formalization of the relative de Rham–Witt complex of Langer and Zink*, is in [`paper/`](paper/relative-drw-article.pdf).

A Lean 4 formalization, built on Mathlib, of the **relative de Rham–Witt complex in the sense of Langer–Zink** and of its universal property (A. Langer and T. Zink, *De Rham–Witt cohomology for a proper and smooth morphism*, J. Inst. Math. Jussieu 3 (2004), §1).
The development includes canonical divided powers on Witt vectors, PD-differentials and the PD de Rham complex, Frobenius on PD-differentials, and a recursive quotient construction of the de Rham–Witt complex together with its initiality.

## Main result

Langer–Zink, Proposition 1.6 (Theorem 5.6 in the author's notes) is proved without `sorry` as `DRW.relativeDRW_isInitial`.
It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
The module [`RelativeDRWInitialAudit.lean`](dRW_LZ/RelativeDRWInitialAudit.lean) checks this with `#guard_msgs` during every build, so the build fails if the axiom list changes.

### Mathematical setting

Let `p` be a prime and let `R → S` be a morphism of commutative rings. The hypotheses are

```lean
hR : ∀ m, Nat.Coprime p m → IsUnit (m : R)
hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)
```

i.e., `R` and `S` are `ℤ_(p)`-algebras, as in Langer–Zink §1.1.
No smoothness, étaleness, or nilpotence of `p` is assumed.

Write `Wₙ(S)` for the truncated `p`-typical Witt vectors and `γₙ` for the canonical divided powers on the Verschiebung ideal.
The raw object at level `n` is the PD de Rham algebra

```
Uₙ = Ω^•_{Wₙ(S)/Wₙ(R), γₙ}.
```

At a successor level the construction takes two quotients:

```
U_{n+1} ⟶ U_{n+1}/I_{n+1} ⟶ (U_{n+1}/I_{n+1})/J_{n+1} = W_{n+1}Ω^•_{S/R}.
```

The first ideal makes the Verschiebung well defined on presentations of the previous level.
The second imposes the projection formula `V(ω·F(η)) = V(ω)·η`.
Frobenius is a map of graded algebras, and the identities `FV = p`, `FdV = d`, `Fd[x] = [x]^{p-1}d[x]`, `RF = FR` and `RV = VR` hold.

### The statement

```lean
import dRW_LZ.RelativeDRWInitial

noncomputable section

universe v

example {p : ℕ} [Fact p.Prime] {R S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    DRW.RelativeDRWConclusion (p := p) (R := R) (S := S) hR hZ :=
  DRW.relativeDRW_isInitial hR hZ
```

The conclusion records:

| Content | Lean |
| --- | --- |
| The assembled `F`–`V`-procomplex `W•Ω•_{S/R}` | `RelativeDRWConclusion.complex` |
| Degree-zero equivalences `WₙΩ⁰ ≃ Wₙ(S)` (as types) | `RelativeDRWConclusion.degree_zero` |
| The levelwise two-step quotient construction | `RelativeDRWConclusion.step` |
| Existence and uniqueness of morphisms into every target | `RelativeDRWConclusion.initial` |
| The constructed complex is itself a target | `RelativeDRWConclusion.intended_category_member` |

The targets are the `F`–`V`-procomplexes `E` (structure `FVProComplex`: the axioms of Langer–Zink Definition 1.4, together with `R∘F = F∘R` and `R∘V = V∘R`, both imposed on levels `m ≥ 2`, see below) that satisfy `FVProComplex.RelativeDRWPaperObject E hZ`:

* `relative`: `d` vanishes on the image of `Wₙ(R)`;
* `graded_comm`: `x·y = (-1)^{ij} y·x`;
* `odd_sq`: `x² = 0` for `x` of odd degree.

The levels are indexed by all `n ≥ 0`, and level `0` is the zero algebra since `W₀(S) = 0`; this is a convention.
The fields `R_V` and `R_F` of `FVProComplex` are stated for `x : P (n + 2) i` with `n ≥ 0`, i.e. for `x` at level `m ≥ 2`.
So `R∘V = V∘R` is not imposed at level `1`, where it would force `R(Vx) = 0`, and the instance `m = 2` of `R∘F = F∘R` holds automatically, since both sides lie in level `0`.
The class of targets therefore does not depend on the zero level.

For odd `p`, `odd_sq` follows from `graded_comm`.
For `p = 2` it does not, see [`DGACharacteristicTwoCounterexample.lean`](dRW_LZ/DGACharacteristicTwoCounterexample.lean).
The divided power property of `d` on targets is derived (`RelativeDRWPaperObject.pd`), not assumed.
In Lean, the targets live in the same universe as `R` and `S`.

## Other results

| Topic | Main declarations |
| --- | --- |
| Divided power structures | `DRW.PDStructure`, `DRW.PDStructure.factorial_mul_gamma` |
| Canonical divided powers on the full and truncated Verschiebung ideals | `DRW.verschiebungIdealPD`, `DRW.truncVerschiebungIdealPD` |
| The formula `αₚ(Vξ) = p^(p−2)V(ξᵖ)` | `DRW.alphaP_verschiebung` |
| PD-differentials and their universal property | `DRW.PDDifferential`, `DRW.pdDerivationEquiv` |
| The level-`p` criterion for PD-derivations (Langer–Zink Lemma 1.2) | `DRW.of_level_p` |
| The PD exterior differential in all degrees and `d² = 0` | `DRW.pdDeRhamDifferential`, `DRW.pdDeRhamDifferential_sq` |
| Functoriality of the PD de Rham complex | `DRW.pdDifferentialMap`, `DRW.pdOmegaMap`, `DRW.pdOmegaMap_d` |
| The Witt identity behind additivity of Frobenius (Langer–Zink (1.10)) | `DRW.FrobeniusPD.keyIdentity` |
| Frobenius on PD-differentials (Langer–Zink Proposition 1.3) | `DRW.FrobeniusPD.fnui_add`, `fnui_mul`, `fnui_isPDDerivation` |
| Homogeneous DGA quotients and factorization | `DRW.LevelDGA.HomogeneousDGAIdeal.quotientLevel`, `quotientFactor` |
| Strict graded commutativity of the raw levels | `DRW.rawPDLevel_odd_sq` |

The PD exterior differential is built with jet modules.
The higher differentials are determined by `d(b₀ db₁ ∧ ⋯ ∧ dbₚ) = db₀ ∧ db₁ ∧ ⋯ ∧ dbₚ`, as for the ordinary de Rham complex (Stacks Project, [Tag 0FKF](https://stacks.math.columbia.edu/tag/0FKF)).

### Relation to the Tau Ceti roadmap

The [Tau Ceti crystalline cohomology roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/CrystallineCohomology/README.md) contains the item **CR.4.6 The classical and the relative de Rham–Witt complex**.
Its sub-item *Initial relative de Rham–Witt complex* states Langer–Zink Proposition 1.6 for a map `A → R` of `ℤ_(p)`-algebras, with strictly graded commutative differential graded algebras.
In the notation here, `A → R` is `R → S`, and the level `r` is `n`.
`DRW.relativeDRW_isInitial` formalizes the existence and uniqueness part of that sub-item.
The sub-item needs the following inputs, which are also formalized here:

* relative Frobenius–Verschiebung procomplexes (CR.4.6), as `FVProComplex`;
* canonical divided powers on the Verschiebung ideal (CR.4.4), as `truncVerschiebungIdealPD`;
* universal PD differentials and the PD de Rham complex (CR.1.3), as `PDDifferential` and `PDOmega`.

The roadmap and this formalization agree in the following points:

* differential graded algebras are strictly graded commutative, also for `p = 2`;
* restriction commutes with `F` and `V`;
* the differential vanishes on the image of `Wₙ(R)`, so it is `Wₙ(R)`-linear by the Leibniz rule;
* the construction is by the two ideals `I` and `J`;
* the map from the PD de Rham complex onto each level is surjective.

They differ in the following points:

* the roadmap indexes levels by `r ≥ 1`, while the Lean levels include a zero level `n = 0`, which is a convention (`W₀(S) = 0`) and imposes no extra condition, because `R∘V = V∘R` and `R∘F = F∘R` are stated on levels `m ≥ 2`;
* the roadmap asks for a ring isomorphism `WₙΩ⁰ ≅ Wₙ(S)`; here the degree-zero equivalence is the inverse of an additive and multiplicative map `Wₙ(S) → WₙΩ⁰`, but it is not stated as a ring isomorphism;
* the roadmap asks for `W₁Ω^• ≅ Ω^•_{S/R}`, which is not formalized here;
* in Lean, the targets of initiality lie in the universe of `R` and `S`;
* surjectivity of the restriction maps, functoriality in commutative squares, invariance under surjective base maps, and initiality among families without restriction maps are not formalized.

See the subsection *Relation to the Tau Ceti roadmap* of the article.

### Not formalized

* **Étale base change** (Langer–Zink Proposition 1.7). `Standard.lean` only transports structure along supplied `EtaleBaseChangeData`.
* **The polynomial theorem** and the comparison for polynomial algebras.
* Scheme-level and crystalline comparison results.

### Numbering

Source comments cite the numbering of the author's notes *Divided Powers, PD-Derivations, and the Relative de Rham–Witt Complex*, which are not part of this repository; some comments cite an earlier draft (`Short.tex`).

## Repository layout

| Path (under `dRW_LZ/` unless stated) | Content |
| --- | --- |
| `DividedPowers.lean`, `WittTorsion.lean`, `WittTail.lean`, `CanonicalTruncatedWittAlgebra.lean` | PD structures, canonical Witt divided powers, Witt vector facts |
| `PDDerivation.lean`, `PDDeRham.lean`, `PDOmegaGradedAlgebra.lean`, `PDFunct.lean`, `ExteriorPowerFun.lean`, `CrossExterior.lean`, `PDMap*.lean`, `PDLinearQuotient.lean` | PD-differentials, the PD de Rham complex, multiplication, functoriality |
| `KeyIdentity.lean`, `FrobeniusPD.lean`, `FrobeniusPDAdd.lean`, `FrobeniusTrunc.lean`, `Frobenius*.lean` | Frobenius on PD-differentials, full and truncated |
| `FVProComplex.lean`, `LevelDGA.lean`, `LevelQuotient.lean`, `QuotientComplex.lean`, `LevelOne.lean`, `PDOmegaFVProComplex.lean` | `F`–`V`-procomplexes, single levels, quotients, the base case |
| `RawPDLevel.lean`, `RawFormExpr.lean`, `RawLevelUniqueness.lean`, `OddSquare.lean`, `ImageExteriorLift.lean`, `PDOmegaLevelLift.lean` | The raw levels `Uₙ`, presentations, uniqueness, strict commutativity |
| `VerschiebungQuotient.lean`, `VerschiebungMap.lean`, `ProjectionFormula.lean` | The ideals `I` and `J` and the maps `V`, `F` on the quotients |
| `Restriction*.lean`, `RecursiveRestriction*.lean`, `RecursiveFiniteStage.lean`, `BaseRestriction.lean`, `CrossLevelDescent.lean`, `DegreeOneRestrictionNaturality.lean`, `FiniteFVStage.lean`, `InductionStage.lean` | Restriction maps, descent through the quotients, the recursion |
| `RelativeDRWInitialConstruction.lean`, `RelativeDRWInitialFrobenius*.lean`, `RelativeDRWInitialAssembly.lean`, `RelativeDRWInitialInitiality.lean`, `RelativeDRWInitialGlobal.lean` | Assembly of the complex and the universal arrows |
| `RelativeDRWInitial.lean` | Public entry module |
| `RelativeDRWInitialAudit.lean` | Axiom audit, checked during the build |
| `Standard.lean` | Level interfaces and conditional étale transport |
| `DGACharacteristicTwoCounterexample.lean` | Graded commutativity does not imply `x² = 0` when `p = 2` |
| `Basic.lean` | Overview and import hub |
| `dRW_LZ/Witt_n/TruncatedFV.lean` | Frobenius and Verschiebung identities for truncated Witt vectors |
| `Main.lean` (root) | Executable; imports `Basic.lean` and the audit |

## Building

Requires [elan](https://github.com/leanprover/elan). The configuration pins

* Lean `leanprover/lean4:v4.34.0-rc2` (`lean-toolchain`);
* Mathlib `64fbe722961f672fe20c1b43539821feedd1f36d` (`lake-manifest.json`).

From the repository root:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the library dRW_LZ, the axiom audit, and the executable my_project
lake exe my_project  # prints a success message
```

The default targets are the library `dRW_LZ` (all modules matching `dRW_LZ.+`) and the executable `my_project`.
The lakefile passes `--threads=1` to Lean, so a full build of the project files takes a while.

## Development

The mathematical design of the formalization is by Fei Ren.
The Lean code was written with the AI coding tool Freebuff (formerly Codebuff), using the models available to it at the time, under the author's direction, and checked by the Lean compiler.
The final cleanup, the proof of `R∘V = V∘R` for the constructed complex, and the proof of strict graded commutativity were done with Claude.

## How to cite

```bibtex
@misc{Ren_dRW_LZ_article,
  author = {Fei Ren},
  title  = {A {Lean} formalization of the relative de {Rham}--{Witt} complex of {Langer} and {Zink}},
  year   = {2026},
  note   = {Preprint}
}

@software{Ren_dRW_LZ,
  author = {Fei Ren},
  title  = {Relative de {Rham}--{Witt} complexes in {Lean} 4},
  year   = {2026},
  url    = {https://github.com/LeftExact/dRW_LZ}
}
```

GitHub's "Cite this repository" button uses [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
