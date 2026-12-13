import MyProject.dRW_LZ.RelativeDRWInitialGlobal

/-!
# Public Theorem 5.6 (Langer-Zink / LZ Proposition 1.6)

This is the **public entry module** for Theorem 5.6.  There is a single live
construction path:

* Statement: `DRW.relativeDRW_isInitial hR hZ : RelativeDRWConclusion hR hZ`
* Complex: `RelativeDRWComplex` (recursive I/J quotient tower)
* Initiality: `IsInitialAmong` over `Nonempty (RelativeDRWPaperObject E hZ)`
  (relative and signed-graded paper laws), not the stronger legacy
  alternating-target predicate
* Steps: genuine `LevelStandardConstructionStep` via `RelativeDRWStep`
* Source admissibility: `intended_category_member`
  (`RelativeDRWPaperObject`) and `canonical_admissible`
  (`RelativeDRWCanonicalTarget`)
* Supporting tower: `RelativeDRWInitialGlobal` / `RelativeDRWInitialInitiality` /
  `RelativeDRWInitialConstruction` / `RelativeDRWInitialAssembly` / `RecursiveFiniteStage`,
  with the Restriction* + `FrobeniusTrunc` f-supply

Do **not** look for a second Theorem 5.6: the old parallel whole-complex path
(`InductiveStep`, legacy `StandardConstructionConclusion` packaging with
`Admissible := True`) has been removed.  Abstract stage helpers that remain in
`Standard.lean` are not a completed proof of Theorem 5.6.
-/

namespace DRW

universe v

/-- Alias underscoring that `relativeDRW_isInitial` is the public Theorem 5.6 object.
R and S share universe `v`, matching `RelativeDRWConclusion`. -/
noncomputable abbrev relativeDRW_public
    {p : ℕ} [Fact p.Prime] {R S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S)) :
    RelativeDRWConclusion (p := p) (R := R) (S := S) hR hZ :=
  relativeDRW_isInitial hR hZ

end DRW
