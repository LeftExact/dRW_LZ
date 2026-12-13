import dRW_LZ.RelativeDRWInitialGlobal

/-!
# The main theorem (Langer–Zink Proposition 1.6)

* Statement: `DRW.relativeDRW_isInitial hR hZ : RelativeDRWConclusion hR hZ`.
* Complex: `relativeDRWComplex`, the recursive tower of quotients by the
  ideals `I` and `J`.
* Initiality: `IsInitialAmong` over `Nonempty (RelativeDRWPaperObject E hZ)`,
  i.e., among F–V-pro-complexes that are relative over `W(R)` and strictly
  graded commutative.
* Steps: `LevelStandardConstructionStep` via `RelativeDRWStep`.
* Admissibility of the source: `intended_category_member`
  (`RelativeDRWPaperObject`) and `canonical_admissible`
  (`RelativeDRWCanonicalTarget`).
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
