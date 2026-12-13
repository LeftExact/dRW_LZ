import dRW_LZ.RestrictionLevelZero

/-!
# Universe-polymorphic canonical truncated Witt algebra

This low-level file isolates the functorial algebra map on truncated Witt
vectors so that raw PD carriers and Frobenius-transport modules can share the
same dependent instance without importing the initiality construction.
-/

noncomputable section

namespace DRW

universe u v

variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Universe-polymorphic canonical map `Wₙ(R) → Wₙ(S)`, induced by the given
`R`-algebra structure on `S`. -/
noncomputable def canonicalWittMapUV
    (n : ℕ) : TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  RingHom.liftOfRightInverse
    (WittVector.truncate n : WittVector p R →+* TruncatedWittVector p n R)
    (TruncatedWittVector.out : TruncatedWittVector p n R → WittVector p R)
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate n).comp
        (WittVector.map (algebraMap R S : R →+* S)), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply]
      show WittVector.truncateFun n (WittVector.map (algebraMap R S) x) = 0
      apply TruncatedWittVector.ext
      intro i
      simp only [WittVector.coeff_truncateFun, WittVector.map_coeff,
        TruncatedWittVector.coeff_zero]
      rw [hx i i.isLt, map_zero]⟩

/-- The induced canonical `Algebra` structure, reducible for typeclass
unification at dependent PD-differential boundaries. -/
@[instance_reducible] noncomputable def canonicalWittAlgebraUV (n : ℕ) :
    Algebra (TruncatedWittVector p n R) (TruncatedWittVector p n S) :=
  (canonicalWittMapUV (p := p) n).toAlgebra

/-- In a common base universe this is the map `truncatedAlgMapCross` used by the
restriction construction. -/
theorem canonicalWittMapUV_eq_truncatedAlgMapCross
    {A B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (hA : ∀ m, Nat.Coprime p m → IsUnit (m : A))
    (hB : ∀ m, Nat.Coprime p m → IsUnit (m : B)) (n : ℕ) :
    canonicalWittMapUV (p := p) (R := A) (S := B) n =
      truncatedAlgMapCross p hA hB n := rfl

/-- The induced algebra structures agree with the restricted map `truncatedAlgMapCross`. -/
theorem canonicalWittAlgebraUV_eq_truncatedWittAlg
    {A B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (hA : ∀ m, Nat.Coprime p m → IsUnit (m : A))
    (hB : ∀ m, Nat.Coprime p m → IsUnit (m : B)) (n : ℕ) :
    canonicalWittAlgebraUV (p := p) (R := A) (S := B) n =
      truncatedWittAlg p hA hB n := rfl

end DRW

end
