import MyProject.dRW_LZ.PDFunct

/-! Linear factorization through a quotient, isolated for the M6 Frobenius
construction. -/

namespace DRW

universe u v

variable {R : Type u} {M : Type v} {N : Type v}
  [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

noncomputable def LinearMap.factorThroughQuotient
    (I : Submodule R M) (f : M →ₗ[R] N)
    (hf : ∀ x, x ∈ I → f x = 0) : M ⧸ I →ₗ[R] N :=
  I.liftQ f hf

theorem LinearMap.factorThroughQuotient_mk
    (I : Submodule R M) (f : M →ₗ[R] N)
    (hf : ∀ x, x ∈ I → f x = 0) (x : M) :
    LinearMap.factorThroughQuotient I f hf (Submodule.mkQ I x) = f x := by
  rfl

theorem LinearMap.factorThroughQuotient_unique
    (I : Submodule R M) (f : M →ₗ[R] N)
    (hf : ∀ x, x ∈ I → f x = 0)
    (g : M ⧸ I →ₗ[R] N)
    (hg : ∀ x, g (Submodule.mkQ I x) = f x) :
    g = LinearMap.factorThroughQuotient I f hf := by
  apply LinearMap.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro y
  exact hg y

end DRW
