import MyProject.dRW_LZ.VerschiebungQuotient

/-!
# The genuine Verschiebung map `V : previous level → overline U_{n+1}` (M5 finish)

`VgenClass` is defined on expressions.  Since `evalRaw` is surjective in every
degree, `V` descends to a well-defined family of maps on the whole previous
level.  No `sorry`.
-/

noncomputable section

universe u v

namespace DRW

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
variable (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))

/-- Choose a presenting expression for an element of the previous level. -/
noncomputable def chooseExpr (n i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    RawFormExpr p R S n i :=
  (evalRaw_surjective p hR hZ n i x).choose

theorem chooseExpr_spec (n i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    evalRaw p hR hZ n i (chooseExpr p hR hZ n i x) = x :=
  (evalRaw_surjective p hR hZ n i x).choose_spec

/-- The genuine Verschiebung `V : U_n i → overline U_{n+1} i`: take the
`V`-class of any presenting expression. -/
def verschiebungMap (n i : ℕ) :
    (rawPDLevel p hR hZ n).P i → (overlineLevel p hR hZ n).P i :=
  fun x => VgenClass p hR hZ n i (chooseExpr p hR hZ n i x)

/-- **Independence of the choice of presentation** (well-definedness of `V`). -/
theorem verschiebungMap_eq (n i : ℕ) (e : RawFormExpr p R S n i)
    (x : (rawPDLevel p hR hZ n).P i) (hx : evalRaw p hR hZ n i e = x) :
    verschiebungMap p hR hZ n i x = VgenClass p hR hZ n i e := by
  unfold verschiebungMap
  exact VgenClass_congr p hR hZ n i _ e
    (by show evalRaw p hR hZ n i (chooseExpr p hR hZ n i x)
              = evalRaw p hR hZ n i e
        rw [chooseExpr_spec, hx])

/-- **Additivity of `V`** in every degree. -/
theorem verschiebungMap_add (n i : ℕ) (x y : (rawPDLevel p hR hZ n).P i) :
    verschiebungMap p hR hZ n i (x + y)
      = verschiebungMap p hR hZ n i x + verschiebungMap p hR hZ n i y := by
  show verschiebungMap p hR hZ n i (x + y)
      = VgenClass p hR hZ n i (chooseExpr p hR hZ n i x)
        + VgenClass p hR hZ n i (chooseExpr p hR hZ n i y)
  -- Present x and y by expressions.
  have hx : evalRaw p hR hZ n i (chooseExpr p hR hZ n i x) = x := chooseExpr_spec p hR hZ n i x
  have hy : evalRaw p hR hZ n i (chooseExpr p hR hZ n i y) = y := chooseExpr_spec p hR hZ n i y
  have hsum : evalRaw p hR hZ n i (RawFormExpr.add (chooseExpr p hR hZ n i x)
      (chooseExpr p hR hZ n i y)) = x + y := by
    rw [evalRaw_add, hx, hy]
    rfl
  have hchoice : verschiebungMap p hR hZ n i (x + y)
      = VgenClass p hR hZ n i (RawFormExpr.add (chooseExpr p hR hZ n i x)
          (chooseExpr p hR hZ n i y)) :=
    verschiebungMap_eq p hR hZ n i (RawFormExpr.add (chooseExpr p hR hZ n i x)
      (chooseExpr p hR hZ n i y)) (x + y) hsum
  rw [hchoice]
  show (overlineQuotHom p hR hZ n).toFun i
      (evalRaw p hR hZ (n + 1) i (Vexpr p i (RawFormExpr.add
        (chooseExpr p hR hZ n i x) (chooseExpr p hR hZ n i y)))) =
    (overlineQuotHom p hR hZ n).toFun i (evalRaw p hR hZ (n + 1) i (Vexpr p i (chooseExpr p hR hZ n i x)))
      + (overlineQuotHom p hR hZ n).toFun i (evalRaw p hR hZ (n + 1) i (Vexpr p i (chooseExpr p hR hZ n i y)))
  have h1 := Vexpr_evalRaw_add p hR hZ n i (chooseExpr p hR hZ n i x) (chooseExpr p hR hZ n i y)
  rw [h1]
  exact (overlineQuotHom p hR hZ n).map_add _ _

end DRW

end
