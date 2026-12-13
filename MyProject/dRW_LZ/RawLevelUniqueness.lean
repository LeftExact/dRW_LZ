import MyProject.dRW_LZ.RawPDLevel

namespace DRW

noncomputable section

universe v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]

@[irreducible] noncomputable def rawExactWedgeUniq
    (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (g : Fin (k + 1) → TruncatedWittVector p n S) :
    (rawPDLevel p hR hZ n).P (k + 1) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  exact exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
    (fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i))

/-! Raw-level uniqueness is isolated from the global assembly module so the
kernel checks these small universal-algebra facts without re-elaborating the
large induction/quotient construction at the same declaration boundary. -/

theorem rawLevelHom_degree_zero_unique
    (n : ℕ) (D : LevelDGA p S n)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (f g : LevelDGA.Hom (rawPDLevel p hR hZ n) D)
    (x : (rawPDLevel p hR hZ n).P 0) :
    f.toFun 0 x = g.toFun 0 x := by
  change TruncatedWittVector p n S at x
  let a : TruncatedWittVector p n S := x
  have hx : x = (rawPDLevel p hR hZ n).scalar a := by
    change a = a
    rfl
  rw [hx]
  rw [f.map_scalar, g.map_scalar]

theorem rawLevelHom_exact_one_unique
    (n : ℕ) (D : LevelDGA p S n)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (f g : LevelDGA.Hom (rawPDLevel p hR hZ n) D)
    (x : TruncatedWittVector p n S) :
    f.toFun 1 (rawExactWedgeUniq p n 0 hR hZ (fun _ => x)) =
      g.toFun 1 (rawExactWedgeUniq p n 0 hR hZ (fun _ => x)) := by
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let x0 : (rawPDLevel p hR hZ n).P 0 := by
    change TruncatedWittVector p n S
    exact x
  have hgen : rawExactWedgeUniq p n 0 hR hZ (fun _ => x) =
      (rawPDLevel p hR hZ n).d x0 := by
    unfold rawExactWedgeUniq
    change exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ => universalPDDerivation
          (TruncatedWittVector p n R)
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) x) =
      pdDeRhamDifferential
        (TruncatedWittVector p n R) (TruncatedWittVector p n S)
        (truncVerschiebungIdealPD (p := p) (S := S) n hZ) 0 x
    rw [pdDeRhamDifferential_zero]
  rw [hgen, f.map_d, g.map_d,
    rawLevelHom_degree_zero_unique n D hR hZ f g x0]

theorem rawExactWedge_split_head
    (n k : ℕ)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (g : Fin (k + 2) → TruncatedWittVector p n S) :
    rawExactWedgeUniq p n (k + 1) hR hZ g =
      (rawPDLevel p hR hZ n).mul
        (rawExactWedgeUniq p n 0 hR hZ (fun _ => g 0))
        (rawExactWedgeUniq p n k hR hZ (fun i => g i.succ)) := by
  unfold rawExactWedgeUniq
  letI : Algebra (TruncatedWittVector p n R)
      (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
  let v : Fin (k + 2) → PDDifferential
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) :=
    fun i => universalPDDerivation
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (g i)
  let tail : Fin (k + 1) → PDDifferential
      (TruncatedWittVector p n R)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ) :=
    fun i => v i.succ
  have hcons : Fin.cons (v 0) tail = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  change exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 2) v =
    pdOmegaMul (i := 1) (j := k + 1) (TruncatedWittVector p n R)
      (TruncatedWittVector p n S)
      (truncVerschiebungIdealPD (p := p) (S := S) n hZ)
      (exteriorPower.ιMulti (TruncatedWittVector p n S) 1
        (fun _ : Fin 1 => v 0))
      (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1) tail)
  rw [← hcons]
  exact (pdOmegaMul_ιMulti_one_left_public (A := TruncatedWittVector p n R)
    (B := TruncatedWittVector p n S)
    (γ := truncVerschiebungIdealPD (p := p) (S := S) n hZ)
    k (v 0) tail).symm

theorem LevelDGA.Hom.eq_on_wedges_of_split
    {n : ℕ} (C D : LevelDGA p S n)
    (wedge : ∀ k, (Fin (k + 1) → TruncatedWittVector p n S) → C.P (k + 1))
    (hsplit : ∀ k (a : Fin (k + 2) → TruncatedWittVector p n S),
      wedge (k + 1) a = C.mul (i := 1) (j := k + 1)
        (wedge 0 (fun _ => a 0))
        (wedge k (fun i => a i.succ)))
    (f g : LevelDGA.Hom C D)
    (hbase : ∀ a : Fin 1 → TruncatedWittVector p n S,
      f.toFun 1 (wedge 0 a) = g.toFun 1 (wedge 0 a))
    (k : ℕ) (a : Fin (k + 1) → TruncatedWittVector p n S) :
    f.toFun (k + 1) (wedge k a) = g.toFun (k + 1) (wedge k a) := by
  induction k with
  | zero => exact hbase a
  | succ k ih =>
      let head : C.P 1 := wedge 0 (fun _ => a 0)
      let tail : C.P (k + 1) := wedge k (fun i => a i.succ)
      have hhead : f.toFun 1 head = g.toFun 1 head := hbase (fun _ => a 0)
      have htail : f.toFun (k + 1) tail = g.toFun (k + 1) tail :=
        ih (fun i => a i.succ)
      calc
        f.toFun (k + 2) (wedge (k + 1) a) =
            f.toFun (k + 2)
              (C.mul (i := 1) (j := k + 1) head tail) :=
          congrArg (f.toFun (k + 2)) (hsplit k a)
        _ = D.mul (f.toFun 1 head) (f.toFun (k + 1) tail) :=
          f.map_mul head tail
        _ = D.mul (g.toFun 1 head) (g.toFun (k + 1) tail) :=
          congrArg₂ D.mul hhead htail
        _ = g.toFun (k + 2)
              (C.mul (i := 1) (j := k + 1) head tail) :=
          (g.map_mul head tail).symm
        _ = g.toFun (k + 2) (wedge (k + 1) a) :=
          congrArg (g.toFun (k + 2)) (hsplit k a).symm

theorem rawLevelHom_exactWedge_unique
    (n : ℕ) (D : LevelDGA p S n)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (f g : LevelDGA.Hom (rawPDLevel p hR hZ n) D)
    (k : ℕ) (a : Fin (k + 1) → TruncatedWittVector p n S) :
    f.toFun (k + 1) (rawExactWedgeUniq p n k hR hZ a) =
      g.toFun (k + 1) (rawExactWedgeUniq p n k hR hZ a) := by
  let C := rawPDLevel p hR hZ n
  let wedge : ∀ k, (Fin (k + 1) → TruncatedWittVector p n S) → C.P (k + 1) :=
    fun k a => rawExactWedgeUniq p n k hR hZ a
  have hsplit : ∀ j (b : Fin (j + 2) → TruncatedWittVector p n S),
      wedge (j + 1) b = C.mul (i := 1) (j := j + 1)
        (wedge 0 (fun _ => b 0)) (wedge j (fun i => b i.succ)) := by
    intro j b
    exact rawExactWedge_split_head n j hR hZ b
  have hbase : ∀ b : Fin 1 → TruncatedWittVector p n S,
      f.toFun 1 (wedge 0 b) = g.toFun 1 (wedge 0 b) := by
    intro b
    have hb : b = (fun _ : Fin 1 => b 0) := by
      funext i
      fin_cases i
      rfl
    rw [hb]
    exact rawLevelHom_exact_one_unique n D hR hZ f g (b 0)
  have hmain := LevelDGA.Hom.eq_on_wedges_of_split C D wedge hsplit f g hbase k a
  change f.toFun (k + 1) (wedge k a) = g.toFun (k + 1) (wedge k a)
  exact hmain

/-- Two maps out of the raw PD de Rham level are equal in every degree once
they agree on scalars. Positive degrees follow because exact wedges span. -/
theorem rawLevelHom_unique
    (n : ℕ) (D : LevelDGA p S n)
    (hR : ∀ m, Nat.Coprime p m → IsUnit (m : R))
    (hZ : ∀ m, Nat.Coprime p m → IsUnit (m : S))
    (f g : LevelDGA.Hom (rawPDLevel p hR hZ n) D)
    (i : ℕ) (x : (rawPDLevel p hR hZ n).P i) :
    f.toFun i x = g.toFun i x := by
  cases i with
  | zero => exact rawLevelHom_degree_zero_unique n D hR hZ f g x
  | succ k =>
      letI : Algebra (TruncatedWittVector p n R)
          (TruncatedWittVector p n S) := truncatedWittAlg p hR hZ n
      let G : Set ((rawPDLevel p hR hZ n).P (k + 1)) :=
        Set.range (rawExactWedgeUniq p n k hR hZ)
      have hspan : Submodule.span (TruncatedWittVector p n S) G = ⊤ := by
        have hG : G = Set.range (fun a : Fin (k + 1) → TruncatedWittVector p n S =>
            (exteriorPower.ιMulti (TruncatedWittVector p n S) (k + 1)
              (fun j => universalPDDerivation
                (TruncatedWittVector p n R)
                (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (a j)) :
              PDOmega (TruncatedWittVector p n R) (TruncatedWittVector p n S)
                (truncVerschiebungIdealPD (p := p) (S := S) n hZ) (k + 1))) := by
          ext y
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨a, by unfold rawExactWedgeUniq; rfl⟩
          · rintro ⟨a, rfl⟩
            exact ⟨a, by unfold rawExactWedgeUniq; rfl⟩
        rw [hG]
        exact @span_pdOmega_exact_eq_top
          (TruncatedWittVector p n R) (TruncatedWittVector p n S)
          _ _ (truncatedWittAlg p hR hZ n) _
          (truncVerschiebungIdealPD (p := p) (S := S) n hZ) k
      let P : (rawPDLevel p hR hZ n).P (k + 1) → Prop :=
        fun y => f.toFun (k + 1) y = g.toFun (k + 1) y
      have hgen : ∀ y ∈ G, P y := by
        rintro y ⟨a, rfl⟩
        exact rawLevelHom_exactWedge_unique n D hR hZ f g k a
      have hzero : P 0 := by
        dsimp [P]
        rw [f.map_zero, g.map_zero]
      have hadd : ∀ y z (_ : y ∈ Submodule.span (TruncatedWittVector p n S) G)
          (_ : z ∈ Submodule.span (TruncatedWittVector p n S) G),
          P y → P z → P (y + z) := by
        intro y z _ _ hy hz
        dsimp [P] at hy hz ⊢
        rw [f.map_add, g.map_add, hy, hz]
      have hsmul : ∀ (c : TruncatedWittVector p n S) y
          (_ : y ∈ Submodule.span (TruncatedWittVector p n S) G),
          P y → P (c • y) := by
        intro c y _ hy
        dsimp [P] at hy ⊢
        rw [f.map_smul, g.map_smul, hy]
      have hx : x ∈ (⊤ : Submodule (TruncatedWittVector p n S)
          ((rawPDLevel p hR hZ n).P (k + 1))) := trivial
      have hx' : x ∈ Submodule.span (TruncatedWittVector p n S) G := by
        rw [hspan]
        exact hx
      exact Submodule.span_induction (p := fun y _ => P y)
        hgen hzero hadd hsmul hx'

end
end DRW
