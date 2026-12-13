import dRW_LZ.RelativeDRWInitialConstruction

namespace DRW

noncomputable section

universe v w

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/- A finite stage records only the finite list of level DGAs and the adjacent
   maps.  It involves no inverse limit and no initiality. -/
structure FiniteFVStage (n : ℕ) where
  level : ∀ k : Fin (n + 1), LevelDGA.{v, w} p S k.1
  /-- The raw presentation at each finite level, through which the tower maps
      factor via the two quotients. -/
  raw : ∀ k : Fin (n + 1), LevelDGA.{v, w} p S k.1
  factor : ∀ k : Fin (n + 1), LevelDGA.Hom (raw k) (level k)
  factor_surjective : ∀ k i, Function.Surjective ((factor k).toFun i)
  restriction : ∀ (k : Fin n),
    LevelDGA.CrossLevelHom (level k.succ) (level k.castSucc)
  frobenius : ∀ (k : Fin n),
    LevelDGA.FrobeniusCrossAlgebraMap (level k.succ) (level k.castSucc)
  verschiebung : ∀ (k : Fin n) (i : ℕ),
    (level k.castSucc).P i → (level k.succ).P i
  V_add : ∀ (k : Fin n) (i : ℕ) (x y : (level k.castSucc).P i),
    verschiebung k i (x + y) = verschiebung k i x + verschiebung k i y
  FV : ∀ (k : Fin n) (i : ℕ) (x : (level k.castSucc).P i),
    (frobenius k).toFun i (verschiebung k i x) =
      (p : TruncatedWittVector p k.castSucc S) • x
  FdV : ∀ (k : Fin n) (i : ℕ) (x : (level k.castSucc).P i),
    (frobenius k).toFun (i + 1)
        ((level k.succ).d (verschiebung k i x)) =
      (level k.castSucc).d x
  proj : ∀ (k : Fin n) {i j : ℕ}
      (x : (level k.castSucc).P i) (y : (level k.succ).P j),
    verschiebung k (j + i)
        ((level k.castSucc).mul x ((frobenius k).toFun j y)) =
      (level k.succ).mul (verschiebung k i x) y

/- The zero-edge stage has no adjacent maps. -/
def FiniteFVStage.zero (C : LevelDGA.{v, w} p S 0) :
  FiniteFVStage (p := p) (S := S) 0 where
  level := fun k => Fin.cases C (fun j => Fin.elim0 j) k
  raw := fun k => Fin.cases C (fun j => Fin.elim0 j) k
  factor := fun k => Fin.cases (LevelDGA.Hom.id C) (fun j => Fin.elim0 j) k
  factor_surjective := fun k => Fin.cases (fun _i => Function.surjective_id) (fun j => Fin.elim0 j) k
  restriction := fun k => Fin.elim0 k
  frobenius := fun k => Fin.elim0 k
  verschiebung := fun k => Fin.elim0 k
  V_add := fun k => Fin.elim0 k
  FV := fun k => Fin.elim0 k
  FdV := fun k => Fin.elim0 k
  proj := fun k => Fin.elim0 k

theorem FiniteFVStage.zero_level
    (C : LevelDGA.{v, w} p S 0) :
    (FiniteFVStage.zero (p := p) C).level ⟨0, by omega⟩ = C := by
  unfold FiniteFVStage.zero
  rfl

end
end DRW
