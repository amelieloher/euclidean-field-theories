module

public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.M3.Proofs.Graphs.PairAlg
public import YMFlow.M3.Proofs.Graphs.Conds
public import YMFlow.Lib.Graphs.RAA3

/-!
# x.graphs, stage 4d: the matrices of `𝒟` and of the inverses at `t = 0`

`Fw`, `Gw` the weighted field and gauge labels; `mD` the matrix of `𝒟` on the internal functions (`fineD`), `mJ` of the
identity on them, `mq` the projection on the links of the tree, `mS0` the inverse of `𝒟*𝒟` at `t = 0` (`Cel.invO` at the
flat field) and `mL0` the inverse of `𝒟` on the tree there (`Cel.invT`). `mS`, `mL` are the inverses at all orders.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

variable {N : ℕ}

/-! ## Locality from the decay in the distance of the points -/

/-! ## `𝒟` -/

/-! ## Projections on labels -/

/-! ## The matrices -/

variable (b : ℕ) (X : Lie N)

theorem mJ_lab : (mJ N b).m = tl (intOne (N := N) b).lab := by
  funext φ ψ
  obtain ⟨x, α⟩ := φ
  obtain ⟨y, β⟩ := ψ
  refine T3.ext fun n => ?_
  have e1 : (mJ N b).m (x, α) (y, β) = if ((x, α) : GLab N) = (y, β) ∧ ¬ InCoarseZ b x then (1 : T3) else 0 :=
    ite_cg Iff.rfl rfl
  have e2 : tl (intOne (N := N) b).lab (x, α) (y, β) n =
      (if n = 0 ∧ x = y ∧ ¬ InCoarseZ b x then (1 : LieEnd N) else 0) α β := rfl
  rw [e2]
  refine (congrArg (fun a : T3 => a n) e1).trans ?_
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : InCoarseZ b x
    · simp [h2]
    · by_cases h3 : α = β
      · subst h3; fin_cases n <;> simp [h2] <;> rfl
      · fin_cases n <;> simp [h2, h3]
  · simp [h1]

theorem mD_lab : (mD b X).m = tl (fineD b X).lab := rfl

end YMFlow.M3.Proofs.Graphs
