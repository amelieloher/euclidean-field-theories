module

public import SigmaModel.Defs.Exp.Selections

/-! Finite coefficient fibers of the mask-change join (L7023–L7028). -/

public section

namespace SigmaModel

open Classical Bg.Polymer Finset

variable {G I : Type}

/-- All the terms contributing to one joined key lie in a finite family, provided
the mask-change supports have finite fibers over finite regions. -/
theorem joinCover_finite_fiber (supp : I → Finset G)
    (hf : ∀ P : Finset G, {l | supp l ⊆ P}.Finite)
    (P : Finset G) (J : Finset (EdgeOf G)) :
    {E : Finset (I ⊕ Selections.CorrKey G) |
      supportUnion (Sum.elim supp Prod.fst) E = P ∧
        E.toRight.biUnion Prod.snd = J}.Finite := by
  classical
  let A := (hf P).toFinset
  let B := P.powerset ×ˢ J.powerset
  let C := A.disjSum B
  apply (C.powerset.finite_toSet).subset
  intro E hE
  change E ∈ C.powerset
  rw [Finset.mem_powerset]
  intro x hx
  have hsub : Sum.elim supp Prod.fst x ⊆ P := by
    intro y hy
    rw [← hE.1]
    exact Finset.mem_biUnion.mpr ⟨x, hx, hy⟩
  cases x with
  | inl l =>
    apply Finset.mem_disjSum.mpr
    left
    exact ⟨l, (Set.Finite.mem_toFinset (hf P)).mpr hsub, rfl⟩
  | inr a =>
    apply Finset.mem_disjSum.mpr
    right
    refine ⟨a, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩, rfl⟩
    apply Finset.mem_powerset.mpr
    intro y hy
    rw [← hE.2]
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_toRight.mpr hx, hy⟩

/-- The coefficient of the signed join can be computed by a finite sum on a fixed key,
without a convergence assumption on the factors. -/
theorem joinCover_eq_finite_sum {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (supp : I → Finset G) (hf : ∀ P : Finset G, {l | supp l ⊆ P}.Finite)
    (K : WeightFamily 𝕜 n G) (D : I → Config G n → 𝕜)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) :
    joinCover K supp D P J V =
      ∑ E ∈ (joinCover_finite_fiber supp hf P J).toFinset,
        joinCoverSummand K supp D P J E V := by
  classical
  unfold joinCover
  apply tsum_eq_sum
  intro E hE
  unfold joinCoverSummand
  split
  · rename_i h
    exact (hE ((Set.Finite.mem_toFinset _).mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)).elim
  · rfl

end SigmaModel
