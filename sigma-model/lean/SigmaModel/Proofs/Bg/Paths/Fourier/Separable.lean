module

public import SigmaModel.Statements.Bg.Paths.NegativeSobolev
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # FourierSpaceSeparable
Separability of the Fourier state space for the paths in L8293–L8297.
-/

public section

namespace SigmaModel.Bg

theorem FourierSpaceSeparable.proof : FourierSpaceSeparable.Stmt := by
  intro n
  classical
  let b : (Fin 2 → ℤ) × Fin n → FourierSpace n :=
    fun k => lp.single 2 k.1 (EuclideanSpace.single k.2 1)
  let V := Submodule.span ℂ (Set.range b)
  have sep : TopologicalSpace.IsSeparable (V : Set (FourierSpace n)) :=
    (Set.countable_range b).isSeparable.span
  have hs (k : Fin 2 → ℤ) (v : EuclideanSpace ℂ (Fin n)) :
      lp.single 2 k v ∈ V := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v]
    change lp.lsingle (𝕜 := ℂ) 2 k _ ∈ V
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    change _ ∈ Submodule.span ℂ (Set.range b)
    apply Submodule.subset_span
    exact ⟨(k, j), by simp [b]⟩
  have hd : closure (V : Set (FourierSpace n)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) z) ?_
    exact Filter.Eventually.of_forall fun I => Submodule.sum_mem _ fun k _ => hs k (z k)
  exact TopologicalSpace.isSeparable_univ_iff.mp (hd ▸ sep.closure)

end SigmaModel.Bg
