module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Exponential
import YMFlow.Lib.Taylor.Taylor02

public section

open scoped ENNReal NNReal

namespace YMFlow.M1.GradInv

open _root_.YMFlow

variable {N : ℕ}

theorem proof : ∀ (N : ℕ), _root_.YMFlow.GradInv.Stmt N := by
  intro N d ν hν P hP A hA
  obtain ⟨K, q, hK, hAK⟩ := Lib.Taylor.growsPoly_nonneg hA
  refine ⟨Lib.Taylor.absConv_of_bound P ν hν hP A K q hK hAK, fun hV ψ hψ => ?_⟩
  obtain ⟨C, q', hC⟩ := hψ
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hψ : ∀ x, ‖ψ x‖ ≤ max C 0 * (1 + (pdist x 0 : ℝ)) ^ q' := fun x =>
    (hC x).trans (by gcongr; exact le_max_left _ _)
  refine ⟨Lib.Taylor.absConv_of_bound P ν hν hP _ (K + 2 * 2 ^ q' * max C 0) (max q q') (by positivity)
    (fun e => Lib.Taylor.add_bound hK (by positivity) hAK (Lib.Taylor.grad_bound ψ _ hC0 q' hψ) e), ?_⟩
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Lib.Taylor.tsum_eq P ν hν hP hV A K q hK hAK ψ _ q' hC0 hψ l

end YMFlow.M1.GradInv
