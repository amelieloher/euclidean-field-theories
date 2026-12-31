module

public import SigmaModel.Statements.FieldLocal.Topology
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# `FieldCutoffExhaustion` (L8309)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

theorem FieldCutoffExhaustion.proof : FieldCutoffExhaustion.Stmt := by
  let b (j : ℕ) : ContDiffBump (0 : E2) :=
    ⟨(j : ℝ) + 1, (j : ℝ) + 2, by positivity, by linarith⟩
  have hs (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun x => ((b j x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b j).contDiff
  have hc (j : ℕ) : HasCompactSupport (fun x => ((b j x : ℝ) : ℂ)) :=
    (b j).hasCompactSupport.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  let χ (j : ℕ) : 𝓢(E2, ℂ) := (hc j).toSchwartzMap (hs j)
  have hχ (j : ℕ) (x : E2) : χ j x = ((b j x : ℝ) : ℂ) := rfl
  have hone (j : ℕ) (x : E2) (hx : ‖x‖ ≤ (j : ℝ) + 1) : χ j x = 1 := by
    rw [hχ, (b j).one_of_mem_closedBall (by simpa [b] using hx)]; simp
  refine ⟨χ, ⟨fun j => hc j, fun j x => by rw [hχ]; simp, ?_, ?_⟩⟩
  · intro i j hij x hx
    have hx' : x ∈ Metric.closedBall (0 : E2) ((i : ℝ) + 2) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall hx
      intro y hy
      by_contra hne
      apply hy
      have : (b i) y = 0 := (b i).zero_of_le_dist (by
        simp only [Metric.mem_closedBall, not_le] at hne
        exact hne.le)
      rw [hχ, this]; simp
    apply hone
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    linarith
  · intro K hK
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_ge C
    filter_upwards [eventually_ge_atTop N] with j hj x hx
    apply hone
    have : (N : ℝ) ≤ j := by exact_mod_cast hj
    linarith [hC x hx]

end SigmaModel
