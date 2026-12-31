module

public import SigmaModel.Statements.Stiff.Inverse
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Inverse assembly, P2:L2507–2509,L2566–2569.
The finite-site Hilbert block bound is the Euclid weighted inverse with
the input source split into its ordered site tuples.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal NNReal

namespace SigmaModel

theorem conditionalInverseBound_of (existence : EuclidInverseExists.Stmt)
    (weighted : EuclidWeightedInverse.Stmt) {g : Grid} [PseudoMetricSpace g.X]
    {d : ℕ} (W : EuclidCoords g.X d → ℝ) (B : g.X → g.X → ℝ)
    (b γ a M rate C : ℝ) (hb : 0 < b) (hW : EuclidPotential W γ)
    (hR : EuclidRange W B a M) (hμ : IsProbabilityMeasure (euclidLaw b W))
    (hmetric : ∀ x y : g.X, dist x y = siteDist x y)
    (hL : 0 < g.L) (hr : rate / g.L ≤ euclidRate γ a M)
    (hC : 2 / γ ≤ C * (g.L : ℝ)^2) :
    ConditionalInverseBound b rate C W := by
  let _ := hμ
  intro j hj hj7 p hp f hf
  have hf₂ : ∀ A, MemLp (fun z => f z A) 2 (euclidLaw b W) := by
    intro A
    have h := (hf (fun k => (A k).1)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) (fun k => (A k).2))
    have hp₂ : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
    have h₂ := h.mono_exponent hp₂
    simpa [Function.comp_def, euclidBlock] using h₂
  obtain ⟨u,du,_,_,hu⟩ := existence d j γ b W hj hb hW f hf₂
  refine ⟨u,du,hu,?_⟩
  intro x
  obtain ⟨hx,hxu⟩ := weighted d j γ a M b W B hj hb hW hR f u du hu p hp hf x
  refine ⟨hx,hxu.trans ?_⟩
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hγ : 0 < γ := hW.1
  have hmass : 2 / ((j : ℝ)*γ) ≤ C*(g.L : ℝ)^2 := by
    apply le_trans _ hC
    gcongr
    simpa using mul_le_mul_of_nonneg_right hjr hγ.le
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
  have hmul : 0 ≤ C*(g.L : ℝ)^2 := (by positivity : 0 ≤ 2/γ).trans hC
  calc
    _ ≤ C*(g.L : ℝ)^2 * ∑ y,
        Real.exp (-euclidRate γ a M * euclidDist x y) *
          euclidLp (euclidLaw b W) p (fun z => euclidBlock (f z) y) := by
        gcongr
        exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hmul
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      apply Real.exp_le_exp.mpr
      rw [euclidDist]
      simp only [hmetric]
      have hsum : 0 ≤ ∑ k, (siteDist (x k) (y k) : ℝ) := by positivity
      have hh := mul_le_mul_of_nonneg_right hr hsum
      convert neg_le_neg hh using 1 <;> ring

end SigmaModel
