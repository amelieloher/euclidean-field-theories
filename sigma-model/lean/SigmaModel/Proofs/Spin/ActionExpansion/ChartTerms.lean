module

public import SigmaModel.Proofs.Spin.ActionExpansion.Chart
public import SigmaModel.Proofs.Spin.ActionExpansion.Gram
public import SigmaModel.Proofs.Spin.ActionExpansion.GramCoordinates
import Mathlib.Tactic.Ring

/-!
# Chart action terms for SpinActionExpansion

L3322–L3326 and L3477 identify the kinetic scalar product, the normalized
observation mean, the relative tangent products, and the chart area.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J : Type} [Fintype J] {n : ℕ} {e : Sph n}

/-- The Gram entries of a family of tangents at the common pole. -/
@[expose] def tangentGram (u : J → Bg.SpinTangent e) : J × J → ℝ :=
  localGram (fun j => (u j : Amb n))

omit [Fintype J] in
theorem gramSpin_eq_graph_inner (u : J → Bg.SpinTangent e) (i j : J) :
    gramSpin i j (tangentGram u) =
      inner ℝ (Bg.spinGraphChart e (u i)) (Bg.spinGraphChart e (u j)) := by
  rw [graphChart_inner]
  simp only [gramSpin, tangentGram, localGram, graphInner, chartHeight, real_inner_self_eq_norm_sq]

theorem gramObservation_eq_graph_mean (u : J → Bg.SpinTangent e) (w : J → ℝ) (i : J) :
    let q := fun j => Bg.spinGraphChart e (u j)
    let mean := ∑ j, w j • q j
    gramObservation w i (tangentGram u) =
      1 - inner ℝ (q i) (‖mean‖⁻¹ • mean) := by
  intro q mean
  have hnum : (∑ j, w j * gramSpin i j (tangentGram u)) = inner ℝ (q i) mean := by
    simp [mean, q, gramSpin_eq_graph_inner, inner_sum, real_inner_smul_right]
  have hden : (∑ ij : J × J, w ij.1 * w ij.2 * gramSpin ij.1 ij.2 (tangentGram u)) =
      ‖mean‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Fintype.sum_prod_type]
    simp only [mean, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      gramSpin_eq_graph_inner, q]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (q b) (q a)]
    ring
  change 1 - (∑ j, w j * gramSpin i j (tangentGram u)) /
      Real.sqrt (∑ ij : J × J, w ij.1 * w ij.2 * gramSpin ij.1 ij.2 (tangentGram u)) = _
  rw [hnum, hden, Real.sqrt_sq (norm_nonneg _), real_inner_smul_right, div_eq_inv_mul]

private theorem inner_projected {q : Sph n} (u v : Amb n) :
    inner ℝ (Bg.spinProj q u) (Bg.spinProj q v) =
      inner ℝ u v - inner ℝ (q : Amb n) u * inner ℝ (q : Amb n) v := by
  simp only [Bg.spinProj, inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [real_inner_comm (q : Amb n) u]
  ring

omit [Fintype J] in
theorem gramRelative_eq_graph_proj (u : J → Bg.SpinTangent e)
    (o i j : J) (ho : ‖u o‖ ≤ 1) :
    let q := fun j => Bg.spinGraphChart e (u j)
    gramRelative o i j (tangentGram u) =
      inner ℝ (Bg.spinProj (q o) (q i)) (Bg.spinProj (q o) (q j)) := by
  intro q
  let spin : Sph n := ⟨q o, graphChart_mem_sphere e _ ho⟩
  change _ = inner ℝ (Bg.spinProj spin (q i)) (Bg.spinProj spin (q j))
  rw [inner_projected]
  simp only [gramRelative, gramSpin_eq_graph_inner, q, spin]

end

end SigmaModel.SpinActionExpansion
