module

public import SigmaModel.Statements.FieldLimit.Mesh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-! # Assembly of the scalar mesh estimates (L8205–L8234). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {d : ℕ}

private theorem fourth_point (x : Amb d) :
    ‖x‖ ^ 4 ≤ (d : ℝ) * ∑ i, x i ^ 4 := by
  have hs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun i => (x i) ^ 2)
  simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul] at hs
  rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using hs

/-- Coordinate fourth moments suffice for the Euclidean fourth moment. -/
theorem vector_fourth_limit (X : (m : ℕ) → Fin (m + 1) → Ω → Amb d)
    (hi : ∀ m k i, Integrable (fun o => X m k o i ^ 4) P)
    (hl : ∀ i, Tendsto (fun m => ∑ k, ∫ o, X m k o i ^ 4 ∂P) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ k, ∫⁻ o, ‖X m k o‖ₑ ^ 4 ∂P) atTop (𝓝 0) := by
  let b (m : ℕ) := (d : ℝ) * ∑ i : Fin d, ∑ k, ∫ o, X m k o i ^ 4 ∂P
  have hlim : Tendsto b atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hl i)
    simpa [b] using h.const_mul (d : ℝ)
  have hb : Tendsto (fun m => ENNReal.ofReal (b m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro m
  have hk (k : Fin (m + 1)) :
      (∫⁻ o, ‖X m k o‖ₑ ^ 4 ∂P) ≤
        ENNReal.ofReal ((d : ℝ) * ∑ i, ∫ o, X m k o i ^ 4 ∂P) := by
    calc
      _ ≤ ∫⁻ o, ENNReal.ofReal ((d : ℝ) * ∑ i, X m k o i ^ 4) ∂P :=
        lintegral_mono fun o => by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (fourth_point _)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_finsetSum _ fun i _ => hi m k i).const_mul _)
          (.of_forall fun _ => by positivity), integral_const_mul,
          integral_finsetSum _ fun i _ => hi m k i]
  calc
    _ ≤ ∑ k, ENNReal.ofReal ((d : ℝ) * ∑ i, ∫ o, X m k o i ^ 4 ∂P) :=
      Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal (b m) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      rw [← Finset.mul_sum, ← Finset.sum_comm]

private theorem hs_point (M : Matrix (Fin d) (Fin d) ℝ) :
    Bg.completionHS M ≤ ∑ i, ∑ j, |M i j| := by
  unfold Bg.completionHS
  have h := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := (Finset.univ : Finset (Fin d × Fin d)))
    (f := fun ij => |M ij.1 ij.2|) (fun _ _ => abs_nonneg _)
  simp only [sq_abs, Fintype.sum_prod_type] at h
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h⟩

/-- Entrywise mean absolute errors suffice for the Hilbert–Schmidt limit. -/
theorem matrix_error_limit (M : (m : ℕ) → Fin (m + 1) → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hi : ∀ m k i j, Integrable (fun o => |M m k o i j|) P)
    (hl : ∀ i j, Tendsto (fun m => ∑ k, ∫ o, |M m k o i j| ∂P) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS (M m k o)) ∂P)
      atTop (𝓝 0) := by
  let b (m : ℕ) := ∑ i : Fin d, ∑ j : Fin d, ∑ k, ∫ o, |M m k o i j| ∂P
  have hlim : Tendsto b atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      tendsto_finsetSum Finset.univ (fun j _ => hl i j))
    simpa [b] using h
  have hb : Tendsto (fun m => ENNReal.ofReal (b m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le) ?_
  intro m
  have hk (k : Fin (m + 1)) :
      (∫⁻ o, ENNReal.ofReal (Bg.completionHS (M m k o)) ∂P) ≤
        ENNReal.ofReal (∑ i, ∑ j, ∫ o, |M m k o i j| ∂P) := by
    calc
      _ ≤ ∫⁻ o, ENNReal.ofReal (∑ i, ∑ j, |M m k o i j|) ∂P :=
        lintegral_mono fun o => ENNReal.ofReal_le_ofReal (hs_point _)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi m k i j)
          (.of_forall fun _ => by positivity), integral_finsetSum _
          (fun i _ => integrable_finsetSum _ fun j _ => hi m k i j)]
        exact congrArg ENNReal.ofReal (Finset.sum_congr rfl (fun i _ =>
          integral_finsetSum _ fun j _ => hi m k i j))
  calc
    _ ≤ ∑ k, ENNReal.ofReal (∑ i, ∑ j, ∫ o, |M m k o i j| ∂P) :=
      Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal (b m) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end

end SigmaModel.FieldMeshCovarianceProof
