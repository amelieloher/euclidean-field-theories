module

public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.Foundations.Convergence.WeakConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The correlations of `X_v(0)` and `X_w(t)`

If the fourth moments of the spins are bounded at all times, then `𝔼[X_v(0)X_w(t)] = ∑_{x,y} v(x) w(y) 𝔼[φ(0,x)φ(t,y)]` for `v, w ∈ ℓ¹(ℤ³)` (`hasPathCorr`, `pathCorr_eq`), and this
number is continuous along weakly converging laws of paths with one bound for the moments (`tendsto_pathCorr`). This is the end of Step 3 of the proof of Proposition 15.6
(`paper/phi44eps.tex`, line 5712).
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs.TorusLimit

/-- The fourth moments of all spins at all times are at most `M`. -/
@[expose] def FourthMomentsLe (Q : Measure C(ℝ≥0, Field)) (M : ℝ) : Prop :=
  ∀ (t : ℝ≥0) (x : Site), Integrable (fun u : C(ℝ≥0, Field) => u t x ^ 4) Q ∧ ∫ u, u t x ^ 4 ∂Q ≤ M

private theorem continuous_spin (t : ℝ≥0) (x : Site) : Continuous fun u : C(ℝ≥0, Field) => u t x :=
  (continuous_apply x).comp (continuous_eval_const t)

variable {Q : Measure C(ℝ≥0, Field)} {M : ℝ}

/-- The squares of the products of two spins. -/
private theorem sq_product (h : FourthMomentsLe Q M) (s t : ℝ≥0) (x y : Site) :
    Integrable (fun u : C(ℝ≥0, Field) => (u s x * u t y) ^ 2) Q ∧ ∫ u, (u s x * u t y) ^ 2 ∂Q ≤ M := by
  have hle : ∀ u : C(ℝ≥0, Field), (u s x * u t y) ^ 2 ≤ (u s x ^ 4 + u t y ^ 4) / 2 := fun u => by nlinarith only [sq_nonneg (u s x ^ 2 - u t y ^ 2)]
  have hi := ((h s x).1.add (h t y).1).div_const 2
  have hi' : Integrable (fun u : C(ℝ≥0, Field) => (u s x * u t y) ^ 2) Q := by
    refine hi.mono' (((continuous_spin s x).mul (continuous_spin t y)).pow 2).measurable.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle u
  refine ⟨hi', (integral_mono hi' hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (h s x).1 (h t y).1]
  linarith only [(h s x).2, (h t y).2]

private theorem product [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (s t : ℝ≥0) (x y : Site) :
    Integrable (fun u : C(ℝ≥0, Field) => u s x * u t y) Q ∧ ∫ u, ‖u s x * u t y‖ ∂Q ≤ 1 + M := by
  have h2 := sq_product h s t x y
  have hi := (integrable_const (1 : ℝ)).add h2.1
  have hle : ∀ u : C(ℝ≥0, Field), ‖u s x * u t y‖ ≤ 1 + (u s x * u t y) ^ 2 := fun u => by
    rw [Real.norm_eq_abs, ← sq_abs (u s x * u t y)]
    nlinarith only [sq_nonneg (|u s x * u t y| - 1), abs_nonneg (u s x * u t y)]
  have hi' : Integrable (fun u : C(ℝ≥0, Field) => u s x * u t y) Q :=
    hi.mono' ((continuous_spin s x).mul (continuous_spin t y)).measurable.aestronglyMeasurable (.of_forall hle)
  refine ⟨hi', (integral_mono hi'.norm hi hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h2.1, integral_const, probReal_univ, one_smul]
  linarith only [h2.2]

/-- The first absolute moments. -/
theorem lintegral_spin_le [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (t : ℝ≥0) (x : Site) : ∫⁻ u, ‖u t x‖ₑ ∂Q ≤ ENNReal.ofReal (1 + M) := by
  have hi := (integrable_const (1 : ℝ)).add (h t x).1
  have hle : ∀ u : C(ℝ≥0, Field), ‖u t x‖ ≤ 1 + u t x ^ 4 := fun u => by
    rw [Real.norm_eq_abs, show u t x ^ 4 = |u t x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
    nlinarith only [sq_nonneg (|u t x| - 1), sq_nonneg (|u t x| ^ 2 - 1), abs_nonneg (u t x)]
  have h0 : ∀ u : C(ℝ≥0, Field), 0 ≤ 1 + u t x ^ 4 := fun u => (norm_nonneg _).trans (hle u)
  calc ∫⁻ u, ‖u t x‖ₑ ∂Q ≤ ∫⁻ u, ENNReal.ofReal (1 + u t x ^ 4) ∂Q := lintegral_mono fun u => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hle u)
    _ = ENNReal.ofReal (∫ u, (1 + u t x ^ 4) ∂Q) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_add (integrable_const _) (h t x).1, integral_const, probReal_univ, one_smul]
        linarith only [(h t x).2]

private theorem ae_summable [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) {v : Field} (hv : Summable fun x => |v x|) (t : ℝ≥0) :
    ∀ᵐ u ∂Q, Summable fun x => |v x * u t x| := by
  have hm : ∀ x, Measurable fun u : C(ℝ≥0, Field) => ‖v x * u t x‖ₑ := fun x => ((continuous_spin t x).const_mul _).measurable.enorm
  have h1 : ∫⁻ u, ∑' x, ‖v x * u t x‖ₑ ∂Q < ⊤ := by
    rw [lintegral_tsum fun x => (hm x).aemeasurable]
    calc ∑' x, ∫⁻ u, ‖v x * u t x‖ₑ ∂Q ≤ ∑' x, ENNReal.ofReal |v x| * ENNReal.ofReal (1 + M) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          simp only [enorm_mul]
          rw [lintegral_const_mul' _ _ enorm_ne_top, Real.enorm_eq_ofReal_abs]
          gcongr
          exact lintegral_spin_le h t x
      _ < ⊤ := by
          rw [ENNReal.tsum_mul_right]
          exact ENNReal.mul_lt_top hv.tsum_ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) h1.ne] with u hu
  refine (ENNReal.summable_toReal hu.ne).congr fun x => ?_
  rw [toReal_enorm, Real.norm_eq_abs]

variable {v w : Field}

private theorem term_eq (u : C(ℝ≥0, Field)) (t : ℝ≥0) (p : Site × Site) :
    v p.1 * u 0 p.1 * (w p.2 * u t p.2) = v p.1 * w p.2 * (u 0 p.1 * u t p.2) := by ring

private theorem summable_terms [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) (t : ℝ≥0) :
    (∀ p : Site × Site, Integrable (fun u : C(ℝ≥0, Field) => v p.1 * u 0 p.1 * (w p.2 * u t p.2)) Q) ∧
      Summable fun p : Site × Site => ∫ u, ‖v p.1 * u 0 p.1 * (w p.2 * u t p.2)‖ ∂Q := by
  simp only [term_eq]
  refine ⟨fun p => (product h 0 t p.1 p.2).1.const_mul _, ?_⟩
  refine ((hv.mul_of_nonneg hw (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right (1 + M)).of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) fun p => ?_
  simp only [norm_mul (v p.1 * w p.2)]
  rw [integral_const_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (product h 0 t p.1 p.2).2 (by positivity)

private theorem ae_product [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) (t : ℝ≥0) :
    ∀ᵐ u ∂Q, fieldPairing v (u 0) * fieldPairing w (u t) = ∑' p : Site × Site, v p.1 * u 0 p.1 * (w p.2 * u t p.2) := by
  filter_upwards [ae_summable h hv 0, ae_summable h hw t] with u h1 h2
  exact tsum_mul_tsum_of_summable_norm h1 h2

/-- The correlation exists. -/
theorem hasPathCorr [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) (t : ℝ≥0) :
    HasPathCorr Q v w t := by
  refine ⟨(ae_summable h hv 0).and (ae_summable h hw t), ?_⟩
  obtain ⟨h1, h2⟩ := summable_terms h hv hw t
  have hfin : ∑' p : Site × Site, ∫⁻ u, ‖v p.1 * u 0 p.1 * (w p.2 * u t p.2)‖ₑ ∂Q < ⊤ := by
    simp only [← fun p => ofReal_integral_norm_eq_lintegral_enorm (h1 p)]
    exact h2.tsum_ofReal_lt_top
  have hm : ∀ {v : Field} (_ : Summable fun x => |v x|) (t : ℝ≥0), AEStronglyMeasurable (fun u : C(ℝ≥0, Field) => fieldPairing v (u t)) Q := fun {v} hv t => by
    refine (aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset Site)) (f := fun s u => ∑ x ∈ s, v x * u t x) (fun s => ?_) ?_).aestronglyMeasurable
    · exact (continuous_finsetSum s fun x _ => (continuous_spin t x).const_mul (v x)).measurable.aemeasurable
    · filter_upwards [ae_summable h hv t] with u hu
      exact hu.of_abs.hasSum
  refine ⟨(hm hv 0).mul (hm hw t), ?_⟩
  refine lt_of_le_of_lt ?_ hfin
  rw [← lintegral_tsum fun p => (h1 p).1.enorm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_product h hv hw t] with u hu
  rw [hu]
  exact enorm_tsum_le_tsum_enorm

/-- The correlation is the sum of the correlations of the spins. -/
private theorem pathCorr_eq [IsProbabilityMeasure Q] (h : FourthMomentsLe Q M) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) (t : ℝ≥0) :
    pathCorr Q v w t = ∑' p : Site × Site, v p.1 * w p.2 * ∫ u, u 0 p.1 * u t p.2 ∂Q := by
  obtain ⟨h1, h2⟩ := summable_terms h hv hw t
  rw [pathCorr, integral_congr_ae (ae_product h hv hw t), ← integral_tsum_of_summable_integral_norm h1 h2]
  simp only [term_eq, integral_const_mul]

/-- **The correlations converge.** -/
theorem tendsto_pathCorr {Qs : ℕ → ProbabilityMeasure C(ℝ≥0, Field)} {Q : ProbabilityMeasure C(ℝ≥0, Field)} (hlim : Tendsto Qs atTop (𝓝 Q))
    (hs : ∀ j, FourthMomentsLe (Qs j : Measure C(ℝ≥0, Field)) M) (h : FourthMomentsLe (Q : Measure C(ℝ≥0, Field)) M) (hv : Summable fun x => |v x|)
    (hw : Summable fun x => |w x|) (t : ℝ≥0) :
    Tendsto (fun j => pathCorr (Qs j : Measure C(ℝ≥0, Field)) v w t) atTop (𝓝 (pathCorr (Q : Measure C(ℝ≥0, Field)) v w t)) := by
  simp only [fun j => pathCorr_eq (hs j) hv hw t, pathCorr_eq h hv hw t]
  refine tendsto_tsum_of_dominated_convergence (bound := fun p : Site × Site => |v p.1| * |w p.2| * (1 + M))
    ((hv.mul_of_nonneg hw (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right (1 + M)) (fun p => ?_) (.of_forall fun j p => ?_)
  · refine Tendsto.const_mul _ (Convergence.tendsto_integral_of_sq_bound hlim ((continuous_spin 0 p.1).mul (continuous_spin t p.2)) (M := M) (.of_forall fun j => ?_) ?_)
    · exact sq_product (hs j) 0 t p.1 p.2
    · exact (sq_product h 0 t p.1 p.2).1
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (product (hs j) 0 t p.1 p.2).2) (by positivity)

end Phi44Eps.Proofs.TorusLimit
