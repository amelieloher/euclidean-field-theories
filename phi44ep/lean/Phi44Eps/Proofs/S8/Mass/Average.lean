module

public import Phi44Eps.Proofs.S8.Mass.Response
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S7.Series.Kernel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral of the response over the length of the insertion

Paper `paper/phi44eps.tex`, lines 2360 and 2380: the sum over `i` of `𝒯(i) ∫_{R_*}^R α d_r K_r(i) dr/r` is `χ_R ∫_{R_*}^R θ_{r,R} dr/r`. On the compact interval the kernels are at most `C e^{-|i|}`, so the series converges
uniformly, `r ↦ θ_{r,R}` is continuous, and sum and integral may be interchanged.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

variable {ε : ℝ} {g : ℝ≥0∞} {lam R₀ R : ℝ}

private theorem continuousOn_term (ε : ℝ) (h0 : 0 < R₀) (i : Site) : ContinuousOn (fun r => flowKernel ε r i / r) (Set.Icc R₀ R) := by
  have hne (r : ℝ) (hr : r ∈ Set.Icc R₀ R) : r ≠ 0 := (h0.trans_le hr.1).ne'
  have h1 : ContinuousOn (cutMass ε) (Set.Icc R₀ R) := by
    unfold cutMass
    exact (continuousOn_id.rpow_const fun r hr => Or.inl (hne r hr)).div_const _
  have h2 : ContinuousOn (fun r => smoothingKernel r i) (Set.Icc R₀ R) := ((Kernels.continuous_heatKernel i).comp (continuous_pow 2)).continuousOn
  exact ((continuousOn_const.mul h1).mul h2).div continuousOn_id hne

theorem response_average (hp : IsFlowParam ε g lam) (h0 : 1 ≤ R₀) (hR : R₀ ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hX : 0 < cutChi ε g lam R) :
    IntervalIntegrable (fun r => response ε g lam R r / r) volume R₀ R ∧
    HasSum (fun i => (∫ r in R₀..R, flowKernel ε r i / r) * pairSum ε g lam R i) ((∫ r in R₀..R, response ε g lam R r / r) * cutChi ε g lam R) := by
  have hR0 : 0 < R₀ := one_pos.trans_le h0
  have hR1 := hR0.trans_le hR
  have hT := pairSum_nonneg hp hR1 hχ
  obtain ⟨C, hC, hQ⟩ := FlowSeries.exists_flowKernel_le (range hp) hR0 R
  have hexp : Summable fun i : Site => Real.exp (-siteNorm i) := by
    refine (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top one_pos).ne).congr fun x => ?_
    rw [one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hu := (hexp.mul_left C).mul_right (cutChi ε g lam R ^ 2)
  have hb (i : Site) (r : ℝ) (hr : r ∈ Set.Icc R₀ R) : ‖flowKernel ε r i / r * pairSum ε g lam R i‖ ≤ C * Real.exp (-siteNorm i) * cutChi ε g lam R ^ 2 := by
    have hr1 := h0.trans hr.1
    have h1 := FlowSeries.flowKernel_nonneg (range hp) (one_pos.trans_le hr1) i
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h1 (zero_le_one.trans hr1)) (hT i))]
    exact mul_le_mul ((div_le_self h1 hr1).trans (hQ r hr i)) (pairSum_le hp hR1 hχ i) (hT i) (mul_nonneg hC (Real.exp_pos _).le)
  have hs (r : ℝ) (hr : r ∈ Set.Icc R₀ R) : HasSum (fun i => flowKernel ε r i / r * pairSum ε g lam R i) (response ε g lam R r / r * cutChi ε g lam R) := by
    have h1 := (hasSum_response hp (hR0.trans_le hr.1) hR1 hχ hX).div_const r
    rw [mul_div_right_comm] at h1
    exact h1.congr_fun fun i => (mul_div_right_comm _ _ _).symm
  have hc (i : Site) : ContinuousOn (fun r => flowKernel ε r i / r * pairSum ε g lam R i) (Set.Icc R₀ R) := (continuousOn_term ε hR0 i).mul continuousOn_const
  have hcont : ContinuousOn (fun r => response ε g lam R r / r) (Set.Icc R₀ R) := by
    refine ((continuousOn_tsum hc hu fun i r hr => hb i r hr).div_const (cutChi ε g lam R)).congr fun r hr => ?_
    change _ = (∑' i, flowKernel ε r i / r * pairSum ε g lam R i) / cutChi ε g lam R
    rw [(hs r hr).tsum_eq, mul_div_cancel_right₀ _ hX.ne']
  refine ⟨hcont.intervalIntegrable_of_Icc hR, ?_⟩
  have hsub : Set.uIoc R₀ R ⊆ Set.Icc R₀ R := by
    rw [Set.uIoc_of_le hR]
    exact Set.Ioc_subset_Icc_self
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := R₀) (b := R) (F := fun i r => flowKernel ε r i / r * pairSum ε g lam R i)
    (f := fun r => response ε g lam R r / r * cutChi ε g lam R) (fun i _ => C * Real.exp (-siteNorm i) * cutChi ε g lam R ^ 2)
    (fun i => ((hc i).mono hsub).aestronglyMeasurable measurableSet_uIoc) (fun i => .of_forall fun r hr => hb i r (hsub hr)) (.of_forall fun _ _ => hu)
    intervalIntegrable_const (.of_forall fun r hr => hs r (hsub hr))
  simpa only [intervalIntegral.integral_mul_const] using h

end Phi44Eps.Proofs.InsertionMass
