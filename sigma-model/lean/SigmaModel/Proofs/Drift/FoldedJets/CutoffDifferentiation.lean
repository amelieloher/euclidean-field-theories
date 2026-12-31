module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
# Differentiation of the finite conditional integral, L2217–2236.
A compact cutoff in the scaled graph coordinate permits differentiation
against the ambient Gaussian even when the moving tangent projection has a kernel.
-/

public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Set Filter LiftFlatScore
open scoped Topology

noncomputable section

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem affine_compact_jet (r : ℕ) (F : ℝ × W → ℝ) (hF : ContDiff ℝ r F)
    (L : ℝ → E →L[ℝ] W) (hL : ContDiff ℝ r L)
    (m : ℝ → W) (hm : ContDiff ℝ r m)
    {δ R : ℝ} (hδ : 0 < δ)
    (hzero : ∀ t w, |t| < δ → R < ‖w‖ → F (t,w) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| < δ → ∀ z,
      JetAt r (fun t => F (t,L t z + m t)) t (B * (1+‖z‖)^r) := by
  let K := Icc (-δ) δ
  let K' := K ×ˢ Metric.closedBall (0 : W) R
  have hK : IsCompact K := isCompact_Icc
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  obtain ⟨A, hA, hLa⟩ := JetAt.compact hK (fun t _ => hL.contDiffAt)
  obtain ⟨A', hA', hma⟩ := JetAt.compact hK (fun t _ => hm.contDiffAt)
  obtain ⟨B, hB, hFa⟩ := JetAt.compact hK' (fun t _ => hF.contDiffAt)
  let C := 1 + δ + A + A'
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨r.factorial * B * C^r, by positivity, fun t ht z => ?_⟩
  have htK : t ∈ K := abs_le.mp ht.le
  let arg (t : ℝ) := (t,L t z + m t)
  have hz : JetAt r (fun t => L t z) t (A*‖z‖) := by
    let ev := ContinuousLinearMap.apply ℝ W z
    have hev : ‖ev‖ ≤ ‖z‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M => by
      change ‖M z‖ ≤ ‖z‖ * ‖M‖
      rw [mul_comm]
      exact M.le_opNorm z
    refine ((hLa t htK).map ev).mono ?_
    exact (mul_le_mul_of_nonneg_right hev (by linarith : 0 ≤ A)).trans_eq (mul_comm _ _)
  have hid : JetAt r (fun t : ℝ => t) t (1+δ) := by
    have hi := JetAt.linear (r := r) (ContinuousLinearMap.id ℝ ℝ) t
    apply hi.mono
    have hn := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
    refine (mul_le_of_le_one_left (by positivity) hn).trans ?_
    rw [Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith)
  have ha : JetAt r arg t (C*(1+‖z‖)) := by
    refine (hid.pair (hz.add (hma t htK))).mono ?_
    apply max_le
    · dsimp [C]; nlinarith [norm_nonneg z]
    · dsimp [C]; nlinarith [norm_nonneg z]
  by_cases hw : ‖L t z + m t‖ ≤ R
  · have hmK : arg t ∈ K' := ⟨htK, by simpa [arg, Metric.mem_closedBall, dist_zero_right]⟩
    have hj := ha.comp (hFa (arg t) hmK)
    rw [max_eq_right (by nlinarith [norm_nonneg z])] at hj
    refine hj.mono ?_
    rw [mul_pow, ← mul_assoc]
  · have hne : (fun u => F (arg u)) =ᶠ[𝓝 t] (fun _ => 0) := by
      have hc : Continuous arg := by unfold arg; fun_prop
      filter_upwards [(continuous_abs.continuousAt.eventually_lt continuousAt_const ht),
        (continuous_const.continuousAt.eventually_lt ((continuous_snd.comp hc).norm.continuousAt)
          (lt_of_not_ge hw))] with u hu hv
      exact hzero u _ hu hv
    have hJ : JetAt r (fun _ : ℝ => (0 : ℝ)) t 0 := by
      simpa using JetAt.const r (0 : ℝ) t
    exact (hJ.congr hne).mono (by positivity)

/-- Differentiation under the fixed Gaussian (or any law with the requisite
moment) for the compactly cut off moving-coordinate test. -/
theorem affine_compact_integral_derivative [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (r : ℕ) (F : ℝ × W → ℝ) (hF : ContDiff ℝ r F)
    (L : ℝ → E →L[ℝ] W) (hL : ContDiff ℝ r L)
    (m : ℝ → W) (hm : ContDiff ℝ r m)
    {δ R : ℝ} (hδ : 0 < δ)
    (hzero : ∀ t w, |t| < δ → R < ‖w‖ → F (t,w) = 0)
    (hμ : Integrable (fun z : E => (1+‖z‖)^r) μ) (j : ℕ) (hj : j ≤ r) :
    iteratedDeriv j (fun t => ∫ z, F (t,L t z + m t) ∂μ) 0 =
      ∫ z, iteratedDeriv j (fun t => F (t,L t z + m t)) 0 ∂μ := by
  obtain ⟨B,hB,hjet⟩ := affine_compact_jet r F hF L hL m hm hδ hzero
  let U := Ioo (-δ) δ
  let G (t : ℝ) (z : E) := F (t,L t z + m t)
  have hU : IsOpen U := isOpen_Ioo
  have hmem (t : ℝ) (ht : t ∈ U) : |t| < δ := abs_lt.mpr ht
  have hs : ∀ᵐ z ∂μ, ContDiffOn ℝ r (G · z) U := ae_of_all _ fun z t ht =>
    (hjet t (hmem t ht) z).smooth.contDiffWithinAt
  have hmeas (t : ℝ) (_ : t ∈ U) : AEStronglyMeasurable (G t) μ := by
    unfold G
    exact (show Continuous (fun z => F (t,L t z + m t)) by fun_prop).aestronglyMeasurable
  have h := Bg.ParametricIntegralJet.proof μ r U G (fun z => B*(1+‖z‖)^r) hU
    (hμ.const_mul B) (Bg.IteratedFDerivMeasurable.proof μ r U G hU hmeas hs)
    (hs.mono fun z hz => ⟨hz, fun t ht j hj => (hjet t (hmem t ht) z).norm_le j hj⟩)
  have h0 : (0 : ℝ) ∈ U := ⟨by linarith, hδ⟩
  obtain ⟨hi,he⟩ := (h.2 0 h0).1 j hj
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j (fun t => ∫ z, G t z ∂μ) 0 (fun _ => 1) =
    ∫ z, iteratedFDeriv ℝ j (G · z) 0 (fun _ => 1) ∂μ
  rw [he, ContinuousMultilinearMap.integral_apply hi]

/-- Smoothness of the cut integral on a neighbourhood of the expansion point. -/
theorem affine_compact_integral_smooth [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (r : ℕ) (F : ℝ × W → ℝ) (hF : ContDiff ℝ r F)
    (L : ℝ → E →L[ℝ] W) (hL : ContDiff ℝ r L)
    (m : ℝ → W) (hm : ContDiff ℝ r m)
    {δ R : ℝ} (hδ : 0 < δ)
    (hzero : ∀ t w, |t| < δ → R < ‖w‖ → F (t,w) = 0)
    (hμ : Integrable (fun z : E => (1+‖z‖)^r) μ) :
    ContDiffAt ℝ r (fun t => ∫ z, F (t,L t z + m t) ∂μ) 0 := by
  obtain ⟨B,hB,hjet⟩ := affine_compact_jet r F hF L hL m hm hδ hzero
  let U := Ioo (-δ) δ
  let G (t : ℝ) (z : E) := F (t,L t z + m t)
  have hU : IsOpen U := isOpen_Ioo
  have hmem (t : ℝ) (ht : t ∈ U) : |t| < δ := abs_lt.mpr ht
  have hs : ∀ᵐ z ∂μ, ContDiffOn ℝ r (G · z) U := ae_of_all _ fun z t ht =>
    (hjet t (hmem t ht) z).smooth.contDiffWithinAt
  have hmeas (t : ℝ) (_ : t ∈ U) : AEStronglyMeasurable (G t) μ := by
    unfold G
    exact (show Continuous (fun z => F (t,L t z + m t)) by fun_prop).aestronglyMeasurable
  have h := Bg.ParametricIntegralJet.proof μ r U G (fun z => B*(1+‖z‖)^r) hU
    (hμ.const_mul B) (Bg.IteratedFDerivMeasurable.proof μ r U G hU hmeas hs)
    (hs.mono fun z hz => ⟨hz, fun t ht j hj => (hjet t (hmem t ht) z).norm_le j hj⟩)
  have h0 : (0 : ℝ) ∈ U := ⟨by linarith, hδ⟩
  exact h.1.contDiffAt (hU.mem_nhds h0)

end

end SigmaModel.DriftFoldedJets
