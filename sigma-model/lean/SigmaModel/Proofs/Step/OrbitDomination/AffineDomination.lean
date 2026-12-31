module

public import SigmaModel.Proofs.Exp.TransferSmooth.Compact
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Polynomial domination for MovedIntegrandDomination (L1818–L1823).
A smooth function with bounded jets in the retained chart coordinates is composed with
an affine Gaussian field whose coefficients are smooth in the rotation parameters. -/

public section

namespace SigmaModel.OrbitDomination

open MeasureTheory Filter
open scoped Topology

variable {P E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι : Type*} [Fintype ι]

private theorem compact_jet_bound (r : ℕ) (H : P × E → W)
    (hs : ContDiff ℝ r H) (hz : ∀ p, 1 < ‖p.2‖ → H p = 0) :
    ∃ ε > 0, ∃ C ≥ 1, ∀ z : P, ‖z‖ < ε → ∀ w : E, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j H (z, w)‖ ≤ C := by
  obtain ⟨ε, hε, C, hC, hb⟩ := TransferSmooth.compact_parameter_jet
    (Metric.closedBall (0 : E) 1) (isCompact_closedBall _ _) H r
    (fun _ _ => hs.contDiffAt)
  refine ⟨ε, hε, C, hC, fun z hZ w j hj => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hb z (by simpa [Metric.mem_ball, dist_zero_right] using hZ)
      w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).2 j hj
  · have hgt : 1 < ‖w‖ := lt_of_not_ge hw
    have he : H =ᶠ[𝓝 (z, w)] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt.norm hgt]
        with p hp
      exact hz p hp
    rw [he.iteratedFDeriv ℝ j |>.eq_of_nhds]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using
      zero_le_one.trans hC

omit [ProperSpace P] in
/-- The derivatives in the first coordinate of a jointly smooth function are measurable. -/
theorem continuous_partial_jet (r : ℕ) (F : P × (ι → ℝ) → W)
    (hF : ContDiff ℝ r F) (z : P) (j : ℕ) (hj : j ≤ r) :
    Continuous (fun Z => iteratedFDeriv ℝ j (fun t => F (t, Z)) z) := by
  let L := ContinuousLinearMap.inl ℝ P (ι → ℝ)
  let B := ContinuousMultilinearMap.compContinuousLinearMapL (F := W)
    (fun _ : Fin j => L)
  have hJ : Continuous (fun Z => B (iteratedFDeriv ℝ j F (z, Z))) :=
    B.continuous.comp ((hF.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp
      (continuous_const.prodMk continuous_id))
  convert hJ using 1
  funext Z
  let g := fun p : P × (ι → ℝ) => F ((0, Z) + p)
  have hg : ContDiffAt ℝ j g (L z) := by
    apply (show ContDiffAt ℝ j F ((0, Z) + L z) from
      (hF.of_le (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast hj)).contDiffAt).comp
    exact contDiffAt_const.add contDiffAt_id
  have h := ObsJets.iterated_linear_precomp L (x := z) (j := j) (f := g) hg
  simpa [B, L, g, Function.comp_def, iteratedFDeriv_comp_add_left] using h

omit [ProperSpace P] [ProperSpace E] in
private theorem affine_jet_bound (r : ℕ) (c : P → (ℝ × (ι → ℝ)) →L[ℝ] P × E)
    (hc : ContDiff ℝ r c) :
    ∃ ε > 0, ∃ D ≥ 1, ∀ z : P, ‖z‖ < ε → ∀ Z : ι → ℝ, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (fun t => c t (1, Z)) z‖ ≤ D * (1 + ‖Z‖) := by
  obtain ⟨D, hD, h⟩ := TransferSmooth.eventually_bound_jet (hc.contDiffAt (x := 0))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε, hε, D, hD, fun z hz Z j hj => ?_⟩
  have hD' := (hb (show dist z 0 < ε by simpa [dist_zero_right] using hz)).2 j hj
  have hnorm : ‖((1 : ℝ), Z)‖ ≤ 1 + ‖Z‖ := by
    rw [Prod.norm_def, norm_one, max_le_iff]
    constructor <;> linarith [norm_nonneg Z]
  have hle := norm_iteratedFDeriv_clm_apply_const (c := ((1 : ℝ), Z))
    (x := z) hc.contDiffAt (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast hj)
  exact hle.trans (by
    rw [mul_comm]
    exact mul_le_mul hD' hnorm (norm_nonneg _) (zero_le_one.trans hD))

theorem affine_domination (r : ℕ) (H : P × E → W)
    (hs : ContDiff ℝ r H) (hz : ∀ p, 1 < ‖p.2‖ → H p = 0)
    (c : P → (ℝ × (ι → ℝ)) →L[ℝ] P × E) (hc : ContDiff ℝ r c)
    (cfirst : ∀ z Z, (c z (1, Z)).1 = z)
    (μ : Measure (ι → ℝ)) (hμ : ∀ k : ℕ, Integrable (fun Z => (1 + ‖Z‖) ^ k) μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N', Integrable N' μ ∧
      (∀ z : P, ‖z‖ < ε → ∀ j ≤ r,
        AEStronglyMeasurable (fun Z => iteratedFDeriv ℝ j
          (fun t => H (c t (1, Z))) z) μ) ∧
      (∀ᵐ Z ∂μ, ContDiffOn ℝ r (fun t => H (c t (1, Z))) (Metric.ball 0 ε) ∧
        ∀ z : P, ‖z‖ < ε → ∀ j ≤ r,
          ‖iteratedFDeriv ℝ j (fun t => H (c t (1, Z))) z‖ ≤ N' Z) := by
  obtain ⟨ε₁, hε₁, C, hC, hb⟩ := compact_jet_bound r H hs hz
  obtain ⟨ε₂, hε₂, D, hD, hd⟩ := affine_jet_bound r c hc
  let F : P × (ι → ℝ) → W := fun p => H (c p.1 (1, p.2))
  have hF : ContDiff ℝ r F := hs.comp
    ((hc.comp contDiff_fst).clm_apply (contDiff_const.prodMk contDiff_snd))
  have hDpos : 0 ≤ D := zero_le_one.trans hD
  have hCpos : 0 ≤ C := zero_le_one.trans hC
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun Z =>
    (r.factorial : ℝ) * C * D ^ r * (1 + ‖Z‖) ^ r, (hμ r).const_mul _, ?_, ?_⟩
  · intro z _ j hj
    exact (continuous_partial_jet r F hF z j hj).aestronglyMeasurable
  · apply ae_of_all
    intro Z
    have hcZ : ContDiff ℝ r (fun t => c t (1, Z)) := hc.clm_apply contDiff_const
    refine ⟨(hs.comp hcZ).contDiffOn, fun z hZ j hj => ?_⟩
    have hZ₁ := hZ.trans_le (min_le_left _ _)
    have hZ₂ := hZ.trans_le (min_le_right _ _)
    have hD' : 1 ≤ D * (1 + ‖Z‖) := by
      exact one_le_mul_of_one_le_of_one_le hD (by linarith [norm_nonneg Z])
    have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
    have hJ := Bg.ChartEstimates.normCompAt (hcZ.contDiffAt.of_le hj')
      (hs.contDiffAt.of_le hj') (fun i hi => by
        have he : c z (1, Z) = (z, (c z (1, Z)).2) := Prod.ext (cfirst z Z) rfl
        rw [he]
        exact hb z hZ₁ _ i (hi.trans hj))
      (D := D * (1 + ‖Z‖)) (fun i hi hij =>
        (hd z hZ₂ Z i (hij.trans hj)).trans (le_self_pow₀ hD' (by omega)))
    refine hJ.trans ?_
    change (j.factorial : ℝ) * C * (D * (1 + ‖Z‖)) ^ j ≤
      (r.factorial : ℝ) * C * D ^ r * (1 + ‖Z‖) ^ r
    rw [mul_assoc ((r.factorial : ℝ) * C), ← mul_pow]
    gcongr

end SigmaModel.OrbitDomination


