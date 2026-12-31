module

public import SigmaModel.Proofs.Del.SampleJoin.BridgeEstimate
public import SigmaModel.Proofs.Del.SampleJoin.Spacing
public import SigmaModel.Proofs.Del.SampleJoin.Templates

/-!
# Approximation bounds for the endpoint bridges of DelSampleJoin

Choose the finite net radius and coarse depth so that each endpoint lattice
field is close to its template in the norms used by D3, P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Set MeasureTheory Filter
open scoped Topology

variable {R : ℕ} [NeZero R]

private theorem endpoint_deriv_bound {rad r B : ℝ} (hr : r ≤ rad + 1)
    {u : JoinContField} (h : DerivativeBound rad B u) :
    ∀ᵐ x ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u x‖ ≤ B := by
  filter_upwards [ae_restrict_mem (μ := volume)
    (Metric.isClosed_closedBall.measurableSet : MeasurableSet (joinContDisk r))] with x hx
  exact h.1 x (Metric.closedBall_subset_ball (by linarith : r < rad + 2) hx)

theorem endpoint_approximation {rad ρ C_R η : ℝ} {L : ℕ} (hL : 2 ≤ L)
    (hr : ρ + 3 ≤ rad + 1) (_hC_R : 0 < C_R) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ jmin : ℕ, 1 ≤ jmin ∧
      ∀ j ≥ jmin,
      let g := (L : ℝ) ^ (-(j : ℤ))
      ∀ (R : ℕ) [NeZero R], ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (o : Site R R) (q : Spins R 3) (u v : JoinContField) (B : ℝ),
        DerivativeBound rad B u → DerivativeBound rad B v →
        gradDistanceSq (rad + 1) (Del.affineField h o q) u ≤ C_R * g ^ (3 / 10 : ℝ) →
        (∀ x ∈ joinContDisk (rad + 1), ‖Del.affineField h o q x - u x‖ ≤ C_R * g ^ (9 / 10 : ℝ)) →
        (∀ x ∈ joinContDisk (rad + 1), ‖u x - v x‖ < γ ∧
          ‖fderiv ℝ u x - fderiv ℝ v x‖ < γ) →
        gradDistanceSq ρ v (Del.affineField h o q) ≤ η ∧
        ∀ x, ‖nodePoint h o x‖ ≤ ρ + 3 * h → ‖v (nodePoint h o x) - q x‖ ≤ η := by
  let V := (volume (joinContDisk ρ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let γ := min 1 (min (η / 4) (η / (8 * (V + 1))))
  have hγ : 0 < γ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hγ₁ : γ ≤ 1 := min_le_left _ _
  have hγη : γ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hγV : γ * (8 * (V + 1)) ≤ η :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have herr : 4 * γ ^ 2 * V ≤ η / 2 := by
    nlinarith only [hγV, mul_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hγ₁)) hV, hγ]
  have hlim (p : ℝ) (hp : 0 < p) :
      Tendsto (fun j : ℕ => C_R * ((L : ℝ) ^ (-(j : ℤ))) ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (spacing_rpow_tendsto_zero hL hp)
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp ((hlim _ (by norm_num : 0 < (3 / 10 : ℝ)))
    (gt_mem_nhds (show 0 < η / 4 by positivity)))
  obtain ⟨j₂, hj₂⟩ := eventually_atTop.mp ((hlim _ (by norm_num : 0 < (9 / 10 : ℝ)))
    (gt_mem_nhds (show 0 < η / 2 by positivity)))
  refine ⟨γ, hγ, max 1 (max j₁ j₂), le_max_left _ _, ?_⟩
  intro j hj g R' _ h hh hh₁ o q u v B hu hv hg hd hnet
  have haj := affineField_fderiv_norm_le hh o q
  have hgl := gradDistanceSq_mono_radius (by linarith : ρ ≤ rad + 1)
    (Eventually.of_forall haj) (endpoint_deriv_bound le_rfl hu)
  have hfirst : gradDistanceSq ρ (Del.affineField h o q) u ≤ η / 4 :=
    hgl.trans (hg.trans (hj₁ j (by omega)).le)
  have hdu := endpoint_deriv_bound (by linarith : ρ ≤ rad + 1) hu
  have hdv := endpoint_deriv_bound (by linarith : ρ ≤ rad + 1) hv
  have hds : ∀ᵐ x ∂volume.restrict (joinContDisk ρ), ‖fderiv ℝ u x - fderiv ℝ v x‖ ≤ γ := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (Metric.isClosed_closedBall.measurableSet : MeasurableSet (joinContDisk ρ))] with x hx
    exact (hnet x (Metric.closedBall_subset_closedBall (by linarith) hx)).2.le
  refine ⟨?_, ?_⟩
  · have hsecond := gradDistanceSq_le_of_fderiv_sub_le hdu hdv hds
    have htri := gradDistanceSq_triangle (Eventually.of_forall haj) hdu hdv
    have hsym : gradDistanceSq ρ v (Del.affineField h o q) =
        gradDistanceSq ρ (Del.affineField h o q) v := by
      unfold gradDistanceSq
      exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        (fun x _ => by simp only [sub_apply, norm_sub_rev])
    rw [hsym]
    linarith only [hfirst, hsecond, htri, herr]
  · intro x hx
    have hx' : nodePoint h o x ∈ joinContDisk (rad + 1) :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
    have h₁ := hd _ hx'
    rw [affineField_nodePoint hh.ne'] at h₁
    have h₂ := (hnet _ hx').1.le
    have h₃ : C_R * g ^ (9 / 10 : ℝ) ≤ η / 2 := (hj₂ j (by omega)).le
    have htri := norm_sub_le (v (nodePoint h o x) - u (nodePoint h o x))
      ((q x : Amb 3) - u (nodePoint h o x))
    rw [sub_sub_sub_cancel_right] at htri
    rw [norm_sub_rev] at h₂
    linarith only [h₁, h₂, h₃, htri, hγη, hη]

end SigmaModel.DelSampleJoin

