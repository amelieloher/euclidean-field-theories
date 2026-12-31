module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Joint continuity of locally bounded parameter-dependent spin jets

Uniform bounds on the next derivative and continuity in the trial ratio at each
spin configuration give joint continuity, as used in P2:L1878.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.HistoryTrialRegular

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Locally uniform next-derivative bounds upgrade pointwise parameter continuity
to joint continuity of a spin derivative. -/
theorem continuousOn_joint_jet {T : Set P} {U : Set E} {f : P → E → F}
    (hU : IsOpen U) (hS : ∀ θ ∈ T, ContDiffOn ℝ (⊤ : ℕ∞) (f θ) U) (j : ℕ)
    (hC : ∀ x ∈ U, ContinuousOn (fun θ => iteratedFDeriv ℝ j (f θ) x) T)
    (hB : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∃ B : ℝ,
      ∀ θ ∈ T, ∀ y ∈ V, ‖iteratedFDeriv ℝ (j + 1) (f θ) y‖ ≤ B) :
    ContinuousOn (fun p : P × E => iteratedFDeriv ℝ j (f p.1) p.2) (T ×ˢ U) := by
  intro p hp
  obtain ⟨V, hV, hxV, B, hB'⟩ := hB p.2 hp.2
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ((hU.inter hV).mem_nhds ⟨hp.2, hxV⟩)
  let J (θ : P) := iteratedFDeriv ℝ j (f θ)
  have hLip (θ : P) (hθ : θ ∈ T) (y : E) (hy : y ∈ Metric.ball p.2 δ) :
      ‖J θ y - J θ p.2‖ ≤ B * ‖y - p.2‖ := by
    refine (convex_ball p.2 δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => ((hS θ hθ).contDiffAt
        (hU.mem_nhds (hsub hz).1)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (WithTop.natCast_lt_top j))) (fun z hz => ?_)
      (Metric.mem_ball_self hδ) hy
    rw [norm_fderiv_iteratedFDeriv]
    exact hB' θ hθ z (hsub hz).2
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  let L := max B 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hBL : B ≤ L := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hnear : ∀ᶠ z : P × E in 𝓝[T ×ˢ U] p, dist z.2 p.2 < min δ (ε / 2 / L) :=
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.eventually
      (Metric.ball_mem_nhds _ (lt_min hδ (div_pos (half_pos hε) hL))))
  have hpart : ContinuousWithinAt (fun z : P × E => J z.1 p.2) (T ×ˢ U) p :=
    (hC p.2 hp.2 p.1 hp.1).comp continuous_fst.continuousWithinAt (fun _ hz => hz.1)
  filter_upwards [hnear, Metric.continuousWithinAt_iff'.mp hpart (ε / 2) (half_pos hε),
    self_mem_nhdsWithin] with z hz hθ hzdom
  have hdist : ‖z.2 - p.2‖ < ε / 2 / L := by simpa [dist_eq_norm] using (lt_min_iff.mp hz).2
  have hspin : ‖J z.1 z.2 - J z.1 p.2‖ < ε / 2 := calc
    _ ≤ B * ‖z.2 - p.2‖ := hLip z.1 hzdom.1 z.2 (lt_min_iff.mp hz).1
    _ ≤ L * ‖z.2 - p.2‖ := mul_le_mul_of_nonneg_right hBL (norm_nonneg _)
    _ < ε / 2 := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hdist
  exact (dist_triangle _ (J z.1 p.2) _).trans_lt
    (by rw [dist_eq_norm]; linarith)

end SigmaModel.HistoryTrialRegular
