module

public import SigmaModel.Proofs.Bg.Sphere.Calculus.SpinExtension
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth extension of local ambient traces on spin configurations (L4020). -/

public section

namespace SigmaModel.Tools

open Filter Bg
open scoped Topology

noncomputable section

/-- Local smooth ambient traces at every spin configuration yield one global smooth trace.
The regularity order may be infinite. -/
theorem global_smooth_spin_trace {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {k : ENat} (q₀ : Config I n) (F : Config I n → E)
    (hF : ∀ q, ∃ f : (I → Amb n) → E, ContDiffAt ℝ k f (ambientConfig q) ∧
      ∀ᶠ p in 𝓝 q, f (ambientConfig p) = F p) :
    ∃ G : (I → Amb n) → E, ContDiff ℝ k G ∧ ∀ p, G (ambientConfig p) = F p := by
  classical
  let U : Set (I → Amb n) := {v | ∀ x, v x ≠ 0}
  have hU : IsOpen U := by
    have he : U = ⋂ x : I, {v : I → Amb n | v x ≠ 0} := by ext v; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun x => isClosed_singleton.isOpen_compl.preimage
      (continuous_apply x)
  let N (v : I → Amb n) (x : I) : Amb n := ‖v x‖⁻¹ • v x
  have hnmem (v : I → Amb n) (x : I) (hx : v x ≠ 0) :
      N v x ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖v x‖⁻¹ • v x‖ = 1
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  let read (v : I → Amb n) : Config I n := fun x =>
    if hx : v x ≠ 0 then ⟨N v x, hnmem v x hx⟩ else q₀ x
  have he (v : I → Amb n) (hv : v ∈ U) : ambientConfig (read v) = N v := by
    funext x
    simp only [read, ambientConfig, dite_eq_left (hv x)]
  have hread (q : Config I n) : read (ambientConfig q) = q := by
    funext x
    have hx : (q x : Amb n) ≠ 0 := by
      intro hz
      have hnorm : ‖(q x : Amb n)‖ = 1 := by simp
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    apply Subtype.ext
    simp [read, N, ambientConfig, hx]
  have hr (q : Config I n) : ambientConfig q ∈ U := fun x =>
    norm_ne_zero_iff.mp (by simp [ambientConfig])
  let H := F ∘ read
  have hC : ContDiffOn ℝ k H U := by
    intro v hv
    obtain ⟨f, hf, htrace⟩ := hF (read v)
    have hn : ContDiffAt ℝ k N v := by
      apply contDiffAt_pi.mpr
      intro x
      have hx : ContDiffAt ℝ k (fun p : I → Amb n => p x) v :=
        (contDiff_apply ℝ _ x).contDiffAt
      exact ((hx.norm ℝ (hv x)).inv (norm_ne_zero_iff.mpr (hv x))).smul hx
    have hc : ContinuousAt read v := by
      apply continuousAt_pi.mpr
      intro x
      apply tendsto_subtype_rng.mpr
      have hh := (continuous_apply x).continuousAt.comp hn.continuousAt
      have hcA : ContinuousAt (fun z => (read z x : Amb n)) v := hh.congr (by
        filter_upwards [hU.mem_nhds hv] with z hz
        exact congrFun (he z hz).symm x)
      exact hcA
    have hG : H =ᶠ[𝓝 v] f ∘ N := by
      filter_upwards [hU.mem_nhds hv, hc.tendsto.eventually htrace] with p hp ht
      exact ht.symm.trans (congrArg f (he p hp))
    have hf' : ContDiffAt ℝ k f (N v) := (he v hv) ▸ hf
    exact ((hf'.comp v hn).congr_of_eventuallyEq hG).contDiffWithinAt
  obtain ⟨G, hG, htrace⟩ := SpinExtension.proof n k U H hU hr hC
  refine ⟨G, hG, fun p => ?_⟩
  simpa only [H, Function.comp_apply, hread] using (htrace p).eq_of_nhds

end

end SigmaModel.Tools
