module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Transfer of line derivatives for `DriftMapRegularity`

L2346–2348. Pointwise limits of finite-volume jets have the claimed
derivatives when the jets have uniform bounds one order further.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.DriftMapRegularity

private theorem locally_uniform_of_lipschitz {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ n x y, x ∈ s → y ∈ s → dist (F n x) (F n y) ≤ M * dist x y)
    (hG : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    TendstoLocallyUniformlyOn F G atTop s := by
  have hg (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) : dist (G x) (G y) ≤ M * dist x y :=
    le_of_tendsto ((hG x hx).dist (hG y hy)) (Eventually.of_forall fun n => hF n x y hx hy)
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro x hx
  rw [hs.nhdsWithin_eq hx, Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  rw [eventually_prod_iff]
  let r := ε / (3 * (M + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hn : ∀ᶠ n in atTop, dist (F n x) (G x) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hG x hx)) _ (by positivity)
  refine ⟨{n | dist (F n x) (G x) < ε / 3}, hn, (s ∩ Metric.ball x r : Set ℝ),
    inter_mem (hs.mem_nhds hx) (Metric.ball_mem_nhds x hr), ?_⟩
  intro n hn y hy
  have hdx : dist x y < r := by
    have h : dist y x < r := hy.2
    simpa only [dist_comm y x] using h
  have hbound : M * r ≤ ε / 3 := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 3 * (M + 1) by positivity)]
    nlinarith
  have hMY : M * dist x y ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hdx.le hM).trans hbound
  have h₁ := (hF n x y hx hy.1).trans hMY
  have h₂ := (hg x y hx hy.1).trans hMY
  have h₃ := dist_triangle (G y) (G x) (F n y)
  have h₄ := dist_triangle (G x) (F n x) (F n y)
  rw [dist_comm (G y) (G x)] at h₃
  rw [dist_comm (G x) (F n x)] at h₄
  change dist (G y) (F n y) < ε
  have hn' : dist (F n x) (G x) < ε / 3 := hn
  linarith

theorem line_jets_of_quotient_limits {s : Set ℝ} (hs : IsOpen s) (hcv : Convex ℝ s)
    (F : ℕ → ℝ → ℝ) (G : ℕ → ℝ → ℝ) (k : ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, 0 ≤ M j)
    (hder : ∀ n j, j ≤ k → ∀ u ∈ s, HasDerivAt (iteratedDeriv j (F n))
      (iteratedDeriv (j + 1) (F n) u) u)
    (hbound : ∀ n j, j ≤ k → ∀ u ∈ s, |iteratedDeriv (j + 1) (F n) u| ≤ M j)
    (hlim : ∀ j ≤ k, ∀ u ∈ s, Tendsto (fun n => iteratedDeriv j (F n) u) atTop (𝓝 (G j u))) :
    ContDiffOn ℝ k (G 0) s ∧ ∀ j ≤ k, ∀ u ∈ s, iteratedDeriv j (G 0) u = G j u := by
  have hu (j : ℕ) (hj : j ≤ k) :
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (F n)) (G j) atTop s := by
    apply locally_uniform_of_lipschitz hs (M j) (hM j) _ (hlim j hj)
    intro n x y hx hy
    rw [dist_eq_norm, dist_eq_norm]
    exact hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht => (hder n j hj t ht).hasFDerivAt.hasFDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hbound n j hj t ht) hy hx
  have hcont (j : ℕ) (hj : j ≤ k) : ContinuousOn (G j) s :=
    (hu j hj).continuousOn (Eventually.of_forall (fun n =>
      show ContinuousOn (iteratedDeriv j (F n)) s from
        fun u hu => (hder n j hj u hu).continuousAt.continuousWithinAt)).frequently
  have hG (j : ℕ) (hj : j < k) (u : ℝ) (huu : u ∈ s) :
      HasDerivAt (G j) (G (j + 1) u) u :=
    hasDerivAt_of_tendstoLocallyUniformlyOn hs (hu (j + 1) hj)
      (Eventually.of_forall fun n v hv => hder n j hj.le v hv) (hlim j hj.le) huu
  have hiter (j : ℕ) (hj : j ≤ k) : Set.EqOn (iteratedDeriv j (G 0)) (G j) s := by
    induction j with
    | zero => exact fun u _ => rfl
    | succ j ih =>
      intro u hu
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv j (G 0) =ᶠ[𝓝 u] G j :=
        eventually_of_mem (hs.mem_nhds hu) fun v hv => ih (by omega) hv
      exact ((hG j hj u hu).congr_of_eventuallyEq he).deriv
  have hcd (n j : ℕ) (hj : j + n ≤ k) : ContDiffOn ℝ n (G j) s := by
    induction n generalizing j with
    | zero => exact contDiffOn_zero.mpr (hcont j (by omega))
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs.uniqueDiffOn]
      have hj' : j < k := by omega
      refine ⟨fun u hu => (hG j hj' u hu).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (ih (j + 1) (by omega)).congr
      intro u hu
      exact ((hG j hj' u hu).hasDerivWithinAt).derivWithin (hs.uniqueDiffWithinAt hu)
  exact ⟨hcd k 0 (by omega), hiter⟩

end SigmaModel.DriftMapRegularity
