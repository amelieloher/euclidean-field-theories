module

public import SigmaModel.Proofs.Stable.Logarithm.Analytic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# RotorMixedDerivatives

L6519 and L6542–L6545. The principal logarithms converge uniformly on the
closed bidisc, and Cauchy's estimate gives convergence of mixed derivatives.
-/

public section

open Set Metric Filter Complex
open scoped Topology

namespace SigmaModel

open RotorLogarithm

private theorem tendsto_iteratedDeriv {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (h : TendstoLocallyUniformlyOn F f atTop s)
    (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) s) (a : ℕ) :
    TendstoLocallyUniformlyOn (fun j => iteratedDeriv a (F j)) (iteratedDeriv a f) atTop s := by
  have han (j : ℕ) (hj : AnalyticOnNhd ℂ (F j) s) (n : ℕ) :
      AnalyticOnNhd ℂ (iteratedDeriv n (F j)) s := by
    induction n with
    | zero => simpa using hj
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  induction a with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ a ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (hF.mono fun j hj => (han j hj a).differentiableOn) hs

private theorem uniform_inner {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : TendstoUniformlyOn F f atTop (closedBall 0 r))
    (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) (ball 0 r))
    (hf : DifferentiableOn ℂ f (ball 0 r)) (b : ℕ) :
    TendstoUniformlyOn (fun j z => iteratedDeriv b (fun w => F j (z, w)) 0)
      (fun z => iteratedDeriv b (fun w => f (z, w)) 0) atTop (ball 0 (r / 2)) := by
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hslice {z w : ℂ} (hz : z ∈ ball 0 ρ) (hw : w ∈ ball 0 r) :
      (z, w) ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball, dist_zero_right] at hz hw
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (hz.trans hρr) hw
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  let K : ℝ := (b.factorial : ℝ) / ρ ^ b
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [h (ε / (2 * K)) (by positivity), hF] with j hj ha z hz
  have hg1 : DifferentiableOn ℂ (fun w => F j (z, w)) (ball 0 r) :=
    fun w hw => (analytic_slice_right (ha _ (hslice hz hw))).differentiableAt.differentiableWithinAt
  have hg2 : DifferentiableOn ℂ (fun w => f (z, w)) (ball 0 r) := by
    intro w hw
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hslice hz hw))).comp w
      (((hasDerivAt_const w z).prodMk (hasDerivAt_id w)).differentiableAt)).differentiableWithinAt
  have hdiff := (hg2.sub hg1).diffContOnCl_ball (closedBall_subset_ball hρr)
  have hbound : ∀ w ∈ sphere (0 : ℂ) ρ, ‖f (z, w) - F j (z, w)‖ ≤ ε / (2 * K) := by
    intro w hw
    have hp : (z, w) ∈ closedBall (0 : ℂ × ℂ) r :=
      ball_subset_closedBall (hslice hz (closedBall_subset_ball hρr (sphere_subset_closedBall hw)))
    exact (by simpa [dist_eq_norm] using hj (z, w) hp :
      ‖f (z, w) - F j (z, w)‖ < ε / (2 * K)).le
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le b hρ hdiff hbound
  change ‖iteratedDeriv b (fun w => f (z, w) - F j (z, w)) 0‖ ≤ _ at hb
  rw [iteratedDeriv_fun_sub ((hg2.analyticAt (ball_mem_nhds 0 hr)).contDiffAt)
    ((hg1.analyticAt (ball_mem_nhds 0 hr)).contDiffAt)] at hb
  rw [dist_eq_norm]
  refine hb.trans_lt ?_
  rw [show (b.factorial : ℝ) * (ε / (2 * K)) / ρ ^ b = K * (ε / (2 * K)) by
    dsimp [K]; ring]
  calc
    K * (ε / (2 * K)) = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem mixed_tendsto {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : TendstoUniformlyOn F f atTop (closedBall 0 r))
    (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) (ball 0 r))
    (hf : DifferentiableOn ℂ f (ball 0 r)) (a b : ℕ) :
    Tendsto (fun j => rotorMixedAtZero (fun z w => F j (z, w)) a b) atTop
      (𝓝 (rotorMixedAtZero (fun z w => f (z, w)) a b)) := by
  have hA : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (fun z => iteratedDeriv b (fun w => F j (z, w)) 0)
      (ball 0 (r / 2)) := by
    filter_upwards [hF] with j hj z hz
    have hp {x : ℂ} (hx : x ∈ ball 0 (r / 2)) : (x, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r := by
      rw [mem_ball, dist_zero_right] at hx
      simpa [mem_ball, dist_zero_right, Prod.norm_def, hr] using hx.trans (half_lt_self hr)
    refine (analytic_slice_left (rightIter_analytic hj b _ (hp hz))).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact rightIter_eq isOpen_ball hj b (hp hx)
  exact (tendsto_iteratedDeriv isOpen_ball
    (uniform_inner hr h hF hf b).tendstoLocallyUniformlyOn hA a).tendsto_at
    (mem_ball_self (half_pos hr))

theorem RotorMixedDerivatives.proof : RotorMixedDerivatives.Stmt := by
  intro hOne hPoly m hm
  let r := rotorComparisonRadius m
  have hr : 0 < r := by dsimp [r, rotorComparisonRadius]; positivity
  obtain ⟨C, hC, hbound⟩ := hPoly hOne m r hr
  refine ⟨C, hC, ?_⟩
  rintro f ⟨p, hp, hpLim⟩ hf hnear
  let F : ℕ → ℂ × ℂ → ℂ := fun j u => rotorBiEval (p j) u.1 u.2
  let g : ℂ × ℂ → ℂ := fun u => f u.1 u.2
  let D : Set (ℂ × ℂ) := closedBall 0 r
  have hD : IsCompact D := isCompact_closedBall _ _
  have hmem (u : ℂ × ℂ) (hu : u ∈ D) : ‖u.1‖ ≤ r ∧ ‖u.2‖ ≤ r := by
    simpa [D, mem_closedBall, dist_zero_right, Prod.norm_def] using hu
  have hnear' (u : ℂ × ℂ) (hu : u ∈ D) : ‖g u - 1‖ < 1 :=
    hnear _ _ (hmem u hu).1 (hmem u hu).2
  have hcont : Continuous (fun v => ‖g v - 1‖) :=
    (hf.continuous.sub continuous_const).norm
  obtain ⟨u, hu, hmax⟩ := hD.exists_isMaxOn ⟨0, mem_closedBall_self hr.le⟩ hcont.continuousOn
  let s := (‖g u - 1‖ + 1) / 2
  have hs : s < 1 := by dsimp [s]; linarith [hnear' u hu]
  have hd : 0 < s - ‖g u - 1‖ := by dsimp [s]; linarith [hnear' u hu]
  have hLim := tendstoLocallyUniformly_iff_forall_isCompact.mp hpLim D hD
  have hclose : ∀ᶠ j in atTop, ∀ v ∈ D, F j v ∈ closedBall (1 : ℂ) s := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim _ hd] with j hj v hv
    have hdist : ‖F j v - g v‖ < s - ‖g u - 1‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hj v hv
    rw [mem_closedBall, dist_eq_norm]
    have htri := dist_triangle (F j v) (g v) (1 : ℂ)
    simp only [dist_eq_norm] at htri
    have hmax' : ‖g v - 1‖ ≤ ‖g u - 1‖ := hmax hv
    exact htri.trans (by linarith only [hdist, hmax'])
  have hgClose : ∀ v ∈ D, g v ∈ closedBall (1 : ℂ) s := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm]
    exact (hmax hv).trans (sub_nonneg.mp hd.le)
  have hslit : closedBall (1 : ℂ) s ⊆ Complex.slitPlane :=
    (closedBall_subset_ball hs).trans Complex.ball_one_subset_slitPlane
  have hU : UniformContinuousOn Complex.log (closedBall (1 : ℂ) s) :=
    (isCompact_closedBall (1 : ℂ) s).uniformContinuousOn_of_continuous fun v hv =>
      (Complex.hasDerivAt_log (hslit hv)).continuousAt.continuousWithinAt
  have hLog := hU.comp_tendstoUniformlyOn_eventually hclose hgClose hLim
  have hApprox : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (fun v => Complex.log (F j v)) (ball 0 r) := by
    filter_upwards [hclose] with j hj v hv
    exact AnalyticAt.comp (f := F j) (analyticAt_clog (hslit (hj _ (ball_subset_closedBall hv))))
      (biEval_analytic (p j) v)
  have hDiff : DifferentiableOn ℂ (fun v => Complex.log (g v)) (ball 0 r) := by
    intro v hv
    have hv' := hslit (hgClose _ (ball_subset_closedBall hv))
    exact ((Complex.hasDerivAt_log hv').differentiableAt.comp v (hf v)).differentiableWithinAt
  have hDeriv := mixed_tendsto hr hLog hApprox hDiff
  have hLate : ∀ᶠ j in atTop, ∀ a b, a < m → b < m →
      let L := fun z w => Complex.log (F j (z, w))
      0 ≤ -(rotorMixedAtZero L 1 1).re ∧
        ‖rotorMixedAtZero L (a + 1) (b + 1)‖ ≤ C * (-(rotorMixedAtZero L 1 1).re) := by
    filter_upwards [hclose] with j hj a b ha hb
    have hn (z w : ℂ) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) : F j (z, w) ≠ 0 := by
      have hv : (z, w) ∈ D := by simp [D, mem_closedBall, dist_zero_right, Prod.norm_def, hz, hw]
      exact fun h0 => Complex.zero_notMem_slitPlane (h0 ▸ hslit (hj _ hv))
    have hh := hbound (p j) (hp j) hn
    have eq (k l : ℕ) := mixed_log_response (f := rotorBiEval (p j)) hr
      (fun v _ => biEval_analytic (p j) v)
      (fun v hv => hslit (hj _ (ball_subset_closedBall hv))) k l
    have eq₀ := eq 0 0
    simp only [rotorMixedAtZero, iteratedDeriv_zero, Nat.zero_add] at eq₀
    have h0 := hh.1
    rw [eq₀, Complex.neg_re] at h0
    have hab := hh.2 a b ha hb
    rw [eq a b, norm_neg, eq₀, Complex.neg_re] at hab
    exact ⟨h0, hab⟩
  have h0 := (Complex.continuous_re.continuousAt.tendsto.comp (hDeriv 1 1)).neg
  have hpos : 0 ≤ -(rotorMixedAtZero (fun z w => Complex.log (g (z, w))) 1 1).re :=
    ge_of_tendsto h0 (hLate.mono fun j hj => (hj 0 0 hm hm).1)
  refine ⟨hpos, ?_⟩
  intro k l hk hkm hl hlm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact le_of_tendsto_of_tendsto (hDeriv (a + 1) (b + 1)).norm (h0.const_mul C)
    (hLate.mono fun j hj => (hj a b (by omega) (by omega)).2)

end SigmaModel
