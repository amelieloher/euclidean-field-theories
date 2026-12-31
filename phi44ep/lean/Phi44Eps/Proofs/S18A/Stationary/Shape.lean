module

public import Phi44Eps.Defs.P1a.Scaling
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# Kernels on `ℤ³` that have a shape

Paper `paper/phi44eps.tex`, lines 7777–7783. `IsShape c k q`: in units of `r` the kernels `k r` on `ℤ³` are close to the function `q` on `ℝ³`, with an exponential weight, and `q` is uniformly continuous. Consequences:
the size of the kernel (`IsShape.abs_le`), its continuity under shifts (`IsShape.abs_shift_le`), and its approximation by functions of compact support (`IsShape.exists_test`).
-/

public section

open Filter Finset
open Phi44Eps.Proofs.LowerKernel (wt)
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- The lattice point below `r z`. -/
@[expose] noncomputable def grid (r : ℝ) (z : Space) : Site := fun i => ⌊r * z i⌋

theorem scaledSite_sub (r : ℝ) (a b : Site) : scaledSite r (a - b) = scaledSite r a - scaledSite r b := by
  rw [scaledSite, scaledSite, scaledSite, ← smul_sub]
  congr 1
  ext i
  simp [siteToSpace]

theorem scaledSite_add (r : ℝ) (a b : Site) : scaledSite r (a + b) = scaledSite r a + scaledSite r b := by
  rw [scaledSite, scaledSite, scaledSite, ← smul_add]
  congr 1
  ext i
  simp [siteToSpace]

theorem norm_scaledSite_grid_sub_le {r : ℝ} (hr : 0 < r) (z : Space) : ‖scaledSite r (grid r z) - z‖ ≤ 2 / r := by
  have h (i : Fin 3) : ((scaledSite r (grid r z) - z) i) ^ 2 ≤ (1 / r) ^ 2 := by
    have e : (scaledSite r (grid r z) - z) i = (⌊r * z i⌋ - r * z i) / r := by
      simp only [scaledSite, siteToSpace, grid, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [e, div_pow, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith only [Int.floor_le (r * z i), Int.lt_floor_add_one (r * z i)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_three]
  have e : (2 / r) ^ 2 = 4 * (1 / r) ^ 2 := by ring
  rw [e]
  linarith only [h 0, h 1, h 2, sq_nonneg (1 / r)]

/-- In units of `r` the kernels `k r` have the shape `q`. -/
structure IsShape (c : ℝ) (k : ℝ → Site → ℝ) (q : Space → ℝ) : Prop where
  pos : 0 < c
  unif : UniformContinuous q
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |q u| ≤ C * Real.exp (-(c * ‖u‖))
  close : ∀ τ > (0 : ℝ), ∀ᶠ r in atTop, ∀ w, |r ^ 3 * k r w - q (scaledSite r w)| ≤ τ * Real.exp (-(c * ‖scaledSite r w‖))

private theorem exp_shift {c : ℝ} (hc : 0 < c) {u u' : Space} {d : ℝ} (h : ‖u - u'‖ ≤ d) : Real.exp (-(c * ‖u'‖)) ≤ Real.exp (c * d) * Real.exp (-(c * ‖u‖)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := norm_sub_norm_le u u'
  nlinarith only [h1, h, hc]

private theorem exp_half {c T : ℝ} (hc : 0 < c) {u : Space} (h : T ≤ ‖u‖) : Real.exp (-(c * ‖u‖)) ≤ Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * ‖u‖)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith only [h, hc]

private theorem exp_half_le {c : ℝ} (hc : 0 < c) (u : Space) : Real.exp (-(c * ‖u‖)) ≤ Real.exp (-(c / 2 * ‖u‖)) :=
  Real.exp_le_exp.2 (by nlinarith only [norm_nonneg u, hc])

/-- The tail of the exponential weight is small. -/
private theorem exists_tail {c : ℝ} (hc : 0 < c) (A : ℝ) {η : ℝ} (hη : 0 < η) : ∃ T : ℝ, 0 < T ∧ A * Real.exp (-(c / 2 * T)) ≤ η := by
  have h : Tendsto (fun T : ℝ => A * Real.exp (-(c / 2 * T))) atTop (𝓝 (A * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul A
  rw [mul_zero] at h
  exact ((eventually_gt_atTop 0).and (h.eventually_le_const hη)).exists

namespace IsShape

variable {c : ℝ} {k : ℝ → Site → ℝ} {q : Space → ℝ}

/-- The modulus of continuity of the shape, with a weight. -/
private theorem modulus (h : IsShape c k q) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u u', ‖u - u'‖ ≤ δ → |q u - q u'| ≤ η * Real.exp (-(c / 2 * ‖u‖)) := by
  have hc := h.pos
  obtain ⟨C, hC, hd⟩ := h.decay
  obtain ⟨T, hT, hT'⟩ := exists_tail hc (C + C * Real.exp c) hη
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 h.unif (η * Real.exp (-(c / 2 * T))) (by positivity)
  refine ⟨min 1 (δ / 2), by positivity, min_le_left _ _, fun u u' huu => ?_⟩
  rcases le_total T ‖u‖ with hu' | hu'
  · have h1 : |q u'| ≤ C * (Real.exp c * Real.exp (-(c * ‖u‖))) := by
      refine (hd u').trans (mul_le_mul_of_nonneg_left ?_ hC)
      simpa using exp_shift hc (huu.trans (min_le_left _ _))
    have h2 := exp_half hc hu'
    calc |q u - q u'| ≤ |q u| + |q u'| := abs_sub _ _
      _ ≤ (C + C * Real.exp c) * Real.exp (-(c * ‖u‖)) := by linarith only [hd u, h1]
      _ ≤ (C + C * Real.exp c) * (Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * ‖u‖))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (C + C * Real.exp c) * Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * ‖u‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (Real.exp_pos _).le
  · have h1 := hu (a := u) (b := u') (by rw [dist_eq_norm]; exact (huu.trans (min_le_right _ _)).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq] at h1
    refine h1.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hη.le)
    nlinarith only [hu', hc]

/-- **The size of the kernel.** -/
theorem abs_le (h : IsShape c k q) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ r in atTop, ∀ w, |k r w| ≤ A * (r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
  obtain ⟨C, hC, hd⟩ := h.decay
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [h.close 1 one_pos, eventually_gt_atTop 0] with r h1 hr w
  have h2 : |r ^ 3 * k r w| ≤ (C + 1) * Real.exp (-(c * ‖scaledSite r w‖)) := by
    have := abs_sub_abs_le_abs_sub (r ^ 3 * k r w) (q (scaledSite r w))
    linarith only [this, h1 w, hd (scaledSite r w)]
  have h3 : (0 : ℝ) < r ^ 3 := by positivity
  have h4 := h2.trans (mul_le_mul_of_nonneg_left (exp_half_le h.pos _) (by positivity))
  rw [abs_mul, abs_of_pos h3] at h4
  calc |k r w| = (r ^ 3)⁻¹ * (r ^ 3 * |k r w|) := by field_simp
    _ ≤ (r ^ 3)⁻¹ * ((C + 1) * Real.exp (-(c / 2 * ‖scaledSite r w‖))) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **The kernel is continuous under shifts.** -/
theorem abs_shift_le (h : IsShape c k q) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, ∀ w a : Site, ‖scaledSite r a‖ ≤ δ → |k r w - k r (w + a)| ≤ η * (r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
  have hc := h.pos
  obtain ⟨δ, hδ, hδ1, hm⟩ := h.modulus (half_pos hη)
  have hτ : 0 < η / (2 * (1 + Real.exp c)) := by positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h.close _ hτ, eventually_gt_atTop 0] with r h1 hr w a ha
  have h3 : (0 : ℝ) < r ^ 3 := by positivity
  have hd : ‖scaledSite r w - scaledSite r (w + a)‖ ≤ δ := by
    rwa [scaledSite_add, sub_add_cancel_left, norm_neg]
  have g1 := h1 w
  have g2 := (h1 (w + a)).trans (mul_le_mul_of_nonneg_left (exp_shift hc (hd.trans hδ1)) hτ.le)
  have g3 := hm _ _ hd
  rw [mul_one] at g2
  have g4 := exp_half_le hc (scaledSite r w)
  have e : r ^ 3 * (k r w - k r (w + a)) =
      (r ^ 3 * k r w - q (scaledSite r w)) - (r ^ 3 * k r (w + a) - q (scaledSite r (w + a))) + (q (scaledSite r w) - q (scaledSite r (w + a))) := by ring
  have key : r ^ 3 * |k r w - k r (w + a)| ≤ η * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
    have e' : r ^ 3 * |k r w - k r (w + a)| = |r ^ 3 * (k r w - k r (w + a))| := by rw [abs_mul, abs_of_pos h3]
    rw [e', e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    calc _ ≤ η / (2 * (1 + Real.exp c)) * (1 + Real.exp c) * Real.exp (-(c * ‖scaledSite r w‖)) + η / 2 * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
          linarith only [g1, g2, g3]
      _ = η / 2 * Real.exp (-(c * ‖scaledSite r w‖)) + η / 2 * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
          congr 2
          field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left g4 (half_pos hη).le]
  calc |k r w - k r (w + a)| = (r ^ 3)⁻¹ * (r ^ 3 * |k r w - k r (w + a)|) := by field_simp
    _ ≤ (r ^ 3)⁻¹ * (η * Real.exp (-(c / 2 * ‖scaledSite r w‖))) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **The kernel converges at points.** -/
theorem tendsto_grid (h : IsShape c k q) (z z' : Space) : Tendsto (fun r => r ^ 3 * k r (grid r z - grid r z')) atTop (𝓝 (q (z - z'))) := by
  have hg (z : Space) : Tendsto (fun r => scaledSite r (grid r z)) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun r hr => norm_scaledSite_grid_sub_le hr z) ?_
    exact tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun r => q (scaledSite r (grid r z - grid r z'))) atTop (𝓝 (q (z - z'))) := by
    simp only [scaledSite_sub]
    exact (h.unif.continuous.tendsto _).comp ((hg z).sub (hg z'))
  have h2 : Tendsto (fun r => r ^ 3 * k r (grid r z - grid r z') - q (scaledSite r (grid r z - grid r z'))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro τ hτ
    filter_upwards [h.close (τ / 2) (half_pos hτ)] with r hr
    rw [dist_zero_right, Real.norm_eq_abs]
    refine (hr _).trans_lt ((mul_le_of_le_one_right (half_pos hτ).le (Real.exp_le_one_iff.2 ?_)).trans_lt (half_lt_self hτ))
    exact neg_nonpos.2 (mul_nonneg h.pos.le (norm_nonneg _))
  simpa using h2.add h1

/-- **The kernel is close to a function of compact support.** -/
theorem exists_test (h : IsShape c k q) (z : Space) {η : ℝ} (hη : 0 < η) :
    ∃ p : Space → ℝ, IsCc p ∧ ∀ᶠ r in atTop, ∀ w, |k r (grid r z - w) - (r ^ 3)⁻¹ * p (scaledSite r w)| ≤ η * (r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
  have hc := h.pos
  obtain ⟨C, hC, hd⟩ := h.decay
  set E := Real.exp (c * (‖z‖ + 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨T, hT, hT'⟩ := exists_tail hc (C * E) (show 0 < η / 3 by positivity)
  obtain ⟨δ, hδ, hδ1, hm⟩ := h.modulus (show 0 < η / (3 * E) by positivity)
  let χ : Space → ℝ := fun u => max 0 (min 1 (T + 1 - ‖u‖))
  have χ0 (u : Space) : 0 ≤ χ u := le_max_left _ _
  have χ1 (u : Space) : χ u ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have χT (u : Space) (hu : ‖u‖ ≤ T) : χ u = 1 := by
    have h1 : (1 : ℝ) ≤ T + 1 - ‖u‖ := by linarith only [hu]
    simp only [χ, min_eq_left h1, max_eq_right zero_le_one]
  refine ⟨fun u => χ u * q (z - u), ⟨?_, ?_⟩, ?_⟩
  · have := h.unif.continuous
    fun_prop
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (T + 1)) fun u hu => ?_
    rw [mem_closedBall_zero_iff, not_le] at hu
    have h1 : χ u = 0 := max_eq_left ((min_le_right _ _).trans (by linarith only [hu]))
    simp only [h1, zero_mul]
  · filter_upwards [h.close _ (show 0 < η / (3 * E) by positivity), eventually_gt_atTop 0, eventually_ge_atTop (2 / δ)] with r h1 hr hrδ w
    have h3 : (0 : ℝ) < r ^ 3 := by positivity
    obtain ⟨u, hu⟩ : ∃ u, u = scaledSite r w := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = scaledSite r (grid r z) := ⟨_, rfl⟩
    have hyz : ‖y - z‖ ≤ δ := by
      rw [hy]
      refine (norm_scaledSite_grid_sub_le hr z).trans ?_
      rwa [div_le_iff₀ hr, mul_comm, ← div_le_iff₀ hδ]
    have g1 := h1 (grid r z - w)
    rw [scaledSite_sub, ← hu, ← hy] at g1
    have s1 (v : Space) (hv : ‖v - z‖ ≤ 1) : Real.exp (-(c * ‖v - u‖)) ≤ E * Real.exp (-(c * ‖u‖)) := by
      have h4 : ‖-u - (v - u)‖ ≤ ‖z‖ + 1 := by
        have h5 := norm_add_le (v - z) z
        rw [sub_add_cancel] at h5
        rw [show -u - (v - u) = -v by abel, norm_neg]
        linarith only [h5, hv]
      simpa only [norm_neg] using exp_shift hc h4
    have s2 (v : Space) (hv : ‖v - z‖ ≤ 1) : Real.exp (-(c / 2 * ‖v - u‖)) ≤ E * Real.exp (-(c / 2 * ‖u‖)) := by
      have h4 : ‖-u - (v - u)‖ ≤ ‖z‖ + 1 := by
        have h5 := norm_add_le (v - z) z
        rw [sub_add_cancel] at h5
        rw [show -u - (v - u) = -v by abel, norm_neg]
        linarith only [h5, hv]
      refine (exp_shift (half_pos hc) h4).trans ?_
      rw [norm_neg]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith only [hc, norm_nonneg z]
    have g2 : |r ^ 3 * k r (grid r z - w) - q (y - u)| ≤ η / 3 * Real.exp (-(c / 2 * ‖u‖)) := by
      refine g1.trans ((mul_le_mul_of_nonneg_left ((s1 y (hyz.trans hδ1)).trans (mul_le_mul_of_nonneg_left (exp_half_le hc u) hE0.le)) (by positivity)).trans_eq ?_)
      field_simp
    have g3 : |q (y - u) - q (z - u)| ≤ η / 3 * Real.exp (-(c / 2 * ‖u‖)) := by
      refine (hm (y - u) (z - u) (by rwa [sub_sub_sub_cancel_right])).trans ((mul_le_mul_of_nonneg_left (s2 y (hyz.trans hδ1)) (by positivity)).trans_eq ?_)
      field_simp
    have g4 : |q (z - u) - χ u * q (z - u)| ≤ η / 3 * Real.exp (-(c / 2 * ‖u‖)) := by
      rcases le_total ‖u‖ T with huT | huT
      · rw [χT u huT, one_mul, sub_self, abs_zero]
        positivity
      · have e : q (z - u) - χ u * q (z - u) = (1 - χ u) * q (z - u) := by ring
        rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 (χ1 u))]
        calc (1 - χ u) * |q (z - u)| ≤ 1 * (C * (E * (Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * ‖u‖))))) := by
              refine mul_le_mul (sub_le_self _ (χ0 u)) ((hd _).trans (mul_le_mul_of_nonneg_left ((s1 z (by simp)).trans (mul_le_mul_of_nonneg_left (exp_half hc huT) hE0.le)) hC)) (abs_nonneg _) zero_le_one
          _ = C * E * Real.exp (-(c / 2 * T)) * Real.exp (-(c / 2 * ‖u‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hT' (Real.exp_pos _).le
    have key : |r ^ 3 * k r (grid r z - w) - χ u * q (z - u)| ≤ η * Real.exp (-(c / 2 * ‖u‖)) := by
      have e : r ^ 3 * k r (grid r z - w) - χ u * q (z - u) = (r ^ 3 * k r (grid r z - w) - q (y - u)) + (q (y - u) - q (z - u)) + (q (z - u) - χ u * q (z - u)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith only [g2, g3, g4]
    rw [← hu]
    have e : k r (grid r z - w) - (r ^ 3)⁻¹ * (χ u * q (z - u)) = (r ^ 3)⁻¹ * (r ^ 3 * k r (grid r z - w) - χ u * q (z - u)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 h3)]
    exact (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq (by ring)

end IsShape

/-- **The sum of the exponential weight** over the lattice is a multiple of `r³`. -/
theorem exists_sum_exp_le {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ s : Finset Site, ∑ w ∈ s, (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) * (1 + ‖scaledSite r w‖) ≤ B := by
  obtain ⟨A, hA⟩ : ∃ A, A = (Nat.factorial 7 : ℝ) * (c⁻¹ ^ 7 * Real.exp c) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨A * 64, by positivity, fun r hr s => ?_⟩
  have hr0 : 0 < r := by linarith only [hr]
  obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box s
  have hN : NeZero (2 * n + 1) := ⟨by omega⟩
  have hcube : ∀ x ∈ s, InTorusCube (2 * n + 1) x := fun x hx => FiniteSet.inTorusCube_of_mem_box le_rfl (hn hx)
  have h1 (w : Site) (hw : w ∈ s) : (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) * (1 + ‖scaledSite r w‖) ≤ A * (r ^ 3)⁻¹ * (wt r (torusProj (2 * n + 1) w) ^ 6)⁻¹ := by
    rw [LocalLimit.norm_scaledSite hr0, ← FiniteSet.torusNorm_of_cube (hcube w hw)]
    set y := torusNorm (torusProj (2 * n + 1) w) / r with hy
    have hy0 : 0 ≤ y := div_nonneg (FiniteSet.torusNorm_nonneg _) hr0.le
    have h2 := LowerKernel.one_add_pow_le_exp 7 hc hy0
    rw [← hA] at h2
    have h3 : Real.exp (-(c * y)) * (1 + y) ≤ A * ((1 + y) ^ 6)⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (Real.exp (c * y))⁻¹ * (1 + y) * (1 + y) ^ 6 = (Real.exp (c * y))⁻¹ * (1 + y) ^ 7 := by ring
        _ ≤ (Real.exp (c * y))⁻¹ * (A * Real.exp (c * y)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = A := by field_simp
    calc _ = (r ^ 3)⁻¹ * (Real.exp (-(c * y)) * (1 + y)) := by ring
      _ ≤ (r ^ 3)⁻¹ * (A * ((1 + y) ^ 6)⁻¹) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [wt, hy]; ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 : ∑ w ∈ s, (wt r (torusProj (2 * n + 1) w) ^ 6)⁻¹ ≤ 64 * r ^ 3 := by
    refine le_trans ?_ (LowerKernel.sum_inv_wt_le (N := 2 * n + 1) hr)
    have hinj : Set.InjOn (torusProj (2 * n + 1)) (s : Set Site) := FiniteSet.embedsInTorus_of_cube hcube
    rw [← sum_image (f := fun x : TorusSite (2 * n + 1) => (wt r x ^ 6)⁻¹) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
      have := LowerKernel.wt_pos hr0 x
      positivity
  calc A * (r ^ 3)⁻¹ * ∑ w ∈ s, (wt r (torusProj (2 * n + 1) w) ^ 6)⁻¹ ≤ A * (r ^ 3)⁻¹ * (64 * r ^ 3) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = A * 64 := by field_simp

end Phi44Eps.Proofs.FrozenLimit
