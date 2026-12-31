module

public import Phi44Eps.Proofs.S18A.Stationary.HeatShape
public import Phi44Eps.Proofs.S18A.Stationary.Observation
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices

/-!
# The laws of the observation and of the noise at finitely many points converge

Paper `paper/phi44eps.tex`, lines 7785–7797 (Steps 3 and 4). In units of `r` the kernel of `D_{r,rℓ}` has the shape `windowShape ε ℓ`. So the sources `pull` are close in `ℓ¹` to functions in `C_c(ℝ³)` (`approximable_pull`), the covariance of the
noise at the points `r u(z)` converges, and so do the Laplace transforms of both laws (`laplaceConverges_noise`, `laplaceConverges_block`).
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FrozenLimit

theorem Approximable.add {ε : ℝ} {a a' : (i : Data) → TorusField i.2.2.2} (h : Approximable ε a) (h' : Approximable ε a') : Approximable ε fun i x => a i x + a' i x := fun η hη => by
  obtain ⟨q, hq, h1⟩ := h (η / 2) (half_pos hη)
  obtain ⟨q', hq', h2⟩ := h' (η / 2) (half_pos hη)
  refine ⟨fun u => q u + q' u, ⟨hq.1.add hq'.1, hq.2.add hq'.2⟩, ?_⟩
  filter_upwards [h1, h2, eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 h2 hr
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => (le_of_eq ?_).trans (abs_add_le _ _)
  simp only [src_eq hr]
  congr 1
  ring

theorem Approximable.const_mul {ε : ℝ} {a : (i : Data) → TorusField i.2.2.2} (h : Approximable ε a) (t : ℝ) : Approximable ε fun i x => t * a i x := fun η hη => by
  obtain ⟨q, hq, h1⟩ := h (η / (|t| + 1)) (by positivity)
  refine ⟨fun u => t * q u, ⟨continuous_const.mul hq.1, hq.2.mul_left⟩, ?_⟩
  filter_upwards [h1, eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 hr
  have hρ := rho_pos ε hr
  have e (x : TorusSite i.2.2.2) : |t * a i x - src ε i.2.1 i.2.2.2 (fun u => t * q u) x| = |t| * |a i x - src ε i.2.1 i.2.2.2 q x| := by
    rw [← abs_mul]
    simp only [src_eq hr]
    congr 1
    ring
  simp only [e, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg t)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith only [hη]

theorem approximable_zero (ε : ℝ) : Approximable ε fun _ _ => 0 := fun η hη => by
  refine ⟨fun _ => 0, ⟨continuous_const, HasCompactSupport.zero⟩, ?_⟩
  filter_upwards [eventually_crit_of_length (eventually_gt_atTop 0)] with i hr
  have hρ := rho_pos ε hr
  simp only [src_eq hr, mul_zero, sub_self, abs_zero, sum_const_zero]
  positivity

theorem Approximable.sum {ε : ℝ} {Z : Type} (s : Finset Z) {a : Z → (i : Data) → TorusField i.2.2.2} (h : ∀ z, Approximable ε (a z)) : Approximable ε fun i x => ∑ z ∈ s, a z i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using approximable_zero ε
  | insert z s hz ih => simpa only [sum_insert hz] using (h z).add ih

/-- A kernel with a shape is close to functions of compact support. -/
theorem IsShape.approximable {c : ℝ} {k : ℝ → Site → ℝ} {q : Space → ℝ} {K : ℝ → (n : ℕ+) → TorusSite n → ℝ} (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) (ε : ℝ) (u : Space) :
    Approximable ε fun i x => i.2.1 ^ 3 / rho ε i.2.1 * K i.2.1 i.2.2.2 (torusProj i.2.2.2 (grid i.2.1 u) - x) := fun η hη => by
  obtain ⟨p, hp, h1⟩ := h.torus_exists_test hK u hη
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_crit_of_side h1, eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 hr
  have hρ := rho_pos ε hr
  have e (x : TorusSite i.2.2.2) : |i.2.1 ^ 3 / rho ε i.2.1 * K i.2.1 i.2.2.2 (torusProj i.2.2.2 (grid i.2.1 u) - x) - src ε i.2.1 i.2.2.2 p x| =
      i.2.1 ^ 3 / rho ε i.2.1 * |K i.2.1 i.2.2.2 (torusProj i.2.2.2 (grid i.2.1 u) - x) - (i.2.1 ^ 3)⁻¹ * p (scaledSite i.2.1 (torusRep x))| := by
    rw [← abs_of_pos (show 0 < i.2.1 ^ 3 / rho ε i.2.1 by positivity), ← abs_mul, abs_of_pos (show 0 < i.2.1 ^ 3 / rho ε i.2.1 by positivity), src_eq hr]
    congr 1
    field_simp
  simp only [e, ← mul_sum]
  rw [mul_comm η]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `r^α D_{r,rℓ}` on the torus. -/
@[expose] noncomputable def windowK (ε ℓ r : ℝ) (n : ℕ+) (x : TorusSite n) : ℝ := r ^ alphaExp ε * (torusCutKernel n ε r x - torusCutKernel n ε (r * ℓ) x)

variable {ε ℓ : ℝ}

theorem folds_windowK (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (fun w => r ^ alphaExp ε * (cutKernel ε r w - cutKernel ε (r * ℓ) w)) (windowK ε ℓ r n) := by
  filter_upwards [eventually_gt_atTop 0] with r hr n
  exact folds_window n hε hr (mul_pos hr (one_pos.trans_le hℓ)) _

/-- The matrix of the window. -/
theorem blockWindow_apply {r : ℝ} (hr : 0 < r) (hℓ : 1 ≤ ℓ) (n : ℕ+) (x y : TorusSite n) : blockWindow n ε r (r * ℓ) x y = (r ^ alphaExp ε)⁻¹ * windowK ε ℓ r n (x - y) := by
  have h1 : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  rw [blockWindow, torusWindowMatrix, torusWindowKernel_ofReal _ _ _ (mul_pos hr (one_pos.trans_le hℓ)), windowK, inv_mul_cancel_left₀ h1.ne']

theorem rho_mul_inv (ε : ℝ) {r : ℝ} (hr : 0 < r) : rho ε r * (r ^ alphaExp ε)⁻¹ = r ^ 3 / rho ε r := by
  have h1 : 0 < r ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  rw [eq_div_iff (rho_pos ε hr).ne', mul_right_comm, rho_mul_self ε hr, mul_inv_cancel_right₀ h1.ne']

variable {Z : Type} [Fintype Z]

/-- The sites `r u(z)`. -/
@[expose] noncomputable def spot (u : Z → Space) (r : ℝ) (n : ℕ+) (z : Z) : TorusSite n := torusProj n (grid r (u z))

theorem pull_eq {r : ℝ} (hr : 0 < r) (hℓ : 1 ≤ ℓ) (n : ℕ+) (u : Z → Space) (t : Z → ℝ) (x : TorusSite n) :
    pull (blockWindow n ε r (r * ℓ)) (spot u r n) (rho ε r) t x = ∑ z, t z * (r ^ 3 / rho ε r * windowK ε ℓ r n (torusProj n (grid r (u z)) - x)) := by
  refine sum_congr rfl fun z _ => ?_
  rw [blockWindow_apply hr hℓ, ← mul_assoc (rho ε r), rho_mul_inv ε hr, spot]

/-- The sources of the values at the points are close to functions of compact support. -/
theorem approximable_pull (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (u : Z → Space) (t : Z → ℝ) :
    Approximable ε fun i => pull (blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ)) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) t := by
  have h1 := Approximable.sum univ fun z => ((isShape_window hε hℓ).approximable (folds_windowK hε hℓ) ε (u z)).const_mul (t z)
  intro η hη
  obtain ⟨q, hq, h2⟩ := h1 η hη
  refine ⟨q, hq, ?_⟩
  filter_upwards [h2, eventually_crit_of_length (eventually_gt_atTop 0)] with i h2 hr
  simpa only [pull_eq hr hℓ] using h2

/-- Their size. -/
theorem exists_pull_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (u : Z → Space) (t : Z → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in crit ε, ∀ x, |pull (blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ)) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) t x| ≤ B * (rho ε i.2.1)⁻¹ := by
  obtain ⟨A, hA, h1⟩ := (isShape_window hε hℓ).torus_abs_le (folds_windowK hε hℓ)
  refine ⟨∑ z, |t z| * A, sum_nonneg fun _ _ => by positivity, ?_⟩
  filter_upwards [eventually_crit_of_side h1, eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 hr x
  have hρ := rho_pos ε hr
  rw [pull_eq hr hℓ, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < i.2.1 ^ 3 / rho ε i.2.1 by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (h1 _) (by positivity)).trans_eq ?_) (abs_nonneg _)
  field_simp

/-- The covariance of the noise at the points converges. -/
theorem tendsto_noiseForm (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (u : Z → Space) (t : Z → ℝ) :
    Tendsto (fun i : Data => noiseForm (blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ)) (spot u i.2.1 i.2.2.2) (rho ε i.2.1) t) (crit ε) (𝓝 (∑ z, ∑ z', t z * t z' * windowShape ε ℓ (u z - u z'))) := by
  refine tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun z' _ => Tendsto.const_mul _ (Metric.tendsto_nhds.2 fun η hη => ?_)
  filter_upwards [eventually_crit_of_side ((isShape_window hε hℓ).torus_grid (folds_windowK hε hℓ) (u z) (u z') (half_pos hη)), eventually_crit_of_length (eventually_gt_atTop 0)] with i h1 hr
  have h2 : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  rw [Real.dist_eq, blockWindow_apply hr hℓ, ← mul_assoc, rho_mul_self ε hr, mul_inv_cancel_right₀ h2.ne', spot, spot]
  exact h1.trans_lt (half_lt_self hη)

private theorem posSemidef_block (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) {r : ℝ} (hr : 0 < r) (n : ℕ+) : (blockWindow n ε r (r * ℓ)).PosSemidef :=
  ObsLaws.posSemidef_window hε.1 hε.2 hr (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hr.le hℓ))

/-- **The noise at the points.** -/
theorem laplaceConverges_noise (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) (u : Z → Space) :
    LaplaceConverges (crit ε) fun i => (centredGaussian (blockWindow i.2.2.2 ε i.2.1 (i.2.1 * ℓ))).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1)) := by
  refine ⟨Eventually.of_forall fun i => hasExpMoments_noise _ _ _, fun t => ⟨_, ((Real.continuous_exp.tendsto _).comp ((tendsto_noiseForm hε hℓ u t).div_const 2)).congr' ?_⟩⟩
  filter_upwards [eventually_crit_of_length (eventually_gt_atTop 0)] with i hr
  exact (laplace_noise (posSemidef_block hε hℓ hr _) t).symm

/-- **The observation at the points.** -/
theorem laplaceConverges_block (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 1 ≤ ℓ) {A : ℝ} (hA : 0 ≤ A) (hR : ∀ᶠ i in crit ε, Rows ε ℓ A i)
    (hW : ∀ q : Space → ℝ, IsCc q → ∃ w : ℝ, Tendsto (fun i : Data => logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) (src ε i.2.1 i.2.2.2 q)) (crit ε) (𝓝 w)) (u : Z → Space) :
    LaplaceConverges (crit ε) fun i => (blockObsLaw i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * ℓ)).map (look (spot u i.2.1 i.2.2.2) (rho ε i.2.1)) := by
  have hℓ0 : 0 < ℓ := one_pos.trans_le hℓ
  constructor
  · filter_upwards [hR] with i hi
    rw [blockObsLaw_eq _ _ _ _ (mul_pos (one_pos.trans_le hi.one_le) hℓ0)]
    exact hasExpMoments_sum _ _ _ (hasExpMoments_torusCutLaw hi.param.1 _ _ _)
  · intro t
    obtain ⟨B, hB, hB'⟩ := exists_pull_le hε hℓ u t
    obtain ⟨w, hw⟩ := exists_tendsto_logLaplace hε hℓ hA hR hW (approximable_pull hε hℓ u t) hB hB'
    refine ⟨_, (((Real.continuous_exp.tendsto _).comp hw).mul ((Real.continuous_exp.tendsto _).comp ((tendsto_noiseForm hε hℓ u t).div_const 2))).congr' ?_⟩
    filter_upwards [hR] with i hi
    have hr := one_pos.trans_le hi.one_le
    have hP := hasExpMoments_torusCutLaw hi.param.1 (n := i.2.2.2) ε i.2.2.1 (i.2.1 * ℓ)
    have hP' := hP.1
    have e (a : TorusField i.2.2.2) : Real.exp (logLaplace (torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0) a) = ∫ φ, Real.exp (∑ x, a x * φ x) ∂torusCutLaw i.2.2.2 ε i.1 i.2.2.1 (i.2.1 * ℓ) 0 :=
      Real.exp_log (laplace_pos hi.param.1 _ _)
    rw [blockObsLaw_eq _ _ _ _ (mul_pos hr hℓ0), laplace_sum (posSemidef_block hε hℓ hr _) t, Function.comp, Function.comp, e]

end Phi44Eps.Proofs.FrozenLimit
