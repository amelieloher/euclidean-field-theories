module

public import SigmaModel.Proofs.Compact.Quartic.Normalized
public import Mathlib.Analysis.Calculus.MeanValue

/-! First-jet control of nearby fields for CompactSmallPeriodCount, P2:L1249–1253.

The finite-product derivative estimate follows the site's decomposition in
Compact/LocalCentres/Radial.lean of this repository.
-/

public section

namespace SigmaModel.MoveCount

open Compact CompactQuartic

/-- An operator on a finite product is bounded by the sum of its site bounds. -/
theorem norm_linear_of_site_bounds {X E F : Type*} [Fintype X] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (X → E) →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x (u : E), ‖u‖ ≤ 1 → ‖A (Pi.single x u)‖ ≤ C) :
    ‖A‖ ≤ Fintype.card X * C := by
  have hs (x : X) (u : E) : ‖A (Pi.single x u)‖ ≤ C * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · let w := ‖u‖⁻¹ • u
      have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr hu]
      have he : (Pi.single x u : X → E) = ‖u‖ • (Pi.single x w : X → E) := by
        ext y
        by_cases hxy : y = x
        · subst y
          simp [w, smul_smul, norm_ne_zero_iff.mpr hu]
        · simp [hxy]
      rw [he, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg u)]
      exact (mul_le_mul_of_nonneg_left (h x w hw) (norm_nonneg u)).trans_eq
        (mul_comm _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have he : u = ∑ x, Pi.single x (u x) := by
    ext x
    simp [Finset.sum_apply, Finset.sum_pi_single]
  conv_lhs => rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, C * ‖u x‖ := Finset.sum_le_sum fun x _ => hs x (u x)
    _ ≤ ∑ _x : X, C * ‖u‖ :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm u x) hC
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

private theorem regular_derivative_bound {R n : ℕ} [NeZero R] {τ C c : ℝ}
    {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G)
    (hC : 0 < C) (hc : 0 < c) (v : Site R R → Amb n)
    (hv : v ∈ ambientChart (chart τ)) (hhalf : ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖) :
    ‖fderiv ℝ (normalizedExtension G) v‖ ≤ 2 * Fintype.card (Site R R) * C := by
  obtain ⟨hnz, hq⟩ := hv
  let q : Config (Site R R) n := fun x => unitSpin (v x) (hnz x)
  let A : (Site R R → Amb n) →L[ℝ] (Site R R → Amb n) :=
    ContinuousLinearMap.pi fun x => ‖v x‖⁻¹ • ContinuousLinearMap.proj x
  have hA : A v = fun x => (q x : Amb n) := by
    funext x
    simp [A, q, unitSpin, hat]
  have hcomp : normalizedExtension G ∘ A = normalizedExtension G := by
    funext w
    have he : A w = fun x => ‖v x‖⁻¹ • w x := by
      funext x
      simp [A]
    rw [Function.comp_apply, he]
    exact normalizedExtension_pos_scale G w _ (fun x => inv_pos.mpr (by linarith [hhalf x]))
  have hd : DifferentiableAt ℝ (normalizedExtension G) (A v) := by
    rw [hA]
    exact (smooth_at_config hG.1 hq).differentiableAt (by simp)
  have hscale : ‖A‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro x
    have hp : 0 < ‖v x‖ := by linarith [hhalf x]
    have hi : ‖v x‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hp (by norm_num)]
      linarith [hhalf x]
    have h : (A w) x = ‖v x‖⁻¹ • w x := by simp [A]
    rw [h, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_mul hi (norm_le_pi_norm w x) (norm_nonneg _) (by norm_num)
  have hnorm : ‖fderiv ℝ (normalizedExtension G) (fun x => (q x : Amb n))‖ ≤
      Fintype.card (Site R R) * C := by
    apply norm_linear_of_site_bounds _ hC.le
    intro x u hu
    have hj := hG.2.2.1 q hq 1 (by norm_num) (by norm_num)
      ![x] ![u] (fun j => by fin_cases j; simpa using hu)
    have hdecay : Real.exp (-c * (diameter ![x] : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    have hb := hj.trans (mul_le_of_le_one_right hC.le hdecay)
    simpa [jet, iteratedFDeriv_one_apply, Real.norm_eq_abs] using hb
  rw [← hcomp, fderiv_comp v hd A.differentiableAt, A.fderiv, hA]
  calc
    _ ≤ ‖fderiv ℝ (normalizedExtension G) (fun x => (q x : Amb n))‖ * ‖A‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Fintype.card (Site R R) * C) * 2 :=
      mul_le_mul hnorm hscale (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem normalized_close {n : ℕ} (v : Amb n) (e : Sph n) (hv : v ≠ 0) :
    ‖hat v - (e : Amb n)‖ ≤ 2 * ‖v - (e : Amb n)‖ := by
  have h : ‖hat v - v‖ ≤ ‖v - (e : Amb n)‖ := calc
    _ = ‖(‖v‖⁻¹ - 1) • v‖ := by rw [hat, sub_smul, one_smul]
    _ = |(‖v‖⁻¹ - 1) * ‖v‖| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
    _ = |1 - ‖v‖| := by rw [sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
    _ ≤ _ := by rw [abs_sub_comm]; simpa using abs_norm_sub_norm_le v (e : Amb n)
  calc
    _ ≤ ‖hat v - v‖ + ‖v - (e : Amb n)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (hat v) v (e : Amb n)
    _ ≤ _ := by linarith

private theorem near_ambient_chart {R n : ℕ} [NeZero R] {τ : ℝ}
    (hτ : 0 < τ) (ht : τ < 1) {q : Config (Site R R) n} (hq : q ∈ chart (τ / 8))
    (v : Site R R → Amb n) (hv : ‖v - (fun x => (q x : Amb n))‖ < τ / 8) :
    v ∈ ambientChart (chart τ) ∧ ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖ := by
  have hclose (x : Site R R) : ‖v x - (q x : Amb n)‖ < τ / 8 :=
    (norm_le_pi_norm (v - fun y => (q y : Amb n)) x).trans_lt hv
  have hhalf (x : Site R R) : (1 / 2 : ℝ) ≤ ‖v x‖ := by
    have h := norm_sub_norm_le (q x : Amb n) (v x)
    rw [norm_sub_rev] at h
    simp only [spin_norm] at h
    linarith [hclose x]
  have hnz (x : Site R R) : v x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hhalf x])
  refine ⟨⟨hnz, ?_⟩, hhalf⟩
  intro e
  have h₁ := normalized_close (v e.1) (q e.1) (hnz e.1)
  have h₂ := normalized_close (v e.tip) (q e.tip) (hnz e.tip)
  have h₃ := hq e
  change ‖(q e.1 : Amb n) - (q e.tip : Amb n)‖ < τ / 8 at h₃
  change ‖hat (v e.1) - hat (v e.tip)‖ < τ
  calc
    _ ≤ ‖hat (v e.1) - (q e.1 : Amb n)‖ +
        ‖(q e.1 : Amb n) - hat (v e.tip)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (hat (v e.1)) (q e.1 : Amb n) (hat (v e.tip))
    _ ≤ ‖hat (v e.1) - (q e.1 : Amb n)‖ +
        (‖(q e.1 : Amb n) - (q e.tip : Amb n)‖ +
          ‖(q e.tip : Amb n) - hat (v e.tip)‖) :=
      add_le_add le_rfl (by
        simpa only [dist_eq_norm] using
          dist_triangle (q e.1 : Amb n) (q e.tip : Amb n) (hat (v e.tip)))
    _ < τ := by
      rw [norm_sub_rev (q e.tip : Amb n)]
      linarith [hclose e.1, hclose e.tip]

/-- Short ambient segments give uniform Lipschitz control on the smaller chart. -/
theorem regular_energy_close {R n : ℕ} [NeZero R] {τ C c : ℝ}
    {G : Config (Site R R) n → ℝ} (hG : IsRegularEnergy τ C c G)
    (hC : 0 < C) (hc : 0 < c) (hτ : 0 < τ) (ht : τ < 1)
    {q q' : Config (Site R R) n} (hq : q ∈ chart (τ / 8))
    (hclose : dist q' q < τ / 8) :
    |G q' - G q| ≤ 2 * Fintype.card (Site R R) * C * dist q' q := by
  let a : Site R R → Amb n := fun x => (q x : Amb n)
  let b : Site R R → Amb n := fun x => (q' x : Amb n)
  have hab : ‖b - a‖ ≤ dist q' q := by
    apply (pi_norm_le_iff_of_nonneg dist_nonneg).2
    intro x
    have h := dist_le_pi_dist q' q x
    simpa only [a, b, Pi.sub_apply, Subtype.dist_eq, dist_eq_norm] using h
  let S := Metric.ball a (τ / 8)
  have hS (w : Site R R → Amb n) (hw : w ∈ S) :
      w ∈ ambientChart (chart τ) ∧ ∀ x, (1 / 2 : ℝ) ≤ ‖w x‖ :=
    near_ambient_chart hτ ht hq w (by simpa [S, dist_eq_norm] using hw)
  have hd (w : Site R R → Amb n) (hw : w ∈ S) :
      DifferentiableAt ℝ (normalizedExtension G) w :=
    (hG.1.contDiffAt ((chart_open τ).mem_nhds (hS w hw).1)).differentiableAt (by simp)
  have hb (w : Site R R → Amb n) (hw : w ∈ S) :
      ‖fderiv ℝ (normalizedExtension G) w‖ ≤ 2 * Fintype.card (Site R R) * C :=
    regular_derivative_bound hG hC hc w (hS w hw).1 (hS w hw).2
  have ha : a ∈ S := Metric.mem_ball_self (by positivity)
  have hb' : b ∈ S := Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hab.trans_lt hclose)
  have h := (convex_ball a (τ / 8)).norm_image_sub_le_of_norm_fderiv_le hd hb ha hb'
  have he : ‖normalizedExtension G b - normalizedExtension G a‖ ≤
      2 * Fintype.card (Site R R) * C * ‖b - a‖ := h
  rw [show b = (fun x => (q' x : Amb n)) from rfl,
    show a = (fun x => (q x : Amb n)) from rfl,
    normalizedExtension_coe, normalizedExtension_coe, Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left hab (by positivity))

end SigmaModel.MoveCount
