module

public import SigmaModel.Proofs.Join.Variation.Variation

/-!
# JoinDefectVariation (A3, P2:L4162–4171 replaced)
The defect generator, the velocity square sum and the regularized root estimate.
-/

public section

namespace SigmaModel

open JoinVariationTools
open scoped ENat

namespace JoinDefectVariation

private theorem defect_bounds (c : Sph 3) (w : Amb 3) (hw : ‖w‖ = 1) :
    0 ≤ joinDefect c w ∧ joinDefect c w ≤ 2 := by
  have hc : ‖(c : Amb 3)‖ = 1 := by simp
  have h := abs_real_inner_le_norm (c : Amb 3) w
  rw [hc, hw, one_mul, abs_le] at h
  unfold joinDefect joinBond
  constructor <;> linarith [h.1, h.2]

private theorem defect_smooth (c : Sph 3) {g : ℝ → Amb 3}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => joinDefect c (g t)) := by
  unfold joinDefect joinBond
  exact contDiff_const.sub (contDiff_const.inner ℝ hg)

private theorem defect_deriv (c : Sph 3) {g : ℝ → Amb 3}
    (hg : Differentiable ℝ g) :
    deriv (fun t => joinDefect c (g t)) =
      fun t => -inner ℝ (c : Amb 3) (deriv g t) := by
  funext t
  have h := (((hasDerivAt_const t (c : Amb 3)).inner ℝ
    (hg t).hasDerivAt).const_sub 1).deriv
  simpa only [joinDefect, joinBond, inner_zero_left, add_zero] using h

private theorem defect_second (c : Sph 3) {g : ℝ → Amb 3}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    deriv (deriv (fun t => joinDefect c (g t))) 0 =
      -inner ℝ (c : Amb 3) (deriv (deriv g) 0) := by
  rw [defect_deriv c (hg.differentiable (by simp))]
  have hd := (contDiff_infty_iff_deriv.mp hg).2.differentiable (by simp) 0
  have h : deriv (fun t => -inner ℝ (c : Amb 3) (deriv g t)) 0 = _ :=
    (((hasDerivAt_const 0 (c : Amb 3)).inner ℝ hd.hasDerivAt).neg).deriv
  simpa only [inner_zero_left, add_zero] using h

private theorem defect_generator (c w : Sph 3) (χ : ℝ) :
    joinSecond (fun a τ => joinDefect c (joinCurve c w a χ τ)) =
      -2 * χ ^ 2 * joinDefect c w ^ 2 := by
  let hv := JoinVariation.proof
  unfold joinSecond
  have hs (a : Fin 3) := defect_second c ((hv c w a).2.2.2.1 χ).1
  simp only [hs]
  rw [Finset.sum_neg_distrib, ← inner_sum]
  rw [(hv c w 0).2.2.2.2.2.2 χ, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : ‖(c : Amb 3)‖ = 1 := by simp
  rw [hc]
  unfold joinDefect joinBond
  ring

private theorem vector_component (c w : Sph 3) (a : Fin 3) :
    inner ℝ (c : Amb 3) (joinVector c w a) =
      joinDefect c w * ((c : Amb 3) a + (w : Amb 3) a) := by
  simp only [joinVector, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    real_inner_self_eq_norm_sq]
  have hc : ‖(c : Amb 3)‖ = 1 := by simp
  rw [hc]
  unfold joinDefect joinBond
  ring

private theorem defect_square_sum (c w : Sph 3) (χ : ℝ) :
    ∑ a : Fin 3, (deriv (fun t => joinDefect c (joinCurve c w a χ t)) 0) ^ 2 =
      χ ^ 2 * joinDefect c w ^ 2 * (4 - 2 * joinDefect c w) := by
  let hv := JoinVariation.proof
  have h (a : Fin 3) :
      deriv (fun t => joinDefect c (joinCurve c w a χ t)) 0 =
        -(χ * (joinDefect c w * ((c : Amb 3) a + (w : Amb 3) a))) := by
    rw [defect_deriv c (((hv c w a).2.2.2.1 χ).1.differentiable (by simp))]
    dsimp only
    rw [((hv c w a).2.2.2.1 χ).2.2.1, real_inner_smul_right, vector_component]
  simp_rw [h, neg_sq, mul_pow, ← Finset.mul_sum]
  have hsum : ∑ a : Fin 3, ((c : Amb 3) a + (w : Amb 3) a) ^ 2 =
      4 - 2 * joinDefect c w := by
    have he : ∑ a : Fin 3, ((c : Amb 3) a + (w : Amb 3) a) ^ 2 =
        ‖(c : Amb 3) + (w : Amb 3)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, pow_two, PiLp.add_apply]
    rw [he, norm_add_sq_real]
    have hc : ‖(c : Amb 3)‖ = 1 := by simp
    have hw : ‖(w : Amb 3)‖ = 1 := by simp
    rw [hc, hw]
    unfold joinDefect joinBond
    ring
  rw [hsum]
  ring

private theorem root_generator (c w : Sph 3) (χ η : ℝ) (hη : 0 < η) :
    joinSecond (fun a τ => Real.sqrt (joinDefect c (joinCurve c w a χ τ) + η)) =
      -2 * χ ^ 2 * joinDefect c w ^ 2 / (2 * Real.sqrt (joinDefect c w + η)) -
      (χ ^ 2 * joinDefect c w ^ 2 * (4 - 2 * joinDefect c w)) /
        (4 * Real.sqrt (joinDefect c w + η) ^ 3) := by
  let hv := JoinVariation.proof
  let f (a : Fin 3) (t : ℝ) := joinDefect c (joinCurve c w a χ t)
  have hf (a : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (f a) :=
    defect_smooth c ((hv c w a).2.2.2.1 χ).1
  have hpos (a : Fin 3) (t : ℝ) : 0 < f a t + η :=
    add_pos_of_nonneg_of_pos (defect_bounds c _ ((hv c w a).2.2.1 χ t).2).1 hη
  have h0 (a : Fin 3) : f a 0 = joinDefect c w := by
    unfold f
    rw [((hv c w a).2.2.2.1 χ).2.1]
  have hder (a : Fin 3) : deriv (fun t => f a t + η) = deriv (f a) := by
    funext t
    exact (((hf a).differentiable (by simp) t).hasDerivAt.add_const η).deriv
  have hs (a : Fin 3) :
      deriv (deriv (fun t => Real.sqrt (f a t + η))) 0 =
        deriv (deriv (f a)) 0 / (2 * Real.sqrt (joinDefect c w + η)) -
        (deriv (f a) 0) ^ 2 / (4 * Real.sqrt (joinDefect c w + η) ^ 3) := by
    have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => f a t + η) :=
      (hf a).add contDiff_const
    rw [deriv_sqrt_second (hd.differentiable (by simp))
      ((contDiff_infty_iff_deriv.mp hd).2.differentiable (by simp) 0) (hpos a),
      hder, h0]
  change joinSecond (fun a t => Real.sqrt (f a t + η)) = _
  unfold joinSecond
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.sum_div]
  have h1 := defect_generator c w χ
  have h2 := defect_square_sum c w χ
  change (∑ a, deriv (deriv (f a)) 0) = _ at h1
  change (∑ a, (deriv (f a) 0) ^ 2) = _ at h2
  rw [h1, h2]

private theorem root_bound (σ χ η : ℝ) (hσ : 0 ≤ σ) (hη : 0 < η) :
    -2 * χ ^ 2 * σ ^ 2 / (2 * Real.sqrt (σ + η)) -
      χ ^ 2 * σ ^ 2 * (4 - 2 * σ) / (4 * Real.sqrt (σ + η) ^ 3) ≤
      -χ ^ 2 * Real.sqrt (σ + η) + 2 * χ ^ 2 * Real.sqrt η := by
  let t := Real.sqrt (σ + η)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = σ + η := Real.sq_sqrt (by positivity)
  change -2 * χ ^ 2 * σ ^ 2 / (2 * t) -
    χ ^ 2 * σ ^ 2 * (4 - 2 * σ) / (4 * t ^ 3) ≤
    -χ ^ 2 * t + 2 * χ ^ 2 * Real.sqrt η
  have he : -2 * χ ^ 2 * σ ^ 2 / (2 * t) -
      χ ^ 2 * σ ^ 2 * (4 - 2 * σ) / (4 * t ^ 3) =
      -(χ ^ 2 * σ ^ 2 * (1 + σ / 2 + η)) / t ^ 3 := by
    field_simp
    rw [ht2]
    ring
  rw [he]
  calc
    _ ≤ -(χ ^ 2 * σ ^ 2) / t ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg χ) (sq_nonneg σ))
        (show 0 ≤ σ / 2 + η by positivity)]
    _ ≤ -χ ^ 2 * t + 2 * χ ^ 2 * η / t := by
      apply (div_le_iff₀ (show 0 < t ^ 3 by positivity)).2
      have h : 2 * χ ^ 2 * η / t * t ^ 3 = 2 * χ ^ 2 * η * t ^ 2 := by
        field_simp
      rw [add_mul, h, show -χ ^ 2 * t * t ^ 3 = -χ ^ 2 * (t ^ 2) ^ 2 by ring, ht2]
      nlinarith [mul_nonneg (sq_nonneg χ) (sq_nonneg η)]
    _ ≤ _ := by
      have hst : Real.sqrt η ≤ t := Real.sqrt_le_sqrt (by linarith)
      have h : η / t ≤ Real.sqrt η := by
        apply (div_le_iff₀ ht).2
        nlinarith [Real.sq_sqrt hη.le,
          mul_nonneg (Real.sqrt_nonneg η) (sub_nonneg.mpr hst)]
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * χ ^ 2 by positivity)
      rw [← mul_div_assoc] at h'
      linarith

end JoinDefectVariation

open JoinDefectVariation in
theorem JoinDefectVariation.proof : JoinDefectVariation.Stmt := by
  intro c w χ hχ
  have h := defect_bounds c (w : Amb 3) (by simp)
  refine ⟨h.1, h.2, defect_generator c w χ, defect_square_sum c w χ, ?_⟩
  intro η hη
  rw [root_generator c w χ η hη]
  exact root_bound _ _ _ h.1 hη

end SigmaModel

