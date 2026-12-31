module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# `RegularJetEstimate`: the Taylor expansion of an even function

P2:L2709–2716. The terms of odd degree of an even function vanish, so a function which is smooth
at zero and even has the expansion in the degrees 0, 2, 4, 6 with a remainder of order 7.
-/

public section

open Filter Set
open scoped Topology Nat

namespace SigmaModel.RegularJetEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous term of degree `j` of the Taylor series at zero. -/
@[expose] noncomputable def taylorTerm (H : E → ℝ) (j : ℕ) (p : E) : ℝ :=
  iteratedFDeriv ℝ j H 0 (fun _ => p) / (j.factorial : ℝ)

theorem continuous_taylorTerm (H : E → ℝ) (j : ℕ) : Continuous (taylorTerm H j) := by
  unfold taylorTerm
  exact ((iteratedFDeriv ℝ j H 0).cont.comp (continuous_pi fun _ => continuous_id)).div_const _

theorem abs_taylorTerm_le (H : E → ℝ) (j : ℕ) (p : E) :
    |taylorTerm H j p| ≤ ‖iteratedFDeriv ℝ j H 0‖ * ‖p‖^j := by
  unfold taylorTerm
  rw [abs_div, Nat.abs_cast]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp

theorem taylorTerm_smul (H : E → ℝ) (j : ℕ) (s : ℝ) (p : E) :
    taylorTerm H j (s • p) = s^j * taylorTerm H j p := by
  unfold taylorTerm
  rw [(iteratedFDeriv ℝ j H 0).map_smul_univ (fun _ => s) (fun _ => p)]
  simp [mul_div_assoc]

/-- Derivatives along a line are diagonal values of the derivatives. -/
theorem iteratedDeriv_line {H : E → ℝ} {U : Set E} (hU : IsOpen U) {n j : ℕ}
    (hH : ContDiffOn ℝ (n : WithTop ℕ∞) H U) (hj : j ≤ n) (p : E) {t : ℝ} (ht : t • p ∈ U) :
    iteratedDeriv j (fun t : ℝ => H (t • p)) t = iteratedFDeriv ℝ j H (t • p) (fun _ => p) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight p with hL
  have hLt (t : ℝ) : L t = t • p := rfl
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (f := H) (s := U) (x := t) (i := j)
    (n := (n : WithTop ℕ∞)) hH hU.uniqueDiffOn hpre.uniqueDiffOn (by rwa [hLt])
    (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hpre (by rwa [mem_preimage, hLt]),
    iteratedFDerivWithin_of_isOpen j hU (by rwa [hLt])] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j (H ∘ L) t (fun _ => 1) = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, hLt]
  congr 1
  funext _
  rw [hLt, one_smul]

/-- A function which is smooth at zero has, near zero, derivatives up to order seven. -/
theorem exists_ball_contDiffOn {H : E → ℝ} (hH : ContDiffAt ℝ (⊤ : ℕ∞) H 0) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ (7 : ℕ) H (Metric.ball 0 r) := by
  have h7 : ContDiffAt ℝ (7 : ℕ) H 0 := hH.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (h7.eventually (by simp))
  exact ⟨r, hr, fun x hx => (h x hx).contDiffWithinAt⟩

/-- The derivative along a line at zero is the term of the series. -/
theorem iteratedDeriv_line_zero {H : E → ℝ} (hH : ContDiffAt ℝ (⊤ : ℕ∞) H 0) {j : ℕ}
    (hj : j ≤ 7) (p : E) :
    iteratedDeriv j (fun t : ℝ => H (t • p)) 0 / (j.factorial : ℝ) = taylorTerm H j p := by
  obtain ⟨r, hr, h⟩ := exists_ball_contDiffOn hH
  have h0 : (0 : ℝ) • p ∈ Metric.ball (0 : E) r := by simpa using hr
  rw [iteratedDeriv_line Metric.isOpen_ball h hj p h0, zero_smul]
  rfl

/-- The expansion of an even function to order seven. -/
theorem even_taylor {H : E → ℝ} (hH : ContDiffAt ℝ (⊤ : ℕ∞) H 0)
    (heven : ∀ᶠ p in 𝓝 (0 : E), H (-p) = H p) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ p : E, ‖p‖ ≤ r →
      |H p - H 0 - taylorTerm H 2 p - taylorTerm H 4 p - taylorTerm H 6 p| ≤ C * ‖p‖^7 := by
  obtain ⟨r₁, hr₁, h7⟩ := exists_ball_contDiffOn hH
  have hc : ContinuousAt (iteratedFDeriv ℝ 7 H) 0 := by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ 7 H (Metric.ball 0 r₁)) (Metric.ball 0 r₁) :=
      h7.continuousOn_iteratedFDerivWithin le_rfl Metric.isOpen_ball.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ 7 H) (Metric.ball 0 r₁) :=
      h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen 7 Metric.isOpen_ball hx).symm
    exact h2.continuousAt (Metric.ball_mem_nhds _ hr₁)
  set M := ‖iteratedFDeriv ℝ 7 H 0‖ + 1 with hM
  have hb : ∀ᶠ p in 𝓝 (0 : E), ‖iteratedFDeriv ℝ 7 H p‖ ≤ M :=
    (hc.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and heven)
  set r := min r₁ r₂ / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  refine ⟨M, r, hM0, hr0, fun p hp => ?_⟩
  have hmem (t : ℝ) (ht : |t| ≤ 1) : t • p ∈ Metric.ball (0 : E) (min r₁ r₂) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (hp.trans_lt ?_)
    exact half_lt_self (lt_min hr₁ hr₂)
  have hsub1 : Metric.ball (0 : E) (min r₁ r₂) ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : Metric.ball (0 : E) (min r₁ r₂) ⊆ Metric.ball 0 r₂ :=
    Metric.ball_subset_ball (min_le_right _ _)
  set k := fun t : ℝ => H (t • p) with hk
  have hkat (t : ℝ) (ht : |t| ≤ 1) : ContDiffAt ℝ (7 : ℕ) k t := by
    have h1 : ContDiffAt ℝ (7 : ℕ) H (t • p) :=
      h7.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub1 (hmem t ht)))
    exact h1.comp t (contDiffAt_id.smul contDiffAt_const)
  have habs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t| ≤ 1 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hkon : ContDiffOn ℝ (7 : ℕ) k (Icc 0 1) := fun t ht =>
    (hkat t (habs t ht)).contDiffWithinAt
  have huniq : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hwithin (j : ℕ) (hj : j ≤ 7) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin j k (Icc 0 1) t = iteratedDeriv j k t :=
    iteratedDerivWithin_eq_iteratedDeriv huniq
      ((hkat t (habs t ht)).of_le (by exact_mod_cast hj)) ht
  have hrem := taylor_mean_remainder_bound (f := k) (a := 0) (b := 1) (x := 1)
    (C := M * ‖p‖^7) (n := 6) zero_le_one hkon (right_mem_Icc.mpr zero_le_one) fun t ht => by
      rw [hwithin 7 le_rfl t ht, iteratedDeriv_line Metric.isOpen_ball h7 le_rfl p
        (hsub1 (hmem t (habs t ht)))]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (h2 _ (hsub2 (hmem t (habs t ht)))).1
        (pow_nonneg (norm_nonneg _) _)
  have hodd (j : ℕ) (hj : Odd j) : iteratedDeriv j k 0 = 0 := by
    have h1 : (fun t : ℝ => k (-t)) =ᶠ[𝓝 0] k := by
      have h3 : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
        have h5 : Continuous fun t : ℝ => t • p := by fun_prop
        have h6 := h5.tendsto 0
        rwa [zero_smul] at h6
      filter_upwards [h3.eventually heven] with t ht
      simp only [hk, neg_smul]
      exact ht
    have h4 := (h1.iteratedDeriv j).eq_of_nhds
    rw [iteratedDeriv_comp_neg, neg_zero, hj.neg_one_pow, neg_one_smul] at h4
    linarith
  have hterm (j : ℕ) (hj : j ≤ 7) :
      ((j.factorial : ℝ))⁻¹ * iteratedDeriv j k 0 = taylorTerm H j p := by
    rw [← iteratedDeriv_line_zero hH hj p, inv_mul_eq_div]
  have hsum : taylorWithinEval k 6 (Icc 0 1) 0 1 =
      H 0 + taylorTerm H 2 p + taylorTerm H 4 p + taylorTerm H 6 p := by
    rw [taylor_within_apply]
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1 : ∀ j ∈ Finset.range (6+1),
        (((j.factorial : ℝ))⁻¹ * (1 - 0 : ℝ)^j) • iteratedDerivWithin j k (Icc 0 1) 0 =
          ((j.factorial : ℝ))⁻¹ * iteratedDeriv j k 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hwithin j (by omega) 0 h0, sub_zero, one_pow, mul_one, smul_eq_mul]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide), hterm 2 (by norm_num),
      hterm 4 (by norm_num), hterm 6 (by norm_num)]
    have h00 : ((Nat.factorial 0 : ℝ))⁻¹ * iteratedDeriv 0 k 0 = H 0 := by
      rw [iteratedDeriv_zero]
      simp [hk]
    rw [h00]
    ring
  rw [hsum, Real.norm_eq_abs] at hrem
  have h1 : k 1 = H p := by simp [hk]
  rw [h1] at hrem
  rw [show H p - H 0 - taylorTerm H 2 p - taylorTerm H 4 p - taylorTerm H 6 p =
    H p - (H 0 + taylorTerm H 2 p + taylorTerm H 4 p + taylorTerm H 6 p) by ring]
  refine hrem.trans ?_
  have h2' : (1 - 0 : ℝ)^(6+1) = 1 := by norm_num
  rw [h2', mul_one]
  exact div_le_self (mul_nonneg hM0 (pow_nonneg (norm_nonneg _) _))
    (by exact_mod_cast Nat.factorial_pos 6)

end SigmaModel.RegularJetEstimate
