module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Weights
public import SigmaModel.Proofs.Tilt.GrowthMeans.Transfer
public import SigmaModel.Defs.Tilt.Gain
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Cal.CancelRecursion.Geometry

/-!
# The two sums of TiltGrowthMeans from the bounds of the pairs, P2:L5498–5506

The gain of a block is at most `U/2 + 2U²` with the squared length defect `U`, which is a
weighted sum over pairs of the block; the local cost is a weighted sum over neighbouring pairs.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Finset Compact Tilt
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The squared length defect of a weighted mean of unit vectors, P2:L5498–5501. -/
theorem norm_sq_sum_smul {X E : Type*} [Fintype X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : X → ℝ) (hf : ∑ x, f x = 1) (v : X → E) (hv : ∀ x, ‖v x‖ = 1) :
    ‖∑ x, f x • v x‖^2 = 1 - (∑ x, ∑ w, f x * f w * ‖v x - v w‖^2) / 2 := by
  have h (x w : X) : f x * f w * ‖v x - v w‖^2 =
      2 * (f x * f w) - 2 * ⟪f x • v x, f w • v w⟫ := by
    rw [norm_sub_sq_real, hv, hv, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ∑ x, ∑ w, 2 * (f x * f w) = 2 := by
    simp only [← mul_sum, hf, mul_one]
  have h3 : ∑ x, ∑ w, 2 * ⟪f x • v x, f w • v w⟫ = 2 * ‖∑ x, f x • v x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum]
    exact sum_congr rfl fun x _ => by rw [inner_sum, mul_sum]
  simp only [h, sum_sub_distrib, h2, h3]
  ring

/-- The logarithm of the reciprocal of a length at least one half. -/
theorem log_inv_le {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1) :
    Real.log r⁻¹ ≤ (1 - r^2)/2 + 2 * (1 - r^2)^2 := by
  have hr0 : 0 < r := by linarith
  have hs : (1/4 : ℝ) ≤ r^2 := by nlinarith
  have hs0 : 0 < r^2 := by positivity
  have h1 : Real.log r⁻¹ = Real.log ((r^2)⁻¹) / 2 := by
    rw [Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
  have h3 : (r^2)⁻¹ - 1 ≤ (1 - r^2) + 4 * (1 - r^2)^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hs0]
    have h4 : 0 ≤ 1 - r^2 := by nlinarith
    have h5 : 0 ≤ (1 - r^2)^2 * (4 * r^2 - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  rw [h1]
  linarith

theorem measurable_edgeCost {R : ℕ} [NeZero R] (y : Site R R) :
    Measurable fun v : Config (Site R R) n => edgeCost v y := by
  unfold edgeCost Grad.edgeVariation
  refine Finset.measurable_fun_sum _ fun z _ => ?_
  refine measurable_const.mul (Measurable.pow_const (Measurable.sqrt ?_) 2)
  refine Finset.measurable_fun_sum _ fun w _ => ?_
  split_ifs
  · fun_prop
  · exact measurable_const

private theorem integrable_pairPow {X : Type*} [Fintype X] (μ : Measure (Config X n))
    [IsFiniteMeasure μ] (a b : X) {j : ℕ} (hj : j ≤ 2) : Integrable (pairPow a b j) μ :=
  Integrable.of_bound (continuous_pairPow a b j).aestronglyMeasurable 16 (ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (pairPow_nonneg _ _ _ _)]
    exact pairPow_le a b hj q)

private theorem norm_sum_smul_le_one {X : Type*} [Fintype X] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∑ x, f x = 1) (v : Config X n) : ‖∑ x, f x • (v x : Amb n)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  have h (x : X) : ‖f x • (v x : Amb n)‖ = f x := by
    rw [norm_smul, Real.norm_of_nonneg (hf0 x), mem_sphere_zero_iff_norm.mp (v x).2, mul_one]
  simp only [h]
  exact hf1

private theorem sq_sum_pairPow_le {X : Type*} [Fintype X] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∑ x, f x = 1) (v : Config X n) :
    (∑ a, ∑ b, f a * f b * pairPow a b 1 v)^2 ≤
      ∑ a, ∑ b, f a * f b * pairPow a b 2 v := by
  have hcs : (∑ p : X × X, f p.1 * f p.2 * pairPow p.1 p.2 1 v)^2 ≤
      (∑ p : X × X, f p.1 * f p.2) *
        ∑ p : X × X, f p.1 * f p.2 * pairPow p.1 p.2 2 v := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun p _ => mul_nonneg (hf0 _) (hf0 _))
      (fun p _ => mul_nonneg (mul_nonneg (hf0 _) (hf0 _)) (pairPow_nonneg _ _ _ _))
      fun p _ => le_of_eq ?_
    simp only [pairPow]
    ring
  have e (F : X → X → ℝ) : ∑ p : X × X, F p.1 p.2 = ∑ a, ∑ b, F a b :=
    Fintype.sum_prod_type' F
  have h1 : ∑ p : X × X, f p.1 * f p.2 = 1 := by
    refine (e fun a b => f a * f b).trans ?_
    simp only [← mul_sum, hf1, mul_one]
  have h2 := e fun a b => f a * f b * pairPow a b 1 v
  have h3 := e fun a b => f a * f b * pairPow a b 2 v
  rw [h1, one_mul, h2, h3] at hcs
  exact hcs

/-- The mean of the logarithm of the gain from the second and fourth moments of the pairs of one
block, P2:L5502–5504. -/
theorem integral_log_gain_le (g : Grid) (hg : g.Legal) (hgL : 10 ≤ g.L) (φ : ℝ → ℝ)
    (hφ : IsBump φ) (μ : Measure (Config g.X n)) [IsProbabilityMeasure μ] (y : g.Y)
    (hmean : ∀ᵐ v ∂μ, 1/2 ≤ ‖g.mean φ v y‖) (C : Matrix g.X g.X ℝ) (T : g.X → Amb n)
    {A B₁ B₂ Vbv D : ℝ} (hA : 0 ≤ A)
    (hvar : (∑ z, g.Q φ y z * C z z) -
      (∑ z, ∑ z', g.Q φ y z * C z z' * g.Q φ y z') ≤ Vbv)
    (hδ : ∀ a b, g.index a = y → g.index b = y → ‖T a - T b‖^2 ≤ D)
    (h1 : ∀ a b, g.index a = y → g.index b = y →
      ∫ v, pairPow a b 1 v ∂μ ≤ ‖T a - T b‖^2 + A * (C a a + C b b - 2 * C a b) + B₁)
    (h2 : ∀ a b, g.index a = y → g.index b = y → ∫ v, pairPow a b 2 v ∂μ ≤ B₂) :
    ∫ v, Real.log (gain g φ v y) ∂μ ≤ D/4 + A/2 * Vbv + B₁/4 + B₂/2 := by
  set f : g.X → ℝ := fun z => g.Q φ y z with hf
  have hf0 (z : g.X) : 0 ≤ f z := CompactGridFacts.Q_nonneg hφ g y z
  have hf1 : ∑ z, f z = 1 := CompactGridFacts.Q_sum hφ hg hgL y
  have hfy (z : g.X) (hz : f z ≠ 0) : g.index z = y := by
    by_contra h
    apply hz
    simp only [hf, Grid.Q, Grid.raw, ite_eq_right h, zero_div]
  -- the pointwise bound
  have hpt : ∀ᵐ v ∂μ, Real.log (gain g φ v y) ≤
      ∑ a, ∑ b, f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2) := by
    filter_upwards [hmean] with v hv
    have hunit (z : g.X) : ‖(v z : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp (v z).2
    have hm : g.mean φ v y = ∑ z, f z • (v z : Amb n) := rfl
    have hm1 : ‖g.mean φ v y‖ ≤ 1 := norm_sum_smul_le_one f hf0 hf1 v
    set U := (∑ a, ∑ b, f a * f b * ‖(v a : Amb n) - (v b : Amb n)‖^2) / 2 with hU
    have hsq : ‖g.mean φ v y‖^2 = 1 - U := by
      rw [hm]
      exact norm_sq_sum_smul f hf1 _ hunit
    have hlog := log_inv_le hv hm1
    rw [hsq] at hlog
    have hU2 : U^2 ≤ (∑ a, ∑ b, f a * f b * pairPow a b 2 v) / 4 := by
      have hcs := sq_sum_pairPow_le f hf0 hf1 v
      have hU' : U = (∑ a, ∑ b, f a * f b * pairPow a b 1 v) / 2 := by
        simp only [hU, pairPow, pow_one]
      rw [hU', div_pow]
      norm_num
      linarith
    have hsum : ∑ a, ∑ b, f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2) =
        U/2 + (∑ a, ∑ b, f a * f b * pairPow a b 2 v) / 2 := by
      have e (a b : g.X) : f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2) =
          (f a * f b * ‖(v a : Amb n) - (v b : Amb n)‖^2) / 4 +
            (f a * f b * pairPow a b 2 v) / 2 := by
        simp only [pairPow, pow_one]
        ring
      simp only [e, sum_add_distrib, ← sum_div, hU]
      ring
    rw [hsum]
    change Real.log ‖g.mean φ v y‖⁻¹ ≤ _
    refine hlog.trans ?_
    have e : 1 - (1 - U) = U := by ring
    rw [e]
    linarith
  have hint (a b : g.X) : Integrable
      (fun v : Config g.X n => f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2)) μ :=
    (((integrable_pairPow μ a b (by norm_num)).div_const 4).add
      ((integrable_pairPow μ a b le_rfl).div_const 2)).const_mul _
  have hlogint : Integrable (fun v => Real.log (gain g φ v y)) μ := by
    refine Integrable.of_bound
      (Real.measurable_log.comp (measurable_gain g φ y)).aestronglyMeasurable (Real.log 2) ?_
    filter_upwards [hmean] with v hv
    have hm1 : ‖g.mean φ v y‖ ≤ 1 := norm_sum_smul_le_one f hf0 hf1 v
    have h0 : 0 < ‖g.mean φ v y‖ := lt_of_lt_of_le (by norm_num) hv
    have hg1 : 1 ≤ gain g φ v y := (one_le_inv₀ h0).mpr hm1
    have hg2 : gain g φ v y ≤ 2 := by
      unfold gain
      rw [inv_le_comm₀ h0 two_pos]
      linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hg1)]
    exact Real.log_le_log (by linarith) hg2
  have hsumint : Integrable (fun v : Config g.X n => ∑ a, ∑ b,
      f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2)) μ :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b
  refine (integral_mono_ae hlogint hsumint hpt).trans ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b,
    sum_congr rfl fun a _ => integral_finsetSum univ fun b _ => hint a b]
  have hpair (a b : g.X) :
      ∫ v, f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2) ∂μ ≤
        f a * f b * (D/4 + B₁/4 + B₂/2 + A/4 * (C a a + C b b - 2 * C a b)) := by
    rw [integral_const_mul, integral_add ((integrable_pairPow μ a b (by norm_num)).div_const 4)
      ((integrable_pairPow μ a b le_rfl).div_const 2), integral_div, integral_div]
    by_cases ha : f a = 0
    · simp [ha]
    by_cases hb : f b = 0
    · simp [hb]
    have e1 := h1 a b (hfy a ha) (hfy b hb)
    have e2 := h2 a b (hfy a ha) (hfy b hb)
    have e3 := hδ a b (hfy a ha) (hfy b hb)
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hf0 _) (hf0 _))
  have hcov : ∑ a, ∑ b, f a * f b * (C a a + C b b - 2 * C a b) =
      2 * ((∑ z, f z * C z z) - ∑ z, ∑ z', f z * C z z' * f z') := by
    have e (a b : g.X) : f a * f b * (C a a + C b b - 2 * C a b) =
        (f a * C a a) * f b + f a * (f b * C b b) - 2 * (f a * C a b * f b) := by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hf1, mul_one, one_mul]
    ring
  have htot : ∑ a, ∑ b, f a * f b * (D/4 + B₁/4 + B₂/2 + A/4 * (C a a + C b b - 2 * C a b)) =
      (D/4 + B₁/4 + B₂/2) +
        A/4 * ∑ a, ∑ b, f a * f b * (C a a + C b b - 2 * C a b) := by
    have e (a b : g.X) : f a * f b * (D/4 + B₁/4 + B₂/2 + A/4 * (C a a + C b b - 2 * C a b)) =
        (D/4 + B₁/4 + B₂/2) * (f a * f b) +
          A/4 * (f a * f b * (C a a + C b b - 2 * C a b)) := by ring
    simp only [e, sum_add_distrib, ← mul_sum, hf1, mul_one]
  have hfin : ∑ a, ∑ b, ∫ v, f a * f b * (pairPow a b 1 v / 4 + pairPow a b 2 v / 2) ∂μ ≤
      (D/4 + B₁/4 + B₂/2) + A/4 * (2 * Vbv) := by
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hpair a b).trans ?_
    rw [htot, hcov]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left hvar two_pos.le
  linarith

/-- The neighbours of a site. -/
@[expose] def nbrs {R : ℕ} [NeZero R] (w : Site R R) : Finset (Site R R) :=
  univ.filter fun w' => siteDist w w' = 1

theorem card_nbrs_le {R : ℕ} [NeZero R] (w : Site R R) : (nbrs w).card ≤ 4 := by
  classical
  have h : nbrs w ⊆ (univ : Finset (Fin 2)).image (fun μ => w + step R R μ) ∪
      (univ : Finset (Fin 2)).image (fun μ => w - step R R μ) := by
    intro w' hw'
    have h1 : siteDist w w' = 1 := (mem_filter.mp hw').2
    obtain ⟨μ, h | h⟩ := CalCancelRecursion.step_of_dist_one h1
    · exact mem_union_left _ (mem_image.mpr ⟨μ, mem_univ _, h.symm⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨μ, mem_univ _, ?_⟩)
      rw [h, add_sub_cancel_right]
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := (univ : Finset (Fin 2))) (f := fun μ => w + step R R μ)
  have h2 := card_image_le (s := (univ : Finset (Fin 2))) (f := fun μ => w - step R R μ)
  simp only [card_univ, Fintype.card_fin] at h1 h2 ⊢
  omega

theorem mem_nbrs_comm {R : ℕ} [NeZero R] (w w' : Site R R) : w' ∈ nbrs w ↔ w ∈ nbrs w' := by
  simp only [nbrs, mem_filter, mem_univ, true_and]
  rw [Bg.PathGeometry.dist_comm]

/-- The weighted sum of a function of both ends of the bonds. -/
theorem sum_wt_nbrs_le {R : ℕ} [NeZero R] (x : Site R R) (a : Site R R → ℝ) (ha : ∀ w, 0 ≤ a w)
    {c0 c1 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    ∑ w, wt x w * ∑ w' ∈ nbrs w, (c0 + c1 * (a w' + a w)) ≤
      4 * S0 * c0 + 132 * c1 * ∑ w, wt x w * a w := by
  have hcard (w : Site R R) : ((nbrs w).card : ℝ) ≤ 4 := by exact_mod_cast card_nbrs_le w
  have h1 : ∑ w, wt x w * ∑ w' ∈ nbrs w, a w' ≤ 128 * ∑ w, wt x w * a w := by
    have e : ∑ w, wt x w * ∑ w' ∈ nbrs w, a w' =
        ∑ w', a w' * ∑ w ∈ nbrs w', wt x w := by
      simp only [mul_sum]
      rw [sum_comm' (t' := univ) (s' := fun w' => nbrs w') (fun w w' => by
        simp only [mem_univ, true_and, and_true]
        exact mem_nbrs_comm w w')]
      exact sum_congr rfl fun w' _ => sum_congr rfl fun w _ => mul_comm _ _
    rw [e, mul_sum]
    refine sum_le_sum fun w' _ => ?_
    have h : ∑ w ∈ nbrs w', wt x w ≤ 4 * (32 * wt x w') := by
      refine (sum_le_card_nsmul _ _ (32 * wt x w') fun w hw => ?_).trans ?_
      · have hd : siteDist w w' = 1 := by
          rw [Bg.PathGeometry.dist_comm]
          exact (mem_filter.mp hw).2
        exact wt_neighbour x w w' hd
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard w') (mul_nonneg (by norm_num) (wt_nonneg _ _))
    refine (mul_le_mul_of_nonneg_left h (ha w')).trans_eq (by ring)
  have h2 (w : Site R R) : ∑ w' ∈ nbrs w, (c0 + c1 * (a w' + a w)) ≤
      4 * c0 + c1 * (∑ w' ∈ nbrs w, a w') + 4 * (c1 * a w) := by
    have e : ∑ w' ∈ nbrs w, (c0 + c1 * (a w' + a w)) =
        ((nbrs w).card : ℝ) * c0 + c1 * (∑ w' ∈ nbrs w, a w') +
          ((nbrs w).card : ℝ) * (c1 * a w) := by
      simp only [sum_add_distrib, mul_add, sum_const, nsmul_eq_mul, mul_sum]
      ring
    rw [e]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hcard w) hc0) le_rfl)
      (mul_le_mul_of_nonneg_right (hcard w) (mul_nonneg hc1 (ha w)))
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h2 w) (wt_nonneg x w)).trans ?_
  have e (w : Site R R) : wt x w * (4 * c0 + c1 * (∑ w' ∈ nbrs w, a w') + 4 * (c1 * a w)) =
      4 * c0 * wt x w + c1 * (wt x w * ∑ w' ∈ nbrs w, a w') + 4 * c1 * (wt x w * a w) := by
    ring
  simp only [e, sum_add_distrib, ← mul_sum (s := univ)]
  have h3 := mul_le_mul_of_nonneg_left (sum_wt_le x) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hc0)
  have h4 := mul_le_mul_of_nonneg_left h1 hc1
  linarith

/-- The mean of the local cost from the second moments of the neighbouring pairs,
P2:L5505. -/
theorem integral_edgeCost_le {R : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (x : Site R R) (a : Site R R → ℝ) (ha : ∀ w, 0 ≤ a w)
    {c0 c1 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (h : ∀ w w', siteDist w w' = 1 → ∫ v, pairPow w' w 1 v ∂μ ≤ c0 + c1 * (a w' + a w)) :
    ∫ v, edgeCost v x ∂μ ≤ 4 * S0 * c0 + 132 * c1 * ∑ w, wt x w * a w := by
  have he (v : Config (Site R R) n) :
      edgeCost v x = ∑ w, wt x w * ∑ w' ∈ nbrs w, pairPow w' w 1 v := by
    rw [edgeCost_eq]
    refine sum_congr rfl fun w _ => ?_
    unfold Grad.edgeVariation
    rw [Real.sq_sqrt (sum_nonneg fun z _ => by split_ifs <;> positivity)]
    congr 1
    rw [nbrs, sum_filter]
    refine sum_congr rfl fun w' _ => ?_
    simp only [pairPow, pow_one]
    rfl
  have hint (w : Site R R) : Integrable
      (fun v : Config (Site R R) n => wt x w * ∑ w' ∈ nbrs w, pairPow w' w 1 v) μ :=
    (integrable_finsetSum _ fun w' _ => integrable_pairPow μ w' w (by norm_num)).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun w _ => hint w]
  refine le_trans (sum_le_sum fun w _ => ?_) (sum_wt_nbrs_le x a ha hc0 hc1)
  rw [integral_const_mul,
    integral_finsetSum _ fun w' _ => integrable_pairPow μ w' w (by norm_num)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w' hw' => ?_) (wt_nonneg _ _)
  exact h w w' (mem_filter.mp hw').2

end SigmaModel.TiltGrowthMeans
