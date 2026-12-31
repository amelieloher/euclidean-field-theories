module

public import SigmaModel.Proofs.Cal.MeanStep.Paths
public import SigmaModel.Defs.Compact.Energy

/-!
# The Lp size of the local error of the reverse mean, for CalMeanStep, P2:L5000–5009
The square of the local scale and the weighted squared distances to the prediction have order
`b⁻¹` in Lp at one coarse site, uniformly in the grid, from a bond bound at twice the order.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalMeanStep

open Compact

/-- An exponential weight absorbs the square of the distance, uniformly in the side. -/
theorem exists_sum_weight {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (i : Site R R),
      ∑ y, Real.exp (-a * siteDist i y) * (1 + (siteDist i y : ℝ))^2 ≤ C := by
  obtain ⟨S, hS, h⟩ := CompactLocalCentres.exp_siteDist_sum (half_pos ha)
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  set m : ℝ := max 1 (4/a) with hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨m^2 * S, by positivity, fun R _ i => ?_⟩
  have hb (t : ℝ) (ht : 0 ≤ t) : 1 + t ≤ m * Real.exp (a*t/4) := by
    have h1 : 1 + t ≤ m * (1 + a*t/4) := by
      have h2 : 4/a ≤ m := le_max_right _ _
      have h3 : 1 ≤ m := le_max_left _ _
      have h4 : t ≤ m * (a*t/4) := by
        have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ a*t/4 by positivity)
        have h6 : 4/a * (a*t/4) = t := by
          field_simp
        linarith
      nlinarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hm0.le)
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ ∑ y, m^2 * Real.exp (-(a/2) * siteDist i y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have ht : (0 : ℝ) ≤ siteDist i y := Nat.cast_nonneg _
        have h1 := pow_le_pow_left₀ (by positivity) (hb _ ht) 2
        refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans (le_of_eq ?_)
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring
    _ = m^2 * ∑ y, Real.exp (-(a/2) * siteDist i y) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h R i) (sq_nonneg _)

/-- The square of a local scale `s + t`, with `t` bounded in twice the order. -/
theorem lp_scale_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) (s : ℝ) {t : Ω → ℝ} (ht : MemLp t ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    {T : ℝ} (hT : euclidLp μ (2*p) t ≤ T) :
    MemLp (fun z => (s + t z)^2) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => (s + t z)^2) ≤ 2*s^2 + 2*T^2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h := lp_sq ht hp0
  have hc : MemLp (fun _ : Ω => 2*s^2) (p : ℝ≥0∞) μ := memLp_const _
  have h2 : MemLp (fun z => 2 * t z^2) (p : ℝ≥0∞) μ := h.1.const_mul 2
  have hm : AEStronglyMeasurable (fun z => (s + t z)^2) μ :=
    (aestronglyMeasurable_const.add ht.aestronglyMeasurable).pow 2
  have hle : ∀ᵐ z ∂μ, ‖(s + t z)^2‖ ≤ 2*s^2 + 2 * t z^2 := ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (s - t z)]
  have h3 := lp_mono hm (hc.add h2) hle
  refine ⟨h3.1, h3.2.trans ?_⟩
  refine (lp_add hp hc).trans ?_
  rw [lp_const hp0, abs_of_nonneg (by positivity), lp_const_mul _ two_pos.le, h.2]
  have h0 : 0 ≤ euclidLp μ (2*p) t := ENNReal.toReal_nonneg
  have := pow_le_pow_left₀ h0 hT 2
  linarith

/-- The weighted squared distances to the signed prediction have the size of the square of the
bond bound at twice the order. -/
theorem exists_lp_row {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ≥0), 1 ≤ p →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℕ) [NeZero R]
      (P : Site R R → ℝ) (i : Site R R),
      (∀ y, |P y| ≤ B * Real.exp (-a * siteDist i y)) → (∑ y, P y = 1) →
    ∀ (v : Ω → Site R R → F) (δ : ℝ), 0 ≤ δ →
      (∀ x y, MemLp (fun z => v z y - v z x) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
        euclidLp μ (2*p) (fun z => v z y - v z x) ≤ (siteDist x y : ℝ) * δ) →
      MemLp (fun z => ∑ y, |P y| * ‖v z y - ∑ x, P x • v z x‖^2) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ∑ y, |P y| * ‖v z y - ∑ x, P x • v z x‖^2) ≤ C * δ^2 := by
  obtain ⟨W, hW, hsum⟩ := exists_sum_weight ha
  refine ⟨B * (B*W)^2 * W, by positivity, ?_⟩
  intro Ω _ μ p hp F _ _ R _ P i hP hP1 v δ hδ hv
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h2p : 1 ≤ 2*p := le_trans hp (le_mul_of_one_le_left' one_le_two)
  have hrow (y : Site R R) :
      ∑ x, |P x| * (siteDist x y : ℝ) ≤ B * W * (1 + (siteDist i y : ℝ)) := by
    have h1 (x : Site R R) : |P x| * (siteDist x y : ℝ) ≤
        B * (Real.exp (-a * siteDist i x) * (1 + (siteDist i x : ℝ))^2) *
          (1 + (siteDist i y : ℝ)) := by
      have h2 : (siteDist x y : ℝ) ≤ (siteDist i x : ℝ) + siteDist i y := by
        have h3 := CompactLocalCentres.siteDist_triangle x i y
        have h4 : siteDist x i = siteDist i x := Bg.PathGeometry.dist_comm x i
        rw [h4] at h3
        exact_mod_cast h3
      have h5 : (siteDist x y : ℝ) ≤
          (1 + (siteDist i x : ℝ))^2 * (1 + (siteDist i y : ℝ)) := by
        have h6 : (0 : ℝ) ≤ siteDist i x := Nat.cast_nonneg _
        have h7 : (0 : ℝ) ≤ siteDist i y := Nat.cast_nonneg _
        have h8 : 1 + (siteDist i x : ℝ) ≤ (1 + (siteDist i x : ℝ))^2 := by
          nlinarith
        have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1 + (siteDist i y : ℝ) by positivity)
        nlinarith
      refine (mul_le_mul (hP x) h5 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    gcongr
    exact hsum R i
  have hdiff (y : Site R R) :
      MemLp (fun z => v z y - ∑ x, P x • v z x) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
        euclidLp μ (2*p) (fun z => v z y - ∑ x, P x • v z x) ≤
          B * W * (1 + (siteDist i y : ℝ)) * δ := by
    have he : (fun z => v z y - ∑ x, P x • v z x) =
        fun z => ∑ x, P x • (v z y - v z x) := by
      funext z
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hP1, one_smul]
    rw [he]
    have hterm (x : Site R R) :
        MemLp (fun z => P x • (v z y - v z x)) ((2*p : ℝ≥0) : ℝ≥0∞) μ ∧
          euclidLp μ (2*p) (fun z => P x • (v z y - v z x)) ≤
            |P x| * (siteDist x y : ℝ) * δ := by
      refine ⟨(hv x y).1.const_smul (P x), ?_⟩
      have h1 : euclidLp μ (2*p) (fun z => P x • (v z y - v z x)) =
          |P x| * euclidLp μ (2*p) (fun z => v z y - v z x) := by
        have h2 : (fun z => P x • (v z y - v z x)) = P x • fun z => v z y - v z x := rfl
        rw [h2]
        simp only [euclidLp, toReal_eLpNorm, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv x y).2 (abs_nonneg _)
    have h := lp_sum (μ := μ) Finset.univ h2p (fun x z => P x • (v z y - v z x))
      fun x _ => (hterm x).1
    refine ⟨h.1, h.2.trans ?_⟩
    refine (Finset.sum_le_sum fun x _ => (hterm x).2).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow y) hδ
  have hterm (y : Site R R) :
      MemLp (fun z => |P y| * ‖v z y - ∑ x, P x • v z x‖^2) (p : ℝ≥0∞) μ ∧
        euclidLp μ p (fun z => |P y| * ‖v z y - ∑ x, P x • v z x‖^2) ≤
          B * (B*W)^2 * δ^2 *
            (Real.exp (-a * siteDist i y) * (1 + (siteDist i y : ℝ))^2) := by
    have h := lp_sq (hdiff y).1.norm hp0
    refine ⟨h.1.const_mul _, ?_⟩
    rw [lp_const_mul _ (abs_nonneg _), h.2, lp_norm (hdiff y).1.aestronglyMeasurable]
    have h0 : 0 ≤ euclidLp μ (2*p) (fun z => v z y - ∑ x, P x • v z x) :=
      ENNReal.toReal_nonneg
    refine (mul_le_mul (hP y) (pow_le_pow_left₀ h0 (hdiff y).2 2) (sq_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    ring
  have h := lp_sum (μ := μ) Finset.univ hp
    (fun y z => |P y| * ‖v z y - ∑ x, P x • v z x‖^2) fun y _ => (hterm y).1
  refine ⟨h.1, h.2.trans ?_⟩
  refine (Finset.sum_le_sum fun y _ => (hterm y).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum R i) (by positivity)).trans (le_of_eq ?_)
  ring

end SigmaModel.CalMeanStep
