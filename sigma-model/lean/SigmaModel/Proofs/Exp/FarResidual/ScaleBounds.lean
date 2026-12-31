module

public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Defs.Obs.Energy

/-!
# Large-step scale bounds for FarResidual (L1302–L1311, L1378)
-/

public section

namespace SigmaModel.FarResidual

theorem div_range_lower (M D : ℕ) (hD : 0 < D) :
    (M : ℝ) - D ≤ (D : ℝ) * (M / D : ℕ) := by
  have h := Nat.mod_add_div M D
  have h' := Nat.mod_lt M hD
  have he : ((M % D : ℕ) : ℝ) + (D : ℝ) * (M / D : ℕ) = M := by exact_mod_cast h
  have hm : ((M % D : ℕ) : ℝ) < D := by exact_mod_cast h'
  linarith

theorem cut_range_lower (X : StepData) (hM : (2000000 : ℝ) ≤ X.M) :
    (X.M : ℝ) / 2000000 ≤ cutRange X.M := by
  have he : cutRange X.M = X.M / 1000000 := by
    unfold cutRange
    rw [Nat.div_div_eq_div_mul]
    rfl
  rw [he]
  have h := div_range_lower X.M 1000000 (by decide)
  norm_num at h
  linarith

theorem window_range_lower (X : StepData) (hM : (200000 : ℝ) ≤ X.M) :
    (X.M : ℝ) / 200000 ≤ X.range := by
  have h := div_range_lower X.M 100000 (by decide)
  norm_num at h
  unfold StepData.range
  linarith

theorem window_threshold (X : StepData) {r : ℝ}
    (hM : 100000 * (max r 0 + 1) ≤ X.M) : r ≤ X.range := by
  have h := div_range_lower X.M 100000 (by decide)
  norm_num at h
  unfold StepData.range
  linarith [le_max_left r 0]

theorem small_step (X : StepData) {K : ℝ} (hK : 32 ≤ K) (h : X.IsLarge 2 K) :
    X.u ≤ 1 ∧ 8 * X.u' ≤ 1 := by
  have hp : 0 ≤ X.p := zero_le_one.trans h.one_le_p
  have hZ : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hZ' : 1 ≤ X.big := h.normal.big
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hpow : X.p ≤ X.big ^ 2 := hZ.trans (by nlinarith)
  have hmul : K * (X.eps * X.p) ≤ 1 := by
    refine (show K * (X.eps * X.p) ≤ K * X.big ^ 2 * X.eps from ?_).trans h.small
    calc
      _ = K * (X.p * X.eps) := by ring
      _ ≤ K * (X.big ^ 2 * X.eps) := by gcongr
      _ = _ := by ring
  have h₁ : 32 * (X.eps * X.p) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hK (mul_nonneg hε hp)).trans hmul
  constructor <;> linarith [h.window.2, h.ratioU.2.2]

theorem cut_tail_le (X : StepData) {c B K : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hside : 0 < X.g.side) (hK : 0 < K)
    (hK' : 2000000 * (X.g.side : ℝ) / c ≤ K) (hM : (2000000 : ℝ) ≤ X.M) :
    Real.exp (-c * ((cutRange X.M : ℝ) / X.g.side - 2)) * B ≤
      (Real.exp (2 * c) * B) * Real.exp (-(X.M : ℝ) / K) := by
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hside
  have h := (div_le_iff₀ hc).mp hK'
  have hm : (X.M : ℝ) / K ≤ c * (X.M / 2000000 : ℝ) / X.g.side := by
    rw [div_le_div_iff₀ hK hs]
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ X.M / 2000000)
    nlinarith
  have hd := div_le_div_of_nonneg_right (cut_range_lower X hM) hs.le
  have he : -(X.M : ℝ) / K + 2 * c ≥ -c * ((cutRange X.M : ℝ) / X.g.side - 2) := by
    rw [neg_div]
    rw [mul_div_assoc] at hm
    nlinarith [mul_le_mul_of_nonneg_left hd hc.le]
  calc
    _ ≤ Real.exp (-(X.M : ℝ) / K + 2 * c) * B :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 he) hB
    _ = _ := by rw [Real.exp_add]; ring

theorem window_tail_le (X : StepData) {c C K : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hK : 0 < K) (hK' : 200000 / c ≤ K) (hM : (200000 : ℝ) ≤ X.M) :
    C * Real.exp (-c * (X.range : ℝ)) ≤ C * Real.exp (-(X.M : ℝ) / K) := by
  have h := (div_le_iff₀ hc).mp hK'
  have hm : (X.M : ℝ) / K ≤ c * (X.M / 200000 : ℝ) := by
    rw [div_le_iff₀ hK]
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ X.M / 200000)
    nlinarith
  have h' := hm.trans (mul_le_mul_of_nonneg_left (window_range_lower X hM) hc.le)
  rw [neg_div, neg_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h')) hC

end SigmaModel.FarResidual
