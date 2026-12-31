module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound

/-! Scale comparisons for the annulus argument in Step 1 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem stationary_growth_ratios (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ G δ : ℝ, 1 ≤ G ∧ 0 < δ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        ∀ d v, TwoSidedWindow Cw d v →
        ∀ S T : ℝ, 2 ≤ S → S ≤ T →
          G⁻¹ * (T / S) ^ δ ≤ twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ∧
          twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ≤ G * Real.sqrt (T / S) := by
  obtain ⟨δ, c, _C, hδ, _, hc, _, hlo⟩ := sizeGrows η Cw hw₁
  obtain ⟨β, C, hβ, hhi⟩ := growthUpperBound η Cw hw₁
  let G := max 1 (max C c⁻¹)
  have hG : 1 ≤ G := le_max_left _ _
  have hGpos : 0 < G := zero_lt_one.trans_le hG
  refine ⟨G, δ, hG, hδ, ?_⟩
  intro Ω _ P _ ξ hξ d v hwin S T hS hST
  have hr : 1 ≤ T / S := (one_le_div (by linarith)).2 hST
  have hc' : G⁻¹ ≤ c := by
    rw [inv_le_comm₀ hGpos hc]
    exact (le_max_right C _).trans (le_max_right _ _)
  refine ⟨(mul_le_mul_of_nonneg_right hc' (by positivity)).trans
    (hlo Ω P ξ hξ d v hwin S T hS hST).1, (hhi Ω P ξ hξ d v hwin S T hS hST).trans ?_⟩
  have hC : C ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hr hβ.le) (by positivity) hGpos.le

public theorem stationary_scale_comparison {A : ℝ → ℝ} {G δ : ℝ}
    (hA : ∀ t, 1 ≤ A t) (hG : 1 ≤ G) (hδ : 0 < δ)
    (hg : ∀ S T : ℝ, 2 ≤ S → S ≤ T →
      G⁻¹ * (T / S) ^ δ ≤ A T / A S ∧ A T / A S ≤ G * Real.sqrt (T / S)) :
    let r := fun t => Real.sqrt (t * A t)
    (∀ S T : ℝ, 2 ≤ S → S ≤ T → A S ≤ G * A T ∧ r S ≤ G * r T) ∧
    (∀ S T : ℝ, 2 ≤ S → S ≤ T → A T ≤ G * (r T / r S) ^ (2 / 3 : ℝ) * A S) ∧
    (∀ S : ℝ, 2 ≤ S → 2 * r S ≤ r ((4 * G) * S) ∧ r ((4 * G) * S) ≤ (4 * G ^ 2) * r S) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → Real.log (r T) ≤ C * A T := by
  dsimp only
  let r := fun t => Real.sqrt (t * A t)
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hA₀ t : 0 < A t := zero_lt_one.trans_le (hA t)
  have hr (t : ℝ) (ht : 0 < t) : 0 < r t := Real.sqrt_pos.2 (mul_pos ht (hA₀ t))
  have hrsq (t : ℝ) (ht : 0 ≤ t) : r t ^ 2 = t * A t := Real.sq_sqrt (mul_nonneg ht (hA₀ t).le)
  have hlo S T (hS : 2 ≤ S) (hST : S ≤ T) : A S ≤ G * A T := by
    have hST' : 1 ≤ T / S := (one_le_div (by linarith)).2 hST
    have h := (le_mul_of_one_le_right (inv_nonneg.mpr hG₀.le) (Real.one_le_rpow hST' hδ.le)).trans
      (hg S T hS hST).1
    rw [inv_eq_one_div, div_le_div_iff₀ hG₀ (hA₀ S), one_mul] at h
    simpa only [mul_comm] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T hS hST
    have hs : 0 < S := by linarith
    have ht := hs.trans_le hST
    refine ⟨hlo S T hS hST, (sq_le_sq₀ (hr S hs).le (by positivity)).1 ?_⟩
    rw [mul_pow, hrsq S hs.le, hrsq T ht.le]
    calc
      _ ≤ T * (G * A T) := mul_le_mul hST (hlo S T hS hST) (hA₀ _).le ht.le
      _ = G * (T * A T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hG (by norm_num)) (mul_nonneg ht.le (hA₀ T).le)
  · intro S T hS hST
    have hs : 0 < S := by linarith
    have ht := hs.trans_le hST
    let a := A T / A S
    let b := r T / r S
    have ha : 0 < a := div_pos (hA₀ _) (hA₀ _)
    have hb : 0 < b := div_pos (hr T ht) (hr S hs)
    have he : b ^ 2 = (T / S) * a := by
      dsimp only [b, a]
      rw [div_pow, hrsq T ht.le, hrsq S hs.le, div_mul_div_comm]
    have h := pow_le_pow_left₀ ha.le (hg S T hS hST).2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    have hcube : a ^ 3 ≤ (G * b ^ (2 / 3 : ℝ)) ^ 3 := by
      have h' := mul_le_mul_of_nonneg_right h ha.le
      have hg' : G ^ 2 ≤ G ^ 3 := by nlinarith only [mul_le_mul_of_nonneg_right hG (sq_nonneg G)]
      have hh : a ^ 3 ≤ G ^ 2 * b ^ 2 := by rw [he]; nlinarith only [h']
      have hbpow : (b ^ (2 / 3 : ℝ)) ^ 3 = b ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hb.le,
          show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
      rw [mul_pow, hbpow]
      exact hh.trans (mul_le_mul_of_nonneg_right hg' (sq_nonneg b))
    apply (div_le_iff₀ (hA₀ S)).1
    exact (pow_le_pow_iff_left₀ ha.le (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 hcube
  · intro S hS
    let T := 4 * G * S
    have hs : 0 < S := by linarith
    have hST : S ≤ T := by dsimp [T]; nlinarith only [mul_le_mul_of_nonneg_right hG hs.le, hs]
    have ht := hs.trans_le hST
    have he : T / S = 4 * G := by dsimp [T]; exact mul_div_cancel_right₀ _ hs.ne'
    have hquarter : Real.sqrt (4 * G) ≤ 4 * G := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, le_self_pow₀ (by linarith) (by norm_num)⟩
    have hT : A T ≤ (4 * G ^ 2) * A S := by
      apply (div_le_iff₀ (hA₀ S)).1
      have h := (hg S T hS hST).2
      rw [he] at h
      nlinarith only [h, mul_le_mul_of_nonneg_left hquarter hG₀.le]
    change 2 * r S ≤ r T ∧ r T ≤ (4 * G ^ 2) * r S
    refine ⟨(sq_le_sq₀ (by positivity) (hr T ht).le).1 ?_,
      (sq_le_sq₀ (hr T ht).le (by positivity)).1 ?_⟩
    · rw [mul_pow, hrsq S hs.le, hrsq T ht.le]
      have h := mul_le_mul_of_nonneg_left (hlo S T hS hST) (show 0 ≤ 4 * S by positivity)
      dsimp only [T]
      nlinarith only [h]
    · rw [mul_pow, hrsq S hs.le, hrsq T ht.le]
      have h := mul_le_mul_of_nonneg_left hT ht.le
      have hk := mul_le_mul_of_nonneg_right hG
        (mul_nonneg (show 0 ≤ 16 * G ^ 3 by positivity) (mul_nonneg hs.le (hA₀ S).le))
      dsimp only [T] at h
      nlinarith only [h, hk]
  · refine ⟨G / δ + 2, by positivity, ?_⟩
    intro T hT
    have ht : 0 < T := by linarith
    have hlow := (hg 2 T le_rfl hT).1
    have hpow : (T / 2) ^ δ ≤ G * A T := by
      have h := hlow.trans (div_le_self (hA₀ T).le (hA 2))
      rw [← div_eq_inv_mul, div_le_iff₀ hG₀] at h
      simpa only [mul_comm] using h
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < T / 2) δ)
    rw [Real.log_rpow (by positivity)] at hlog
    have hlogT : Real.log T = Real.log (T / 2) + Real.log 2 := by
      rw [Real.log_div ht.ne' (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlogA := Real.log_le_sub_one_of_pos (hA₀ T)
    have hdiv : Real.log (T / 2) ≤ (G / δ) * A T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith only [hlog, hpow]
    change Real.log (r T) ≤ _
    dsimp only [r]
    rw [Real.log_sqrt (mul_nonneg ht.le (hA₀ T).le), Real.log_mul ht.ne' (hA₀ T).ne', hlogT]
    nlinarith only [hdiv, hlog2, hlogA, hA T, mul_nonneg (div_nonneg hG₀.le hδ.le) (hA₀ T).le]

end KPZ.StationaryProof
