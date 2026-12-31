module

public import SigmaModel.Proofs.Spin.SameAncestor.GoodAverage
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Spin.ErrorFields.Geometry
public import SigmaModel.Proofs.Spin.Source.RadiusNoise
public import SigmaModel.Proofs.Spin.Linear.Window

/-! L3693–L3698, L3727: the moment and exceptional-event estimates
for the actual output window and the period radius. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory SpinPredictionBounds SpinContraction SpinSource
open scoped ENNReal NNReal

/-- Upgrade the lifted good event to multiplier three, and compare the
exceptional probability at the adjacent strength with the input noise. -/
theorem lifted_good_probability {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (S : Finset Lattice) (μ : Measure (Config G n))
    {b b' : ℝ} (hb : 16 ≤ b) (hb' : 1 < b')
    (hratio : spinNoise b' ≤ 2*spinNoise b)
    (ht : (μ.map (spinRestrict T S)) {v | ¬ spinGood b' 1 v} ≤
      ENNReal.ofReal (b'^(-(4:ℝ)))) :
    μ {V | ¬ spinGood b' 3 (spinRestrict T S V)} ≤ ENNReal.ofReal (spinNoise b^3) := by
  have hg := (noise_pos (by linarith : 0 < b)).le
  have hg' : spinNoise b ≤ 1/4 := by
    have hroot : (4:ℝ) ≤ Real.sqrt b :=
      (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
    unfold spinNoise
    rw [one_div]
    exact (inv_le_inv₀ (Real.sqrt_pos_of_pos (by linarith : 0 < b)) (by norm_num)).2 hroot
  have hPow : b'^(-(4:ℝ)) ≤ spinNoise b^3 := by
    rw [Real.rpow_neg (by linarith : 0 ≤ b'),Real.rpow_ofNat]
    have he : spinNoise b'^8 = (b'^4)⁻¹ := by
      rw [show (8:ℕ) = 2*4 by decide,pow_mul,noise_sq (zero_lt_one.trans hb'),inv_pow]
    rw [← he]
    calc
      _ ≤ (2*spinNoise b)^8 := pow_le_pow_left₀ (noise_pos (zero_lt_one.trans hb')).le hratio 8
      _ = 256*spinNoise b^5*spinNoise b^3 := by ring
      _ ≤ spinNoise b^3 := by
        have h := pow_le_pow_left₀ hg hg' 5
        exact (mul_le_of_le_one_left (pow_nonneg hg _) (by linarith [h]))
  have hm : MeasurableSet {v : Config S n | ¬ spinGood b' 1 v} :=
    (spinGood_measurable b' 1).compl
  rw [Measure.map_apply (lift_measurePreserving T S μ).measurable hm] at ht
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal hPow))
  intro V hV hG
  apply hV
  intro e he
  exact (hG e he).trans (by
    nlinarith [mul_nonneg (noise_pos (zero_lt_one.trans hb')).le (sq_nonneg (Real.log b'))])

/-- At sufficiently large strengths the period margin dominates twice the
input radius. -/
theorem period_radius_threshold :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      2*(spinRadius 1 b : ℝ) ≤ b/2 := by
  obtain ⟨s,hs,H⟩ := noise_mul_log_pow_small 10 (ε := 1/16) (by norm_num)
  refine ⟨s+Real.exp 1,by linarith [Real.exp_pos 1],?_⟩
  intro b hb
  have hb₁ : 1 < b := by linarith [Real.exp_pos 1]
  have hlog : 1 ≤ Real.log b :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hb₁)).2 (by linarith)
  have hs' := H b (Real.log b) (by linarith [Real.exp_pos 1])
    (by linarith) (by linarith)
  unfold spinNoise at hs'
  rw [← div_eq_inv_mul] at hs'
  have h := (div_le_iff₀ (Real.sqrt_pos_of_pos (zero_lt_one.trans hb₁))).1 hs'
  have hroot : Real.sqrt b ≤ b := by
    have h₁ := Real.one_le_sqrt.mpr hb₁.le
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hb₁).le,
      mul_nonneg (sub_nonneg.mpr h₁) (Real.sqrt_nonneg b)]
  linarith [SpinLinearBounds.radius_le_of_log_ge_one hlog]

/-- Both exponential errors in the folded variance fit in the third
noise power. -/
theorem leading_tail_threshold (a c R V K : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hV : 0 < V) (hK : 0 < K) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b b' σ : ℝ, b₀ ≤ b → b₀ ≤ b' →
      |b'-b| ≤ K → 1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      2*Real.exp (-a*(spinRadius 1 b : ℝ))*V*(1+2*R)^2+
        2*V*(1+3*R)*(R*Real.exp (-c*((spinRadius 1 b : ℝ)/10))) ≤ spinNoise b^3 := by
  let α := min a (c/10)
  let C := 2*V*(1+2*R)^2+2*V*(1+3*R)*R
  obtain ⟨b₀,hb₀,H⟩ := adjacent_radius_tail_small α K C
    (lt_min ha (by positivity)) hK (by dsimp [C]; positivity) 0 3
  refine ⟨b₀,hb₀,?_⟩
  intro b b' σ hb hb' hdiff hσ hσ'
  have h₁ : Real.exp (-a*(spinRadius 1 b : ℝ)) ≤
      Real.exp (-α*(spinRadius 1 b : ℝ)) := by
    apply Real.exp_le_exp.mpr
    gcongr
    exact min_le_left _ _
  have h₂ : Real.exp (-c*((spinRadius 1 b : ℝ)/10)) ≤
      Real.exp (-α*(spinRadius 1 b : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [show -c*((spinRadius 1 b : ℝ)/10) = -(c/10)*(spinRadius 1 b : ℝ) by ring]
    gcongr
    exact min_le_right _ _
  have H' := (H b b' σ hb hb' hdiff hσ hσ').1
  simp only [pow_zero,mul_one] at H'
  calc
    _ ≤ 2*Real.exp (-α*(spinRadius 1 b : ℝ))*V*(1+2*R)^2+
        2*V*(1+3*R)*(R*Real.exp (-α*(spinRadius 1 b : ℝ))) := by gcongr
    _ = C*Real.exp (-α*(spinRadius 1 b : ℝ)) := by dsimp [C]; ring
    _ ≤ _ := H'

end SigmaModel.SpinSameAncestor
