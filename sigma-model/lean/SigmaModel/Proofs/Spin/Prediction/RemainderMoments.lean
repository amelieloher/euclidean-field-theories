module

public import SigmaModel.Proofs.Spin.Prediction.MomentBounds
public import SigmaModel.Proofs.Spin.Prediction.Predictor
public import SigmaModel.Proofs.Spin.MainDerivatives.WindowMoment

/-!
# Final remainder moments
L3509–L3510 and L3535. The pointwise estimates follow from the uncut
continuation and the cutoff vanishes on the exceptional set.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory Bg SpinContraction
open scoped ENNReal NNReal

theorem remainder_moments (n l : ℕ) (hn : 2 ≤ n) (p q : ℝ≥0)
    (hp : 1 ≤ p) (hq : 11*p ≤ q) (hq₂ : 2 < q) (A W : ℝ) (hA : 0 < A) (hW : 0 < W) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ o : Lattice,
    let S := spinWindow o (spinRadius 1 b)
    ∀ Y : S, Y.1 = o → ∀ (μ : Measure (Config S n)) [IsProbabilityMeasure μ],
    (∀ y : S, SpinLpLe μ q (fun v => ‖(v y : Amb n) - v Y‖)
      (W * spinNoise b * euclNorm (y.1-Y.1))) →
    ∀ (R : (S → Amb n) → Tensor n l), SpinTestNear b R →
      (∀ e : Sph n, R (fun _ => e) = 0) →
      spinSemi Y b 1 6 R ≤ ENNReal.ofReal (A * spinNoise b^3) →
      spinSemi Y b 1 10 (spinParallel Y R) ≤ ENNReal.ofReal (A * spinNoise b^4) →
      let F := fun v : Config S n => spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) •
        R (ambientConfig v)
      StronglyMeasurable F →
      SpinLpLe μ p F (C * spinNoise b^3) ∧
      SpinLpLe μ p (fun v => inner ℝ (F v) (harmonic l (v Y))) (C * spinNoise b^4) := by
  obtain ⟨C₆,b₆,hC₆,hb₆,H₆⟩ := SpinValue.proof 6 1 le_rfl
  obtain ⟨C₁₀,b₁₀,hC₁₀,hb₁₀,H₁₀⟩ := SpinValue.proof 10 1 le_rfl
  have hp₇ : 1 ≤ 7*p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  have hp₁₁ : 1 ≤ 11*p := one_le_mul_of_one_le_of_one_le (by norm_num) hp
  have h7q : 7*p ≤ q := le_trans (show 7*p ≤ 11*p by gcongr; norm_num) hq
  obtain ⟨W₇,hW₇,H₇⟩ := SpinWindowSizeMoment.proof (7*p) q W 1 hp₇ h7q hq₂ hW le_rfl
  obtain ⟨W₁₁,hW₁₁,H₁₁⟩ := SpinWindowSizeMoment.proof (11*p) q W 1 hp₁₁ hq hq₂ hW le_rfl
  let C := max (C₆*A*W₇^7) (C₁₀*A*W₁₁^11)
  let b₀ := max b₆ b₁₀
  refine ⟨C,b₀,(by positivity : 0 < C₆*A*W₇^7).trans_le (le_max_left _ _),
    hb₆.trans_le (le_max_left _ _),?_⟩
  intro b hb o S Y hY μ _ hch R hR hR₀ hR₆ hR₁₀ F hF
  have hb' : 1 < b := hb₆.trans_le ((le_max_left _ _).trans hb)
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  let sz := fun v : Config S n => (spinSize Y b 1 v).toReal
  have hsz₇ := H₇ S Y b n hb' μ hch
  have hsz₁₁ := H₁₁ S Y b n hb' μ hch
  have hvalue₆ (v : Config S n) (hv : spinGood b 3 v) :
      ENNReal.ofReal ‖R (ambientConfig v)‖ ≤
        ENNReal.ofReal C₆ * spinSize Y b 1 v^7 * ENNReal.ofReal (A*spinNoise b^3) :=
    (H₆ n b ((le_max_left _ _).trans hb) o Y hY R hR hR₀ v hv).trans (mul_le_mul_right hR₆ _)
  have hvalue₁₀ (v : Config S n) (hv : spinGood b 3 v) :
      ENNReal.ofReal ‖spinParallel Y R (ambientConfig v)‖ ≤
        ENNReal.ofReal C₁₀ * spinSize Y b 1 v^11 * ENNReal.ofReal (A*spinNoise b^4) :=
    (H₁₀ n b ((le_max_right _ _).trans hb) o Y hY (spinParallel Y R)
      (spinParallel_near hn Y R hR) (fun e => by
        change inner ℝ (R (fun _ => e)) _ = 0
        rw [hR₀ e,inner_zero_left]) v hv).trans
      (mul_le_mul_right hR₁₀ _)
  have hbound₆ (v : Config S n) : ‖F v‖ ≤ C₆*(A*spinNoise b^3)*sz v^7 :=
    cutoff_value_bound hb' (by positivity) hC₆.le hvalue₆ v
  let FP := fun v : Config S n => inner ℝ (F v) (harmonic l (v Y))
  have hFP : StronglyMeasurable FP := by
    refine hF.inner ?_
    exact ((measurable_harmonic l).comp
      (measurable_subtype_coe.comp (measurable_pi_apply Y))).stronglyMeasurable
  have hbound₁₀ (v : Config S n) : ‖FP v‖ ≤ C₁₀*(A*spinNoise b^4)*sz v^11 := by
    have h := cutoff_value_bound hb' (by positivity) hC₁₀.le hvalue₁₀ v
    change ‖inner ℝ (spinChordCutoff (descendingCutoff 1 2) b (ambientConfig v) •
      R (ambientConfig v)) (harmonic l (v Y))‖ ≤ _
    rw [real_inner_smul_left]
    exact h
  have h₆ := lp_mono_power μ p 7 (by norm_num) sz (fun _ => ENNReal.toReal_nonneg)
    hsz₇.1 F hF _ W₇ (by positivity) hW₇.le hbound₆ hsz₇
  have h₁₀ := lp_mono_power μ p 11 (by norm_num) sz (fun _ => ENNReal.toReal_nonneg)
    hsz₁₁.1 FP hFP _ W₁₁ (by positivity) hW₁₁.le hbound₁₀ hsz₁₁
  refine ⟨⟨hF,h₆.2.trans ?_⟩,⟨hFP,h₁₀.2.trans ?_⟩⟩
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ = C₆*A*W₇^7 * spinNoise b^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ = C₁₀*A*W₁₁^11 * spinNoise b^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SigmaModel.SpinPredictionBounds
