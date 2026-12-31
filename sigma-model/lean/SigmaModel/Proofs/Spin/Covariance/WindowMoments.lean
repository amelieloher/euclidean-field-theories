module

public import SigmaModel.Proofs.Spin.Covariance.HalfCutoffTail
public import SigmaModel.Proofs.Spin.MainDerivatives.WindowMoment
public import SigmaModel.Proofs.Spin.Covariance.RemainderMoment

/-! L3693 and L3706. A sixth size moment and a half-cutoff exceptional
probability are uniform in the window radius. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal

theorem spin_lp_integral_six {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : SpinLpLe μ 6 f K) (h₀ : ∀ q, 0 ≤ f q) :
    Integrable (fun q => f q^6) μ ∧ (∫ q, f q^6 ∂μ) ≤ K^6 := by
  have hbound : eLpNorm f 6 μ ≤ ENNReal.ofReal K := hf.2
  have hLp : MemLp f 6 μ := by
    rw [memLp_iff]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have hInt := hLp.integrable_norm_pow (by norm_num)
  have he (q : Ω) : ‖f q‖ = f q := Real.norm_of_nonneg (h₀ q)
  simp_rw [he] at hInt
  refine ⟨hInt,?_⟩
  have hNorm := eLpNorm_norm_rpow (μ := μ) f hf.1.aestronglyMeasurable (by norm_num : (0:ℝ) < 6)
    (p := 1)
  norm_num at hNorm
  simp_rw [abs_of_nonneg (h₀ _)] at hNorm
  have hB := ENNReal.rpow_le_rpow hf.2 (by norm_num : (0:ℝ) ≤ 6)
  rw [ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)] at hB
  norm_num at hB
  rw [← hNorm] at hB
  have hsm : StronglyMeasurable (fun q => f q^6) := hf.1.pow _
  rw [eLpNorm_one_eq_lintegral_enorm hsm.aestronglyMeasurable] at hB
  simp_rw [Real.enorm_of_nonneg (pow_nonneg (h₀ _) _)] at hB
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun q => pow_nonneg (h₀ q) _)] at hB
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hK _)).1 hB

/-- Uniform moments of every lifted window of radius r(b), and a bad-event
probability at the smaller half-cutoff. -/
theorem lifted_size_and_tail (K : ℝ) (hK : 1 ≤ K) (M : ℝ) :
    ∃ T b₀ : ℝ, 0 < T ∧ 1 < b₀ ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (P : Periods G) (b : ℝ) (μ : Measure (Config G n)) [IsProbabilityMeasure μ],
    b₀ ≤ b →
    (∀ x : Lattice, ∀ d : Fin 2, ∀ p : ℕ, Even p → 2 ≤ p →
      (p:ℝ) ≤ Real.log b^(3/2:ℝ) →
      eLpNorm (fun v => (v (P.proj (x+unitStep d)) : Amb n)-v (P.proj x))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K*(Real.sqrt p+1)*spinNoise b)) →
    ∀ o : Lattice,
    let S := spinWindow o (spinRadius 1 b)
    let ν := μ.map (spinRestrict P S)
    let z : S := ⟨o,spinWindow_centre _ _⟩
    Integrable (fun q => (spinSize z b 1 q).toReal^6) ν ∧
    (∫ q, (spinSize z b 1 q).toReal^6 ∂ν) ≤ T ∧
    ν {q | ¬ spinGood b (1/2) q} ≤ ENNReal.ofReal (b^(-M)) := by
  obtain ⟨b₁,hb₁,H₁⟩ := lifted_chords K hK M
  obtain ⟨c,C,b₂,hc,hC,hb₂,H₂⟩ := bond_tail K hK
  obtain ⟨b₃,hb₃,H₃⟩ := half_window_tail hc hC M
  let W := 2*K*(Real.sqrt 6+1)
  obtain ⟨T,hT,HT⟩ := SpinWindowSizeMoment.proof 6 6 W 1 (by norm_num) le_rfl
    (by norm_num) (by dsimp [W]; positivity) le_rfl
  let b₀ := max b₁ (max b₂ (max b₃ (Real.exp 6)))
  refine ⟨T^6,b₀,by positivity,hb₁.trans_le (le_max_left _ _),?_⟩
  intro G _ _ n P b μ _ hb hch o S ν z
  have hgb : 1 < b := hb₁.trans_le ((le_max_left _ _).trans hb)
  have hmp := lift_measurePreserving P S μ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).2 inferInstance
  have hlog : 6 ≤ Real.log b := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 6)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  have hq : (6:ℝ) ≤ Real.log b^(3/2:ℝ) := hlog.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log b)
      (by norm_num : (1:ℝ) ≤ 3/2))
  have hch' := (H₁ P b μ ((le_max_left _ _).trans hb) hch o).2 6 (by decide) (by decide) hq z
  have hh (y : S) : SpinLpLe ν 6 (fun q => ‖(q y : Amb n)-q z‖)
      (W*spinNoise b*euclNorm (y.1-z.1)) :=
    by
    refine ⟨(hch' y).1.norm,?_⟩
    rw [eLpNorm_norm _ (hch' y).1.aestronglyMeasurable]
    simpa [W] using (hch' y).2
  have hmoment := HT S z b n hgb ν hh
  obtain ⟨hi,hm⟩ := spin_lp_integral_six ν _ T hT.le hmoment (fun _ => ENNReal.toReal_nonneg)
  refine ⟨hi,hm,H₃ b ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb))) o ν ?_⟩
  intro e he
  have hcont : Continuous (fun q : Config S n => (q e.2 : Amb n)-q e.1) := by fun_prop
  apply H₂ ν b _ ((le_max_left _ _).trans ((le_max_right _ _).trans hb)) hcont.stronglyMeasurable
  intro p hp hp₂ hmax
  rw [← eLpNorm_comp_measurePreserving hcont.stronglyMeasurable.aestronglyMeasurable hmp]
  obtain ⟨d,hd⟩ := (Finset.mem_filter.mp he).2
  change eLpNorm (fun q : Config G n => (q (P.proj e.2.1) : Amb n)-q (P.proj e.1.1)) _ μ ≤ _
  rw [hd]
  exact hch e.1.1 d p hp hp₂ hmax

end SigmaModel.SpinCovarianceProof
