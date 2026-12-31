module

public import SigmaModel.Proofs.Spin.SameAncestor.Transfer
public import SigmaModel.Proofs.Spin.MainDerivatives.WindowMoment
public import SigmaModel.Proofs.Spin.Prediction.LiftedMoments

/-! L3693–L3698 and L3727: averaging the fixed-output bound using a
sixth moment of the lifted window size and the exceptional-event probability. -/

public section

namespace SigmaModel.SpinSameAncestor

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal

/-- A controlled error on the good event with a vanishing auxiliary
variance on the bad event gives an integrated error. -/
theorem good_variance_average {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (good : Set X) (hg : MeasurableSet good)
    (f size : X → ℝ) (hf : Integrable f μ) (hs : Integrable (fun x => size x^6) μ)
    (C K g δ lead : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hg₀ : 0 ≤ g)
    (hsize : (∫ x, size x^6 ∂μ) ≤ K)
    (hbad : μ goodᶜ ≤ ENNReal.ofReal (g^3)) (hLead : |lead| ≤ K*g^2)
    (hGood : ∀ x ∈ good, |f x-lead| ≤ C*(g^4*δ^2*size x^6+g^5))
    (hZero : ∀ x ∉ good, f x = 0) :
    |(∫ x, f x ∂μ)-lead| ≤ C*K*g^4*δ^2+(C+K)*g^5 := by
  classical
  let Bad := goodᶜ.indicator (fun _ : X => |lead|)
  have hBad : Integrable Bad μ := (integrable_const _).indicator hg.compl
  have hdom (x : X) : |f x-lead| ≤ C*g^4*δ^2*size x^6+C*g^5+Bad x := by
    by_cases hx : x ∈ good
    · simpa [Bad,hx, mul_add, mul_assoc] using hGood x hx
    · simp only [Bad,Set.indicator_of_mem (show x ∈ goodᶜ from hx),hZero x hx,
        zero_sub,abs_neg]
      linarith [show 0 ≤ C*g^4*δ^2*size x^6+C*g^5 by positivity]
  have hD := ((hs.const_mul (C*g^4*δ^2)).add (integrable_const (C*g^5))).add hBad
  have hI := (hf.sub (integrable_const lead)).norm
  have hbad' : μ.real goodᶜ ≤ g^3 := by
    simpa [Measure.real,ENNReal.toReal_ofReal (pow_nonneg hg₀ _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
  have hB : (∫ x, Bad x ∂μ) ≤ K*g^5 := by
    rw [show (∫ x, Bad x ∂μ) = |lead| * μ.real goodᶜ by
      simp [Bad,integral_indicator hg.compl,mul_comm]]
    exact (mul_le_mul hLead hbad' ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring)
  have hconst : (∫ _ : X, lead ∂μ) = lead := by simp
  rw [← hconst,← integral_sub hf (integrable_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hI hD (fun x => by simpa [Real.norm_eq_abs] using hdom x)).trans ?_
  change (∫ x, C*g^4*δ^2*size x^6+C*g^5+Bad x ∂μ) ≤ _
  have hD₁ : Integrable (fun x => C*g^4*δ^2*size x^6) μ := hs.const_mul _
  have hD₂ : Integrable (fun x => C*g^4*δ^2*size x^6+C*g^5) μ :=
    hD₁.add (integrable_const _)
  rw [integral_add hD₂ hBad,integral_add hD₁ (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have h := mul_le_mul_of_nonneg_left hsize (show 0 ≤ C*g^4*δ^2 by positivity)
  nlinarith only [h,hB]

/-- The lifted chord bound at order six supplies a sixth moment of the
output-size envelope, uniformly in the window radius. -/
theorem lifted_size_six (C J : ℝ) (hC : 0 < C) (hJ : 1 ≤ J) :
    ∃ B : ℝ, 0 < B ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) (S : Finset Lattice) (Y : S) (b : ℝ) (_hb : 1 < b)
      (μ : Measure (Config G n)) [IsProbabilityMeasure μ]
      (_hch : ∀ y : S, SpinLpLe (μ.map (spinRestrict T S)) 6
        (fun v => (v y : Amb n)-v Y) (C*spinNoise b*euclNorm (y.1-Y.1))),
      let size := fun v => (spinSize Y b J (spinRestrict T S v)).toReal
      Integrable (fun v => size v^6) μ ∧ (∫ v, size v^6 ∂μ) ≤ B := by
  obtain ⟨B,hB,HB⟩ := SpinWindowSizeMoment.proof 6 6 C J (by norm_num) le_rfl
    (by norm_num) hC hJ
  refine ⟨B^6,by positivity,?_⟩
  intro G _ _ n T S Y b hb μ _ hch size
  let ν := μ.map (spinRestrict T S)
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (lift_measurePreserving T S μ).measurable.aemeasurable).2
      inferInstance
  have hch' (y : S) : SpinLpLe ν 6 (fun v => ‖(v y : Amb n)-v Y‖)
      (C*spinNoise b*euclNorm (y.1-Y.1)) := by
    refine ⟨(hch y).1.norm,?_⟩
    rw [eLpNorm_norm _ (hch y).1.aestronglyMeasurable]
    exact (hch y).2
  have hLp := lp_lift T S μ 6 _ B (HB S Y b n hb ν hch')
  change SpinLpLe μ 6 size B at hLp
  have hMem : MemLp size 6 μ := by
    rw [memLp_iff]
    exact hLp.2.trans_lt ENNReal.ofReal_lt_top
  have hI := hMem.integrable_norm_pow (by decide : (6:ℕ) ≠ 0)
  have he (v) : ‖size v‖^6 = size v^6 := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have hb' : (eLpNorm size 6 μ).toReal ≤ B := by
    have h := hLp.2
    change eLpNorm size 6 μ ≤ ENNReal.ofReal B at h
    simpa only [ENNReal.toReal_ofReal hB.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  refine ⟨by simpa only [he] using hI,?_⟩
  have hnorm : eLpNorm size 6 μ ^ 6 = ∫⁻ z, ‖size z‖ₑ^6 ∂μ := by
    have hnorm₀ (p : ℕ) (hp : p ≠ 0) :
        eLpNorm size (p : ℝ≥0∞) μ ^ p = ∫⁻ z, ‖size z‖ₑ^p ∂μ := by
      simpa only [ENNReal.rpow_natCast,ENNReal.coe_natCast,NNReal.coe_natCast] using
        eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (p:ℝ≥0)) (by exact_mod_cast hp)
          hLp.1.aestronglyMeasurable
    exact hnorm₀ 6 (by decide)
  have H' := ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at H'
  rw [← hnorm] at H'
  have H := congrArg ENNReal.toReal H'
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _),
    ENNReal.toReal_pow] at H
  rw [← show (∫ v, ‖size v‖^6 ∂μ) = ∫ v, size v^6 ∂μ by simp_rw [he], H]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hb' 6

end SigmaModel.SpinSameAncestor
