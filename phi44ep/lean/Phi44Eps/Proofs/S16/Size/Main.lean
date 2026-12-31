module

public import Phi44Eps.Statements.S16.Size
import Phi44Eps.Proofs.Foundations.Suprema.WeightedField
import Phi44Eps.Proofs.S15.Fluctuations.Main
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Size.Mean
import Phi44Eps.Proofs.S16.Size.Tails
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Lemma 16.2(i): the moments and the Gaussian tail of the size of an observation

Paper `paper/phi44eps.tex`, line 6095, proof lines 6103–6115. The fluctuation `s^{(3+α)/2}(h_s - E_{R,h}[h_s])` satisfies the bounds of Lemma 15.4, and the supremum with the logarithmic weight is
`weightedFieldSupremum`. This is the tail (`fluct_tail`). With the size of the mean (`size_mean_le`) it gives the moments.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace NaturalSize

private theorem measurable_size (M : ObsModel) (s : ℝ) (x : TorusSite M.N) (b : M.Fld) : Measurable fun k : M.Fld => M.size s x (k - b) := by
  refine Measurable.const_add (Measurable.iSup fun z => ?_) 1
  have h1 : Measurable fun k : M.Fld => |(k - b) z| := (by fun_prop : Continuous fun k : M.Fld => |k z - b z|).measurable
  exact (h1.const_mul _).div_const _

/-- The tail for all `t ≥ 0`, from the tail for large `t`. -/
private theorem extend_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {A C c : ℝ} (hA : 0 < A) (hC : 0 < C) (hc : 0 < c)
    (h : ∀ t : ℝ, C ≤ t → P.real {ω | t * √A < Y ω} ≤ C * Real.exp (-c * t ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < Y ω} ≤ (3 + C + A / c + C ^ 2 * A) * Real.exp (-(t ^ 2 / (3 + C + A / c + C ^ 2 * A))) := by
  set D := 3 + C + A / c + C ^ 2 * A with hD
  have h1 : 0 < A / c := div_pos hA hc
  have h2 : 0 < C ^ 2 * A := by positivity
  have hD0 : 0 < D := by positivity
  have hA2 : 0 < √A := Real.sqrt_pos.2 hA
  rcases le_total C (t / √A) with hle | hle
  · have h3 := h _ hle
    rw [div_mul_cancel₀ _ hA2.ne', div_pow, Real.sq_sqrt hA.le] at h3
    refine h3.trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hD0.le)
    rw [neg_mul, neg_le_neg_iff, show c * (t ^ 2 / A) = t ^ 2 / (A / c) by field_simp]
    exact div_le_div_of_nonneg_left (sq_nonneg t) h1 (by linarith)
  · rw [div_le_iff₀ hA2] at hle
    have h3 : t ^ 2 ≤ C ^ 2 * A := by
      calc t ^ 2 ≤ (C * √A) ^ 2 := pow_le_pow_left₀ ht hle 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hA.le]
    have h4 : t ^ 2 / D ≤ 1 := (div_le_one hD0).2 (by linarith)
    have h5 : Real.exp (-1) ≤ Real.exp (-(t ^ 2 / D)) := Real.exp_le_exp.2 (neg_le_neg h4)
    have h6 : 1 ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      linarith [Real.exp_one_lt_d9]
    calc P.real {ω | t < Y ω} ≤ 1 := measureReal_le_one
      _ ≤ 3 * Real.exp (-1) := h6
      _ ≤ _ := mul_le_mul (by linarith) h5 (Real.exp_pos _).le hD0.le

/-- **The tail of the fluctuation** (lines 6109–6115). -/
private theorem fluct_tail : ForObsSettings fun _ D M _ Rmax => ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax →
    ∀ (x : TorusSite M.N) (t : ℝ), 0 ≤ t →
      (M.obsLaw s R h).real {k | t < M.size s x (k - fieldMean (M.obsLaw s R h)) - 1} ≤ D * Real.exp (-(t ^ 2 / D)) := fun K => by
  obtain ⟨C, c, hC, hc, hsup⟩ := weightedFieldSupremum
  obtain ⟨Cw, H⟩ := observationFluctuations.exists
  obtain ⟨A, hA, H⟩ := H K
  obtain ⟨δ, H⟩ := Eventually.exists H
  obtain ⟨gw, H⟩ := H.exists
  refine Eventually.of_forall fun c₁ => ⟨3 + C + A / c + C ^ 2 * A, by positivity, 1, one_pos, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with Rstar ⟨ε₀, hε₀, H⟩ hR1
  refine ⟨min (ε₀ / 2) (1 / 5), lt_min (half_pos hε₀) (by norm_num), fun M gbar Rmax _ hM R h hb s hs hsR hsm x t ht => ?_⟩
  have hAd := hM.isAdmissible (min_le_right _ _) (by linarith)
  have hε : M.ε < ε₀ := (hM.ε_le.trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)
  have hs1 : Rstar ≤ s := hM.Rstar_le.trans hs
  have hs0 : 0 < s := by linarith
  have hbase : ENNReal.ofReal s ≤ R ∧ R ≤ ENNReal.ofReal Rmax ∨ R = ⊤ ∧ h = 0 := hb.le_or_top.imp (fun h1 => ⟨hsR, h1⟩) fun h1 => ⟨h1, hb.base.base.chain.2 h1⟩
  obtain ⟨-, w1, w2⟩ := H M.ε hM.ε_pos hε M.g hAd.param.1 M.lam M.N Rmax hM.good s R h hs1 hsm hbase
  have hμ : IsProbabilityMeasure (M.obsLaw s R h) := ObsLaws.isProbabilityMeasure_obsLaw hAd.param.1 s R h
  have hq : 0 < s ^ ((3 + alphaExp M.ε) / 2) := Real.rpow_pos_of_pos hs0 _
  have h1 := hsup M.N s A (hR1.trans hs1) hA M.Fld (M.obsLaw s R h) (fun k x => s ^ ((3 + alphaExp M.ε) / 2) * (k x - fieldMean (M.obsLaw s R h) x)) (by fun_prop) w1 w2 x
  refine extend_tail hA hC hc (Y := fun k => M.size s x (k - fieldMean (M.obsLaw s R h)) - 1) (fun t ht => ?_) ht
  have e (k : M.Fld) : M.size s x (k - fieldMean (M.obsLaw s R h)) - 1 =
      ⨆ z : TorusSite M.N, |s ^ ((3 + alphaExp M.ε) / 2) * (k z - fieldMean (M.obsLaw s R h) z)| / √(Real.log (Real.exp 1 + torusNorm (z - x) / s)) := by
    rw [ObsModel.size, obsSize, add_sub_cancel_left]
    simp only [abs_mul, abs_of_pos hq, Pi.sub_apply]
  simp only [e]
  exact h1 t ht

end NaturalSize

open NaturalSize

/-- **Lemma 16.2(i), Natural size, Gaussian tail** (`Phi44Eps.ObsNaturalSize.partTail.Stmt`, line 6095). -/
theorem obsNaturalSizeTail : Phi44Eps.ObsNaturalSize.partTail.Stmt :=
  fluct_tail.mono fun c₁ C M gbar Rmax H R h hb s h1 h2 h3 x t ht => by
    simpa only [lt_sub_iff_add_lt'] using H R h hb s h1 h2 h3 x t ht

/-- **Lemma 16.2(i), Natural size, moments** (`Phi44Eps.ObsNaturalSize.partMoments.Stmt`, line 6095). -/
theorem obsNaturalSizeMoments : Phi44Eps.ObsNaturalSize.partMoments.Stmt := by
  refine forObsSettingsMoments_of size_mean_le fluct_tail fun c₁ C D _ _ hC hD => ?_
  refine ⟨fun m => (1 + C) ^ m * tailMoment D m, fun m => mul_pos (Real.rpow_pos_of_pos (by linarith) m) (one_pos.trans_le (one_le_tailMoment hD m)), ?_⟩
  intro M _ Rmax hM hs2 _ hmean htail R h hb s hs hsR hsm x m hm
  have hs0 : 0 < s := by linarith
  have hμ : IsProbabilityMeasure (M.obsLaw s R h) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 s R h
  set b := fieldMean (M.obsLaw s R h) with hbd
  set B : ℝ := (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (div_nonneg hs0.le ENNReal.toReal_nonneg) _) (zero_le_one.trans (one_le_obsSize ENNReal.toReal_nonneg x h))
  -- the size of the mean
  have hb1 : M.size s x b ≤ (1 + C) * (1 + B) := by
    have h1 : M.size s x b ≤ 1 + C * B := by
      rcases eq_or_ne R ⊤ with rfl | htop
      · have h0 : h = 0 := hb.base.base.chain.2 rfl
        have h2 : b = 0 := funext fun z => by
          have h3 := abs_obs_mean_le hM hb.base.base hs0 hsR z
          have h4 : absField h = 0 := by rw [h0]; exact funext fun y => abs_zero
          have h5 : h z = 0 := congrFun h0 z
          rw [h4, Matrix.mulVec_zero, h5, Pi.zero_apply, abs_zero, add_zero] at h3
          exact abs_nonpos_iff.1 h3
        rw [h2]
        refine (obsSize_le (B := 0) hs0 fun z => ?_).trans (add_le_add le_rfl (mul_nonneg hC.le hB0))
        rw [Pi.zero_apply, abs_zero, mul_zero, zero_mul]
      · have hR : R ≤ .ofReal Rmax := hb.le_or_top.resolve_right htop
        have h2 : ENNReal.ofReal R.toReal = R := ENNReal.ofReal_toReal htop
        have h3 := hmean R.toReal h (by
          have h4 := hb.base.base.lt
          rw [← h2] at h4
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h4) (ENNReal.toReal_le_of_le_ofReal (by linarith) hR) s hs ((ENNReal.ofReal_le_iff_le_toReal htop).1 hsR) x
        rwa [h2] at h3
    nlinarith
  -- the fluctuation
  have hY0 (k : M.Fld) : 0 ≤ M.size s x (k - b) - 1 := sub_nonneg.2 (one_le_obsSize hs0.le x _)
  have hYm : Measurable fun k : M.Fld => M.size s x (k - b) - 1 := (measurable_size M s x b).sub_const 1
  obtain ⟨i1, i2⟩ := integral_rpow_of_tail hD hYm hY0 (htail R h hb s hs hsR hsm x) m
  have hsize0 (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize hs0.le x k)
  have hpt (k : M.Fld) : M.size s x k ^ m ≤ ((1 + C) * (1 + B)) ^ m * (1 + (M.size s x (k - b) - 1)) ^ m := by
    rw [← Real.mul_rpow (by positivity) (by linarith [hY0 k])]
    refine Real.rpow_le_rpow (hsize0 k) ((obsSize_le_add hs0 x k b).trans ?_) hm
    have h1 : 1 ≤ (1 + C) * (1 + B) := by nlinarith [mul_nonneg hC.le hB0]
    have h2 := mul_le_mul_of_nonneg_right h1 (hY0 k)
    change M.size s x b + (M.size s x (k - b) - 1) ≤ _
    linarith
  have hmeas : Measurable fun k : M.Fld => M.size s x k ^ m := by
    have h1 := measurable_size M s x 0
    simp only [sub_zero] at h1
    exact h1.pow_const m
  have hint : Integrable (fun k => M.size s x k ^ m) (M.obsLaw s R h) :=
    (i1.const_mul _).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsize0 k) m)]
      exact hpt k)
  refine ⟨hint, (integral_mono hint (i1.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left i2 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by linarith) (by linarith)]
  ring

end Phi44Eps.Proofs
