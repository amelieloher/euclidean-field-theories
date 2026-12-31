module

public import Phi44Eps.Statements.Foundations.FndB.GammaTwo
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# `γ₂` as an integral over a part of the unit square

Background for `paper/phi44eps.tex`, lines 409 and 8045. The target is `gammaTwoSquare`: `gammaTwo_eq_kernel` for the symmetric kernel `Q'`, restricted to the set where `|q₁|` is the
largest of the three lengths. Up to a null set the three cyclic images of this set are a partition. In bipolar coordinates the set is `t₁, t₂ ≤ 1`, `t₁ + t₂ ≥ 1`, and `t₁ = s²`,
`t₂ = u²` give the integral over the square.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

open GammaTwo

/-- The set where the first number is the largest. -/
private def firstMax : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1}

private theorem measurableSet_firstMax : MeasurableSet firstMax :=
  (measurableSet_le measurable_snd.fst measurable_fst).inter (measurableSet_le measurable_snd.snd measurable_fst)

private noncomputable def maxKernel : ℝ × ℝ × ℝ → ℝ≥0∞ := firstMax.indicator fun p => .ofReal (symKernel p)

private theorem measurable_symKernel : Measurable symKernel := by
  have := measurable_sig
  unfold symKernel
  fun_prop

private theorem measurable_maxKernel : Measurable maxKernel := measurable_symKernel.ennreal_ofReal.indicator measurableSet_firstMax

private theorem homKernel_maxKernel : HomKernel maxKernel := by
  intro c p hc h1 h2 h3
  have hiff : c • p ∈ firstMax ↔ p ∈ firstMax := by
    simp only [firstMax, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_le_mul_iff_right₀ hc]
  have hpow : (c ^ (3 / 2 : ℝ)) ^ 4 = (c ^ (-6 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_neg hc.le]; norm_num
  unfold maxKernel
  by_cases hp : p ∈ firstMax
  · rw [indicator_of_mem hp, indicator_of_mem (hiff.2 hp), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold symKernel
    rw [sig_smul hc h1 h2 h3]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Real.mul_rpow hc.le h1, Real.mul_rpow hc.le h2, Real.mul_rpow hc.le h3]
    calc _ = 1 / ((c ^ (3 / 2 : ℝ)) ^ 4 * (p.1 ^ (3 / 2 : ℝ) * p.2.1 ^ (3 / 2 : ℝ) * p.2.2 ^ (3 / 2 : ℝ) * sig p)) := by congr 1; ring
      _ = _ := by rw [hpow, one_div, mul_inv, inv_inv, one_div]
  · rw [indicator_of_notMem hp, indicator_of_notMem (hiff.not.2 hp), mul_zero]

/-- Ties are a null set. -/
private theorem ae_fst_ne : ∀ᵐ q : Space × Space, (lengths q).1 ≠ (lengths q).2.1 := by
  have hm : MeasurableSet {q : Space × Space | (lengths q).1 ≠ (lengths q).2.1} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_lengths) (measurable_fst.comp (measurable_snd.comp measurable_lengths))).compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  refine Eventually.of_forall fun x => ?_
  have h : ∀ᵐ y : Space, y ∉ Metric.sphere (0 : Space) ‖x‖ := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 ‖x‖)
  filter_upwards [h] with y hy hxy
  exact hy (mem_sphere_zero_iff_norm.2 hxy.symm)

private theorem symKernel_rot (p : ℝ × ℝ × ℝ) : symKernel (rot p) = symKernel p := by
  unfold symKernel
  rw [sig_rot]
  simp only [rot]
  congr 1
  ring

private theorem sum_maxKernel : ∀ᵐ q, maxKernel (lengths q) + maxKernel (rot (lengths q)) + maxKernel (rot (rot (lengths q))) = .ofReal (symKernel (lengths q)) := by
  have h2 : ∀ᵐ q, (rot (lengths q)).1 ≠ (rot (lengths q)).2.1 :=
    (measurePreserving_cycle.quasiMeasurePreserving.ae ae_fst_ne).mono fun q hq => by rwa [lengths_cycle] at hq
  have h3 : ∀ᵐ q, (rot (rot (lengths q))).1 ≠ (rot (rot (lengths q))).2.1 :=
    (measurePreserving_cycle.quasiMeasurePreserving.ae h2).mono fun q hq => by rwa [lengths_cycle] at hq
  filter_upwards [ae_fst_ne, h2, h3] with q h1 h2 h3
  unfold maxKernel
  simp only [indicator, symKernel_rot]
  generalize ENNReal.ofReal (symKernel (lengths q)) = k
  generalize lengths q = p at h1 h2 h3
  obtain ⟨a, b, d⟩ := p
  simp only [rot, firstMax, mem_ofPred_eq] at h1 h2 h3 ⊢
  rcases lt_or_gt_of_ne h1 with hab | hab <;> rcases lt_or_gt_of_ne h2 with hbd | hbd <;> rcases lt_or_gt_of_ne h3 with hda | hda
  · linarith
  · simp [hab.not_ge, hbd.not_ge, hbd.le, hda.le]
  · simp [hab.not_ge, hab.le, hbd.not_ge, hbd.le, hda.not_ge]
  · simp [hab.not_ge, hab.le, hbd.not_ge, hbd.le, hda.not_ge]
  · simp [hab.not_ge, hab.le, hbd.not_ge, hbd.le, hda.not_ge, hda.le]
  · simp [hab.not_ge, hab.le, hbd.not_ge, hbd.le, hda.not_ge, hda.le]
  · simp [hab.not_ge, hab.le, hbd.not_ge, hbd.le, hda.not_ge, hda.le]
  · linarith

/-- The substitution `t = s²` on the unit interval. -/
private theorem lintegral_sq (F : ℝ → ℝ≥0∞) : ∫⁻ t in Ioc (0 : ℝ) 1, F t = ∫⁻ s in Ioc (0 : ℝ) 1, .ofReal (2 * s) * F (s ^ 2) := by
  have himg : (fun s : ℝ => s ^ 2) '' Ioc 0 1 = Ioc 0 1 := by
    ext t
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, pow_le_one₀ h0.le h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨√t, ⟨Real.sqrt_pos.2 h0, Real.sqrt_le_one.2 h1⟩, Real.sq_sqrt h0.le⟩
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioc 0 1) := fun s hs u hu h => (sq_eq_sq₀ hs.1.le hu.1.le).1 h
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc (fun s _ => (hasDerivAt_pow 2 s).hasDerivWithinAt) hinj F
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs0 : 0 < s := hs.1
  rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, abs_of_pos (by positivity)]

private noncomputable def squareIntegrand (p : ℝ × ℝ) : ℝ := 1 / (1 + p.1 ^ 3 + p.2 ^ 3)

private theorem measurable_squareIntegrand : Measurable squareIntegrand := by unfold squareIntegrand; fun_prop

private def outerSquare : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}

private theorem measurableSet_outerSquare : MeasurableSet outerSquare :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter (measurableSet_le measurable_const ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))

/-- The integrand on the unit square in the variables `t₁, t₂`. -/
private noncomputable def slice (p : ℝ × ℝ) : ℝ≥0∞ := if 1 ≤ p.1 + p.2 then .ofReal (p.1 * p.2 * symKernel (1, p)) else 0

private theorem kernel_slice (t r : ℝ) : bipolarSet.indicator (fun t => ENNReal.ofReal (t.1 * t.2) * maxKernel (1, t)) (t, r) =
    (Ioc (0 : ℝ) 1).indicator (fun t => (Ioc (0 : ℝ) 1).indicator (fun r => slice (t, r)) r) t := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hr]
      have hmax : ((1 : ℝ), t, r) ∈ firstMax := ⟨ht.2, hr.2⟩
      by_cases h : 1 ≤ t + r
      · have hb : (t, r) ∈ bipolarSet := ⟨ht.1, abs_le.2 ⟨by linarith, by linarith [ht.2, hr.1]⟩, by linarith [ht.1, hr.2]⟩
        rw [indicator_of_mem hb, slice, ite_eq_left h, maxKernel, indicator_of_mem hmax, ← ENNReal.ofReal_mul (mul_nonneg ht.1.le hr.1.le)]
      · have hb : (t, r) ∉ bipolarSet := fun hb => h (by have := neg_le_of_abs_le hb.2.1; dsimp only at this; linarith)
        rw [indicator_of_notMem hb, slice, ite_eq_right h]
    · rw [indicator_of_notMem hr]
      by_cases hb : (t, r) ∈ bipolarSet
      · rw [indicator_of_mem hb]
        have h0 : 0 ≤ r := (abs_nonneg _).trans hb.2.1
        rcases h0.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hmax : ((1 : ℝ), t, r) ∉ firstMax := fun h => hr ⟨h0, h.2⟩
          rw [maxKernel, indicator_of_notMem hmax, mul_zero]
      · rw [indicator_of_notMem hb]
  · rw [indicator_of_notMem ht]
    by_cases hb : (t, r) ∈ bipolarSet
    · have hmax : ((1 : ℝ), t, r) ∉ firstMax := fun h => ht ⟨hb.1, h.1⟩
      rw [indicator_of_mem hb, maxKernel, indicator_of_notMem hmax, mul_zero]
    · rw [indicator_of_notMem hb]

private theorem slice_sq {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    ENNReal.ofReal (2 * s) * (.ofReal (2 * u) * slice (s ^ 2, u ^ 2)) = 4 * if 1 ≤ s ^ 2 + u ^ 2 then .ofReal (squareIntegrand (s, u)) else 0 := by
  have hpow {x : ℝ} (hx : 0 < x) : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 3]; norm_num
  unfold slice
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [symKernel, sig, squareIntegrand, Real.one_rpow, hpow hs, hpow hu]
    field_simp
    norm_num
  · simp only [mul_zero]

private theorem square_slice (s u : ℝ) : outerSquare.indicator (fun p => ENNReal.ofReal (squareIntegrand p)) (s, u) =
    (Icc (0 : ℝ) 1).indicator (fun s => (Icc (0 : ℝ) 1).indicator (fun u => if 1 ≤ s ^ 2 + u ^ 2 then .ofReal (squareIntegrand (s, u)) else 0) u) s := by
  simp only [indicator, outerSquare, mem_ofPred_eq]
  by_cases h1 : s ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : u ∈ Icc (0 : ℝ) 1 <;> simp only [h1, h2, true_and, false_and, and_false, ite_true, ite_false]

private theorem lintegral_maxKernel : ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * maxKernel (1, t) = 4 * ∫⁻ p in outerSquare, .ofReal (squareIntegrand p) := by
  have hm1 : Measurable fun t : ℝ × ℝ => ENNReal.ofReal (t.1 * t.2) * maxKernel (1, t) :=
    (by fun_prop : Measurable fun t : ℝ × ℝ => ENNReal.ofReal (t.1 * t.2)).mul (measurable_maxKernel.comp measurable_prodMk_left)
  have hL : ∫⁻ t in bipolarSet, .ofReal (t.1 * t.2) * maxKernel (1, t) = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ r in Ioc (0 : ℝ) 1, slice (t, r) := by
    rw [← lintegral_indicator measurableSet_bipolarSet, Measure.volume_eq_prod, lintegral_prod _ (hm1.indicator measurableSet_bipolarSet).aemeasurable,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    simp_rw [kernel_slice]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp only [indicator_of_mem ht]
      rw [lintegral_indicator measurableSet_Ioc]
    · simp only [indicator_of_notMem ht, lintegral_zero]
  have hR : ∫⁻ p in outerSquare, .ofReal (squareIntegrand p) =
      ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ u in Ioc (0 : ℝ) 1, if 1 ≤ s ^ 2 + u ^ 2 then .ofReal (squareIntegrand (s, u)) else 0 := by
    rw [← lintegral_indicator measurableSet_outerSquare, Measure.volume_eq_prod,
      lintegral_prod _ (measurable_squareIntegrand.ennreal_ofReal.indicator measurableSet_outerSquare).aemeasurable, setLIntegral_congr Ioc_ae_eq_Icc,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    simp_rw [square_slice]
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hs]
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc]
    · simp only [indicator_of_notMem hs, lintegral_zero]
  rw [hL, hR, lintegral_sq, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [lintegral_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun u hu => slice_sq hs.1 hu.1

theorem gammaTwoSquare : GammaTwoSquare.Stmt := by
  have hnn : 0 ≤ᵐ[volume.restrict outerSquare] squareIntegrand := by
    refine ae_restrict_of_forall_mem measurableSet_outerSquare fun p hp => ?_
    have h1 : 0 ≤ p.1 := hp.1.1
    have h2 : 0 ≤ p.2 := hp.2.1.1
    simp only [Pi.zero_apply, squareIntegrand]
    positivity
  change gammaTwo = 4 / 9 * ∫ p in outerSquare, squareIntegrand p
  rw [gammaTwo_eq_kernel measurable_maxKernel homKernel_maxKernel sum_maxKernel, lintegral_maxKernel,
    integral_eq_lintegral_of_nonneg_ae hnn measurable_squareIntegrand.aestronglyMeasurable, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  ring

end Phi44Eps.Proofs
