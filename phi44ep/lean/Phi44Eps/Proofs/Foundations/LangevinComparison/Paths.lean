module

public import Phi44Eps.Statements.Foundations.FndB.LatticeDynamics
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Comparison at a site with common noise

The integral form of (e.vol.cone), paper lines 5676–5680. The path hypothesis
makes the interaction series absolutely summable for almost every time.
The diagonal interaction and the difference of the cubic terms act as
nonnegative damping on the difference of the paths.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs

private theorem integrableInteractionSeries {X : Type} [Countable X] {μ : Measure ℝ}
    {f : X → ℝ → ℝ} (hf : ∀ y, Continuous (f y))
    (hfin : ∫⁻ s, ∑' y, ‖f y s‖ₑ ∂μ < ⊤) :
    (∀ᵐ s ∂μ, Summable (fun y => ‖f y s‖)) ∧
      Integrable (fun s => ∑' y, f y s) μ ∧ Integrable (fun s => ∑' y, ‖f y s‖) μ := by
  classical
  have hm : Measurable (fun s => ∑' y, ‖f y s‖ₑ) :=
    Measurable.tsum (fun y => (hf y).measurable.enorm)
  have hsum : ∀ᵐ s ∂μ, Summable (fun y => ‖f y s‖) :=
    (ae_lt_top hm hfin.ne).mono fun _ hs => tsum_enorm_ne_top_iff_summable_norm.mp hs.ne
  refine ⟨hsum, ⟨?_, ?_⟩, ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun S : Finset X => fun s => ∑ y ∈ S, f y s)
    · exact fun S => (continuous_finsetSum S fun y _ => hf y).aestronglyMeasurable
    · exact hsum.mono fun _ hs => hs.of_norm.hasSum
  · exact (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt hfin
  · have heq (s : ℝ) : (∑' y, ‖f y s‖ₑ).toReal = ∑' y, ‖f y s‖ := by
      rw [ENNReal.tsum_toReal_eq (fun _ => by finiteness)]
      simp only [toReal_enorm]
    simpa only [heq] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne

private theorem absDeriv_le_of_damping {d : ℝ → ℝ} {s k r : ℝ} (hk : 0 ≤ k)
    (hd : HasDerivAt d (r - k * d s) s) :
    deriv (fun z => |d z|) s ≤ |r| := by
  rcases lt_trichotomy (d s) 0 with hn | hz | hp
  · change deriv (abs ∘ d) s ≤ _
    rw [((hasDerivAt_abs_neg hn).comp s hd).deriv, neg_one_mul]
    linarith only [neg_le_abs r, mul_nonpos_of_nonneg_of_nonpos hk hn.le]
  · have hm : IsMinOn (fun z => |d z|) univ s := fun z _ => by
      change |d s| ≤ |d z|
      rw [hz, abs_zero]
      exact abs_nonneg _
    rw [(hm.isLocalMin univ_mem).deriv_eq_zero]
    exact abs_nonneg r
  · change deriv (abs ∘ d) s ≤ _
    rw [((hasDerivAt_abs_pos hp).comp s hd).deriv, one_mul]
    linarith only [le_abs_self r, mul_nonneg hk hp.le]

private theorem integrablePathDrift {X : Type} {A : X → X → ℝ} {m g : ℝ}
    {p : ℝ → X → ℝ} {x : X} {T : ℝ} (hT : 0 ≤ T)
    (hc : Continuous (fun s => p s x))
    (hi : IntegrableOn (fun s => ∑' y, A x y * p s y) (Icc 0 T)) :
    IntervalIntegrable (fun s => langevinDrift A m g (p s) x) volume 0 T := by
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hi
  exact ((hI.add ((hc.const_mul m).intervalIntegrable 0 T)).add
    (((hc.pow 3).const_mul g).intervalIntegrable 0 T)).neg

public theorem langevinComparison : LangevinComparison.Stmt := by
  intro X _ _ A m m' g w w' u u' hg hu hu' x hAx hw t
  dsimp only
  let T : ℝ := t
  have hT : 0 ≤ T := t.2
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let p (s : ℝ) := u s.toNNReal
  let p' (s : ℝ) := u' s.toNNReal
  let d (s : ℝ) := p s x - p' s x
  let N (s : ℝ) (y : X) := if y = x then 0 else A x y * (p s y - p' s y)
  let v (s : ℝ) := (∑' y, ‖N s y‖) + |m| * |d s| + |m - m'| * |p' s x|
  have hp (y : X) : Continuous (fun s => p s y) :=
    (hu.continuous y).comp continuous_real_toNNReal
  have hp' (y : X) : Continuous (fun s => p' s y) :=
    (hu'.continuous y).comp continuous_real_toNNReal
  obtain ⟨hsum, hi, _⟩ := integrableInteractionSeries (μ := μ)
    (fun y => (hp y).const_mul (A x y)) (hu.interaction_integrable x t)
  obtain ⟨hsum', hi', _⟩ := integrableInteractionSeries (μ := μ)
    (fun y => (hp' y).const_mul (A x y)) (hu'.interaction_integrable x t)
  have hvN : (∀ᵐ s ∂μ, Summable (fun y => ‖N s y‖)) ∧ IntervalIntegrable v volume 0 T := by
    have hNc (y : X) : Continuous (fun s => N s y) := by
      by_cases hy : y = x
      · simpa only [N, ite_eq_left hy] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      · simpa only [N, ite_eq_right hy] using ((hp y).fun_sub (hp' y)).const_mul (A x y)
    have hNfin : ∫⁻ s, ∑' y, ‖N s y‖ₑ ∂μ < ⊤ := by
      have hNle (s : ℝ) (y : X) :
          ‖N s y‖ₑ ≤ ‖A x y * p s y‖ₑ + ‖A x y * p' s y‖ₑ := by
        by_cases hy : y = x
        · simp only [N, ite_eq_left hy, enorm_zero, zero_le]
        · simpa only [N, ite_eq_right hy, mul_sub] using
            (enorm_sub_le (a := A x y * p s y) (b := A x y * p' s y))
      have hmeas : Measurable (fun s => ∑' y, ‖A x y * p s y‖ₑ) :=
        Measurable.tsum (fun y => ((hp y).const_mul (A x y)).measurable.enorm)
      calc
        _ ≤ ∫⁻ s, (∑' y, ‖A x y * p s y‖ₑ) + (∑' y, ‖A x y * p' s y‖ₑ) ∂μ := by
          apply lintegral_mono
          intro s
          dsimp only
          rw [← ENNReal.tsum_add]
          exact ENNReal.tsum_le_tsum (hNle s)
        _ < ⊤ := by
          rw [lintegral_add_left hmeas]
          exact ENNReal.add_lt_top.mpr
            ⟨hu.interaction_integrable x t, hu'.interaction_integrable x t⟩
    obtain ⟨hNsum, _, hN⟩ := integrableInteractionSeries hNc hNfin
    refine ⟨hNsum, ?_⟩
    exact (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hN).add
      ((((hp x).fun_sub (hp' x)).abs.const_mul |m|).intervalIntegrable 0 T)).add
      (((hp' x).abs.const_mul |m - m'|).intervalIntegrable 0 T)
  obtain ⟨hNsum, hv⟩ := hvN
  suffices h : |d T| ≤ |d 0| + ∫ s in (0 : ℝ)..T, v s by
    have hev (s : ℝ) (y : X) :
        ‖N s y‖ = if y = x then 0 else |A x y| * |p s y - p' s y| := by
      by_cases hy : y = x <;> simp only [N, hy, ite_true, ite_false, norm_zero,
        Real.norm_eq_abs, abs_mul]
    exact ⟨by simpa only [v, d, p, p', hev] using hv,
      by simpa only [v, d, p, p', hev, T, Real.toNNReal_coe, Real.toNNReal_zero] using h⟩
  let F (s : ℝ) := langevinDrift A m g (p s) x
  let F' (s : ℝ) := langevinDrift A m' g (p' s) x
  let B (s : ℝ) := F s - F' s
  have hF : IntervalIntegrable F volume 0 T := integrablePathDrift hT (hp x) hi
  have hF' : IntervalIntegrable F' volume 0 T := integrablePathDrift hT (hp' x) hi'
  have hB : IntervalIntegrable B volume 0 T := hF.sub hF'
  let P (s : ℝ) := d 0 + ∫ r in (0 : ℝ)..s, B r
  have heq : EqOn P d (uIcc 0 T) := by
    intro s hs
    have hs' : s ∈ Icc 0 T := uIcc_of_le hT ▸ hs
    have hst : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs'.1
    have eq1 := hu.integral_eq s.toNNReal x
    have eq2 := hu'.integral_eq s.toNNReal x
    change p s x = u 0 x + (∫ r in (0 : ℝ)..(s.toNNReal : ℝ), F r) +
      Real.sqrt 2 * w x s.toNNReal at eq1
    change p' s x = u' 0 x + (∫ r in (0 : ℝ)..(s.toNNReal : ℝ), F' r) +
      Real.sqrt 2 * w' x s.toNNReal at eq2
    have hsub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs'.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hs'.2
    rw [hst, hw] at eq1
    rw [hst] at eq2
    change d 0 + (∫ r in (0 : ℝ)..s, F r - F' r) = p s x - p' s x
    rw [intervalIntegral.integral_sub (hF.mono_set hsub) (hF'.mono_set hsub)]
    have hd0 : d 0 = u 0 x - u' 0 x := by simp only [d, p, p', Real.toNNReal_zero]
    rw [hd0]
    linarith only [eq1, eq2]
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    (contDiff_const.contDiffOn.absolutelyContinuousOnInterval (f := fun _ : ℝ => d 0)).add
      (hB.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  let D (s : ℝ) := |d s|
  have hD : AbsolutelyContinuousOnInterval D 0 T := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (hP.congr heq)
  have hderiv : ∀ᵐ s ∂μ, HasDerivAt d (B s) s := by
    have ha : ∀ᵐ s ∂μ, s ∈ Ioo 0 T := by
      rw [show μ = volume.restrict (Ioo 0 T) from
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    have hb := ae_mono (show μ ≤ volume from Measure.restrict_le_self)
      hB.ae_hasDerivAt_integral
    filter_upwards [ha, hb] with s hs hds
    have hder : HasDerivAt P (B s) s :=
      (hds (uIcc_of_le hT ▸ Ioo_subset_Icc_self hs) 0 left_mem_uIcc).const_add (d 0)
    exact hder.congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
        (uIcc_of_le hT ▸ Ioo_subset_Icc_self))).symm
  have hle : deriv D ≤ᵐ[μ] v := by
    filter_upwards [hderiv, hsum, hsum', hNsum] with s hs ha ha' hNs
    let R := -(∑' y, N s y) - m * d s - (m - m') * p' s x
    let Q := p s x ^ 2 + p s x * p' s x + p' s x ^ 2
    have hQ : 0 ≤ Q := by
      dsimp only [Q]
      nlinarith only [sq_nonneg (p s x + p' s x), sq_nonneg (p s x - p' s x)]
    have hsumdiff : (∑' y, A x y * p s y) - (∑' y, A x y * p' s y) =
        A x x * d s + (∑' y, N s y) := by
      have hh : Summable (fun y => A x y * (p s y - p' s y)) := by
        simpa only [mul_sub] using ha.of_norm.sub ha'.of_norm
      rw [← ha.of_norm.tsum_sub ha'.of_norm]
      simpa only [mul_sub, d, N] using hh.tsum_eq_add_tsum_ite x
    have he : B s = R - (A x x + g * Q) * d s := by
      dsimp only [B, F, F', langevinDrift, R, Q, d] at hsumdiff ⊢
      linear_combination -hsumdiff
    have hR : |R| ≤ v s := by
      have hNbound : |∑' y, N s y| ≤ ∑' y, ‖N s y‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNs
      dsimp only [R, v]
      calc
        _ ≤ |-(∑' y, N s y) - m * d s| + |(m - m') * p' s x| :=
          (by simpa only [Real.norm_eq_abs] using norm_sub_le (_ : ℝ) _)
        _ ≤ |-(∑' y, N s y)| + |m * d s| + |(m - m') * p' s x| :=
          add_le_add_left ((by simpa only [Real.norm_eq_abs] using norm_sub_le (_ : ℝ) _)) _
        _ ≤ _ := by
          rw [abs_neg, abs_mul, abs_mul]
          exact add_le_add_left (add_le_add_left hNbound _) _
    rw [he] at hs
    exact (absDeriv_le_of_damping (add_nonneg hAx (mul_nonneg hg hQ)) hs).trans hR
  have h := intervalIntegral.integral_mono_ae_restrict hT hD.intervalIntegrable_deriv hv hle
  rw [hD.integral_deriv_eq_sub] at h
  exact sub_le_iff_le_add'.mp h

end Phi44Eps.Proofs
