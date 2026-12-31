module

public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Phi44Eps.Proofs.S9.Transfer.Decay
import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The value of a form at integrals of unit tests

`JetSeriesIntegral.Stmt` (used in Steps 1 and 2 of the proof of Theorem 9.10, lines 3255 and 3268). The value `∂ˡT(h)[q₁^r,…,q_ℓ^r]` at unit tests `q_i` is a finite sum over the sites; the values at the functions `δ_x` grow at most like a power
of `∏(1+|x_i|)` (`exists_value_bound`), and `∫|a_i(b)| |q_{i,b}^r(x)| db` decays exponentially in `|x|`. So sums and integrals can be interchanged.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- One factor: the integral over the centre `b` decays faster than every power. -/
private theorem factor_bound {ε r A c : ℝ} (hr : 1 ≤ r) (hc : 0 < c) {a : Space → ℝ} (ha : Measurable a) (hab : ∀ b, |a b| ≤ A * Real.exp (-(c * ‖b‖))) {q : Space → Space → ℝ} (hq : ∀ b, IsUnitTest b (q b))
    (hqm : Measurable (Function.uncurry q)) (k : ℕ) : (∀ x, Integrable fun b => a b * unitSource ε r (q b) x) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Site, ∫ b, ‖a b * unitSource ε r (q b) x‖ ≤ C * (siteWeight x ^ k)⁻¹ := by
  have hr0 := one_pos.trans_le hr
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hab 0)
  have hs : 0 < r ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hr0 _
  obtain ⟨C, hC, hE⟩ := exists_exp_le (div_pos hc hr0) k
  have hbd (x : Site) (b : Space) : ‖a b * unitSource ε r (q b) x‖ ≤ (Metric.closedBall (scaledSite r x) 1).indicator (fun _ => A * Real.exp c * r ^ (-((3 + alphaExp ε) / 2)) * (C * (siteWeight x ^ k)⁻¹)) b := by
    by_cases hb : b ∈ Metric.closedBall (scaledSite r x) 1
    · rw [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_mul, unitSource, abs_mul, abs_of_pos hs]
      have h1 : siteNorm x / r ≤ ‖b‖ + 1 := by
        have h2 : ‖scaledSite r x‖ = siteNorm x / r := by rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div]; rfl
        rw [← h2]
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hb
        have := norm_sub_norm_le (scaledSite r x) b
        linarith
      have h3 : Real.exp (-(c * ‖b‖)) ≤ Real.exp c * (C * (siteWeight x ^ k)⁻¹) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hE x) (Real.exp_pos c).le)
        rw [← Real.exp_add, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left h1 hc.le
        rw [div_mul_eq_mul_div, ← mul_div_assoc] at *
        linarith
      have h4 := KernelNorm.unitTest_abs_le (hq b) (scaledSite r x)
      calc _ ≤ A * (Real.exp c * (C * (siteWeight x ^ k)⁻¹)) * (r ^ (-((3 + alphaExp ε) / 2)) * 1) :=
            mul_le_mul ((hab b).trans (mul_le_mul_of_nonneg_left h3 hA)) (mul_le_mul_of_nonneg_left h4 hs.le) (by positivity) ((abs_nonneg _).trans ((hab b).trans (mul_le_mul_of_nonneg_left h3 hA)))
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hb, unitSource, (hq b).eq_zero _ (by rwa [Metric.mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hb), mul_zero, mul_zero, norm_zero]
  have hI (x : Site) : Integrable ((Metric.closedBall (scaledSite r x) 1).indicator (fun _ : Space => A * Real.exp c * r ^ (-((3 + alphaExp ε) / 2)) * (C * (siteWeight x ^ k)⁻¹))) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const (measure_closedBall_lt_top.ne))
  refine ⟨fun x => (hI x).mono' ?_ (.of_forall (hbd x)), A * Real.exp c * r ^ (-((3 + alphaExp ε) / 2)) * C * (volume (Metric.closedBall (0 : Space) 1)).toReal, by positivity, fun x => ?_⟩
  · exact (ha.mul ((hqm.comp (measurable_id.prodMk measurable_const)).const_mul _)).aestronglyMeasurable
  · refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hI x) (.of_forall (hbd x))).trans_eq ?_
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul, Measure.real, Measure.addHaar_closedBall_center]
    ring

/-- **The value of a form at integrals of unit tests**, `JetSeriesIntegral.Stmt`. -/
public theorem _root_.Phi44Eps.Proofs.jetSeriesIntegral : JetSeriesIntegral.Stmt := by
  intro ε hε r hr T l hl hT hM h hh A c a qb hc ha hab hq hqm v
  have hr0 := one_pos.trans_le hr
  obtain ⟨C₁, hC₁, hval⟩ := exists_value_bound hε hr hl (jetNorm ε r T l).toReal
  obtain ⟨A', hA', hgr⟩ := exists_growsBy hh
  have hA0 := one_pos.trans_le hA'
  have hval := hval r ⟨hr, le_rfl⟩ T hT (ENNReal.ofReal_toReal hM.ne).ge A' hA' h hgr
  let i₀ : Fin l := ⟨0, hl⟩
  have hfac (i : Fin l) := factor_bound (ε := ε) hr hc (ha i) (hab i) (hq i) (hqm i) (120 * l + 4)
  choose C₂ hC₂ hF using fun i => (hfac i).2
  let F : (Fin l → Site) → (Fin l → Space) → ℝ := fun x b => (∏ i, a i (b i) * unitSource ε r (qb i (b i)) (x i)) * T l h (deltas x)
  have hFint (x : Fin l → Site) : Integrable (F x) := (Integrable.fintype_prod_dep (𝕜 := ℝ) fun i => (hfac i).1 (x i)).mul_const _
  have hpoly (x : Fin l → Site) : |T l h (deltas x)| ≤ C₁ * A' ^ (40 * l) * (∏ j, siteWeight (x j)) ^ (120 * l) := by
    have hD : 1 ≤ 1 + siteDiam x := le_add_of_nonneg_right Metric.diam_nonneg
    have hP : 0 ≤ ∏ j, siteWeight (x j) := (siteWeight_pos _).le.trans (weight_le_prod x i₀)
    refine (hval x i₀).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc _ ≤ (siteWeight (x i₀) * (1 + siteDiam x)) ^ (40 * l) * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hD)) (pow_nonneg (mul_nonneg (siteWeight_pos _).le (by linarith)) _)
      _ ≤ ((∏ j, siteWeight (x j)) * (∏ j, siteWeight (x j)) ^ 2) ^ (40 * l) := by
        rw [mul_one]
        exact pow_le_pow_left₀ (mul_nonneg (siteWeight_pos _).le (by linarith)) (mul_le_mul (weight_le_prod x i₀) (diam_le_prod x) (by linarith) hP) _
      _ = _ := by rw [← pow_succ', ← pow_mul]; congr 1; ring
  have hFsum : Summable fun x => ∫ b, ‖F x b‖ := by
    refine Summable.of_nonneg_of_le (fun x => integral_nonneg fun b => norm_nonneg _) (fun x => ?_) ((summable_domin l).mul_left ((∏ i, C₂ i) * (C₁ * A' ^ (40 * l))))
    simp only [F, norm_mul, integral_mul_const, norm_prod]
    have h1 := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun (i : Fin l) (b : Space) => ‖a i b‖ * ‖unitSource ε r (qb i b) (x i)‖)
    rw [h1]
    have h2 : ∏ i, ∫ b, ‖a i b‖ * ‖unitSource ε r (qb i b) (x i)‖ ≤ ∏ i, C₂ i * (siteWeight (x i) ^ (120 * l + 4))⁻¹ :=
      Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun b => by positivity) fun i _ => by simpa only [norm_mul] using hF i (x i)
    have hP : 0 < ∏ j, siteWeight (x j) := prod_pos fun j _ => siteWeight_pos _
    calc _ ≤ (∏ i, C₂ i * (siteWeight (x i) ^ (120 * l + 4))⁻¹) * (C₁ * A' ^ (40 * l) * (∏ j, siteWeight (x j)) ^ (120 * l)) :=
          mul_le_mul h2 (hpoly x) (abs_nonneg _) (prod_nonneg fun i _ => mul_nonneg (hC₂ i) (inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)))
      _ = _ := by
        rw [domin, prod_mul_distrib, prod_inv_distrib, prod_inv_distrib, prod_pow, prod_pow, pow_add]
        have := pow_pos hP (120 * l)
        field_simp
  have hpt (b : Fin l → Space) : HasSum (fun x => F x b) ((∏ i, a i (b i)) * T l h fun i => unitSource ε r (qb i (b i))) := by
    have h1 := jetSeries_eq_of_linear (hT h hh) fun i => finite_unitSource (ε := ε) hr0 (KernelNorm.unitTest_compact (hq i (b i)))
    have h2 := (h1.1.hasSum.mul_left (∏ i, a i (b i)))
    rw [← jetSeries, h1.2] at h2
    refine h2.congr_fun fun x => ?_
    simp only [F, jetTerm, prod_mul_distrib, mul_assoc]
    rfl
  have hterm (x : Fin l → Site) : ∫ b, F x b = jetTerm T h v x := by
    simp only [F, integral_mul_const]
    rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun (i : Fin l) (b : Space) => a i b * unitSource ε r (qb i b) (x i))]
    rfl
  have hsum := hasSum_integral_of_summable_integral_norm hFint hFsum
  simp only [hterm, fun b => (hpt b).tsum_eq] at hsum
  refine ⟨hsum.summable, ?_, hsum.tsum_eq⟩
  refine (integrable_tsum' hFint hFsum (.of_forall fun b => (hpt b).summable)).congr (.of_forall fun b => (hpt b).tsum_eq)

end Phi44Eps.Proofs.Transfer
