module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Phi44.Proofs.P1.DynExist.TimeIntegral

/-!
# Moment estimates for the kernel limit

Cauchy–Schwarz converts the spin convergence to convergence of the
potential and the correlation. Riemann sums bound the expectation of the
time integral in the walk comparison at paper lines 4481 and 4539.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace Phi44.Proofs.KLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem eLpNorm_two_eq {f : Ω → ℝ} (hf : AEMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

public theorem enorm_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Cauchy–Schwarz bounds the integral of the absolute product. -/
public theorem lintegral_abs_mul_le {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    (∫⁻ ω, ENNReal.ofReal |f ω * g ω| ∂P) ≤ eLpNorm f 2 P * eLpNorm g 2 P := by
  simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
  rw [eLpNorm_two_eq hf, eLpNorm_two_eq hg]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hf.enorm hg.enorm
  simpa only [ENNReal.rpow_two, Pi.mul_apply] using h

/-- A nonnegative process with continuous paths has an expected time
integral bounded by time times a uniform first moment. -/
public theorem lintegral_intervalIntegral_le {q : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => q s ω) (Icc 0 t))
    (hm : ∀ s ∈ Icc 0 t, AEMeasurable (q s) P)
    (hpos : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 t, 0 ≤ q s ω) {B : ℝ≥0∞}
    (hB : ∀ s ∈ Icc 0 t, ∫⁻ ω, ENNReal.ofReal (q s ω) ∂P ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..t, q s ω) ∂P ≤ ENNReal.ofReal t * B := by
  open DynExist in
  have hh : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (riemannSum q t n ω)) P :=
    fun n => ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_riemannSum ht hm n)
  open DynExist in
  have hcon : ∀ᵐ ω ∂P, Filter.liminf (fun n => ENNReal.ofReal (riemannSum q t n ω)) atTop =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, q s ω) :=
    hc.mono fun _ hw => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_riemann ht hw)).liminf_eq
  rw [← lintegral_congr_ae hcon]
  refine (lintegral_liminf_le' hh).trans (liminf_le_of_frequently_le'
    (Filter.Eventually.of_forall fun n => ?_).frequently)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      (j : ℝ) * t / ((n : ℝ) + 1) ∈ Icc 0 t := by
    refine ⟨by positivity, (div_le_iff₀ hn).2 ?_⟩
    have hj' : (j : ℝ) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.mp hj).le
    nlinarith
  let c := t / ((n : ℝ) + 1)
  have hc0 : 0 ≤ c := div_nonneg ht hn.le
  let a (j : ℕ) := (j : ℝ) * t / ((n : ℝ) + 1)
  have he : ∀ᵐ ω ∂P, ENNReal.ofReal (DynExist.riemannSum q t n ω) =
      ENNReal.ofReal c * ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (q (a j) ω) := by
    filter_upwards [hpos] with ω hw
    rw [DynExist.riemannSum, ENNReal.ofReal_mul hc0,
      ENNReal.ofReal_sum_of_nonneg (fun j hj => hw _ (hs j hj))]
  have hsum : ENNReal.ofReal c * (n + 1 : ℕ) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc0]
    congr 1
    push_cast
    exact div_mul_cancel₀ _ hn.ne'
  rw [lintegral_congr_ae he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum']
  · calc
      _ ≤ ENNReal.ofReal c * ∑ _j ∈ Finset.range (n + 1), B := by
        gcongr with j hj
        exact hB _ (hs j hj)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hsum]
  · exact fun j hj => ENNReal.measurable_ofReal.comp_aemeasurable (hm _ (hs j hj))

/-- The expected value of a continuous process with a deterministic bound
on each bounded time interval is continuous on the half-line. -/
public theorem continuousOn_integral_of_bounded_paths {f : ℝ → Ω → ℝ} [IsFiniteMeasure P]
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => f t ω) (Ici 0))
    (hm : ∀ t, 0 ≤ t → AEMeasurable (f t) P)
    (hb : ∀ T, 0 ≤ T → ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ‖f t ω‖ ≤ B) :
    ContinuousOn (fun t => ∫ ω, f t ω ∂P) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  obtain ⟨B, hB⟩ := hb (t + 1) (by linarith)
  have hI : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one _))
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B)
  · filter_upwards [hI] with s hs using (hm s hs.1).aestronglyMeasurable
  · filter_upwards [hI] with s hs using hB.mono fun _ h => h s hs
  · exact integrable_const _
  · exact hc.mono fun _ h => h t ht

public theorem eLpNorm_two_le_of_lintegral_sq_le {f : Ω → ℝ} (hf : AEMeasurable f P)
    {B : ℝ≥0∞} (h : (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) ≤ B) :
    eLpNorm f 2 P ≤ B ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_two_eq hf]
  simp_rw [enorm_sq]
  exact ENNReal.rpow_le_rpow h (by norm_num)

public theorem lintegral_abs_sq_sub_le {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    (∫⁻ ω, ENNReal.ofReal |f ω ^ 2 - g ω ^ 2| ∂P) ≤
      eLpNorm (f - g) 2 P * (eLpNorm f 2 P + eLpNorm g 2 P) := by
  have he (ω : Ω) : f ω ^ 2 - g ω ^ 2 = (f ω - g ω) * (f ω + g ω) := by ring
  simp_rw [he]
  refine (lintegral_abs_mul_le (hf.sub hg) (hf.add hg)).trans ?_
  gcongr
  exact eLpNorm_add_le (by norm_num)

public theorem edist_correlation_le {a b c d : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hc : MemLp c 2 P) (hd : MemLp d 2 P) :
    edist (∫ ω, a ω * b ω ∂P) (∫ ω, c ω * d ω ∂P) ≤
      eLpNorm (a - c) 2 P * eLpNorm b 2 P + eLpNorm c 2 P * eLpNorm (b - d) 2 P := by
  have hm (ω : Ω) : a ω * b ω - c ω * d ω =
      (a ω - c ω) * b ω + c ω * (b ω - d ω) := by ring
  refine (edist_integral_le_lintegral_edist (ha.integrable_mul hb) (hc.integrable_mul hd)).trans ?_
  simp_rw [edist_dist, Real.dist_eq, Pi.mul_apply, hm]
  have hpoint (ω : Ω) :
      ENNReal.ofReal |(a ω - c ω) * b ω + c ω * (b ω - d ω)| ≤
        ENNReal.ofReal |(a ω - c ω) * b ω| + ENNReal.ofReal |c ω * (b ω - d ω)| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add_le ..)
  refine (lintegral_mono hpoint).trans ?_
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal |(a ω - c ω) * b ω|) P := by
    simp_rw [← Real.norm_eq_abs]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((ha.aemeasurable.sub hc.aemeasurable).mul hb.aemeasurable).norm
  rw [lintegral_add_left' hmeas (fun ω => ENNReal.ofReal |c ω * (b ω - d ω)|)]
  exact add_le_add (lintegral_abs_mul_le (ha.aemeasurable.sub hc.aemeasurable) hb.aemeasurable)
    (lintegral_abs_mul_le hc.aemeasurable (hb.aemeasurable.sub hd.aemeasurable))

end Phi44.Proofs.KLimit
