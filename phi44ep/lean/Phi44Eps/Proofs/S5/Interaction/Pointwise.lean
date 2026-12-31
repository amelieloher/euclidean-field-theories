module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The entries of `J_R` are continuous in `ε` and `R`

For a fixed site `x` the entry `J_R(x)` is a continuous function of `(ε, R) ∈ [0, 1/5] × (0,∞]`: `A(x)` by dominated convergence in its Fourier integral, and `D_R(x)`, with
`D_∞ = 0`, by dominated convergence in the time integral over `{t : R² < t}`, a set that is empty for `R = ∞`. First step for `InteractionContinuous` (`paper/phi44eps.tex`, line 1043).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Interaction

private theorem continuous_alphaExp_half : Continuous fun ε : ℝ => alphaExp ε / 2 := by unfold alphaExp; fun_prop

private theorem lapSymbol_le_twelve (p : Space) : lapSymbol p ≤ 12 := by
  unfold lapSymbol
  rw [Fin.sum_univ_three]
  linarith [Real.neg_one_le_cos (p 0), Real.neg_one_le_cos (p 1), Real.neg_one_le_cos (p 2)]

theorem continuousOn_kineticKernel (x : Site) : ContinuousOn (fun ε => kineticKernel ε x) (Icc (0 : ℝ) (1 / 5)) := by
  intro ε hε
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) :=
    isFiniteMeasure_restrict.mpr Fourier.isCompact_brillouinZone.measure_lt_top.ne
  refine ContinuousWithinAt.mul continuousWithinAt_const ?_
  refine continuousWithinAt_of_dominated (bound := fun _ => 12) ?_ ?_ (integrable_const _) ?_
  · refine .of_forall fun e => Measurable.aestronglyMeasurable ?_
    exact (Fourier.continuous_lapSymbol.measurable.pow_const _).mul (Real.continuous_cos.comp (Fourier.continuous_momentumDot x)).measurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    refine .of_forall fun p => ?_
    have h0 := Fourier.lapSymbol_nonneg p
    have hβ0 : 0 ≤ alphaExp e / 2 := by rw [alphaExp]; linarith [he.1]
    have hβ1 : alphaExp e / 2 ≤ 1 := by rw [alphaExp]; linarith [he.2]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    refine (mul_le_of_le_one_right (Real.rpow_nonneg h0 _) (Real.abs_cos_le_one _)).trans ?_
    calc lapSymbol p ^ (alphaExp e / 2) ≤ 12 ^ (alphaExp e / 2) := Real.rpow_le_rpow h0 (lapSymbol_le_twelve p) hβ0
      _ ≤ 12 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
      _ = 12 := Real.rpow_one _
  · refine .of_forall fun p => ContinuousAt.continuousWithinAt ?_
    have hβ : alphaExp ε / 2 ≠ 0 := by rw [alphaExp]; linarith [hε.1]
    exact (ContinuousAt.comp (g := fun y : ℝ => lapSymbol p ^ y) (f := fun e : ℝ => alphaExp e / 2) (Real.continuousAt_const_rpow' hβ)
      continuous_alphaExp_half.continuousAt).mul continuousAt_const

/-- `D_R(x)` for `0 < R ≤ ∞` as one integral over all times. -/
private theorem cutKernelTop_eq (ε : ℝ) (R : ℝ≥0∞) (x : Site) : cutKernelTop ε R x = subordConst ε *
    ∫ t in Ioi (0 : ℝ), if R ^ 2 < ENNReal.ofReal t then heatKernel t x * t ^ (-1 - alphaExp ε / 2) else 0 := by
  by_cases h : R = ⊤
  · simp [cutKernelTop, h]
  · have hiff (t : ℝ) : R ^ 2 < ENNReal.ofReal t ↔ t ∈ Ioi (R.toReal ^ 2) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.pow_ne_top h), ENNReal.toReal_pow, mem_Ioi]
    rw [cutKernelTop_of_ne_top ε h, cutKernel]
    congr 1
    simp only [hiff]
    have hind : (fun t : ℝ => if t ∈ Ioi (R.toReal ^ 2) then heatKernel t x * t ^ (-1 - alphaExp ε / 2) else 0) =
        (Ioi (R.toReal ^ 2)).indicator fun t => heatKernel t x * t ^ (-1 - alphaExp ε / 2) := by
      funext t
      simp only [indicator_apply]
    rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (sq_nonneg _))]

private theorem rpow_le_add {t β : ℝ} (ht : 0 < t) (h0 : 3 / 4 ≤ β) (h1 : β ≤ 4 / 5) : t ^ (-1 - β) ≤ t ^ (-(7 / 4) : ℝ) + t ^ (-(9 / 5) : ℝ) := by
  rcases le_total 1 t with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)).trans (le_add_of_nonneg_left (by positivity))

theorem continuousOn_cutKernelTop (x : Site) :
    ContinuousOn (fun q : ℝ × ℝ≥0∞ => cutKernelTop q.1 q.2 x) (Icc (0 : ℝ) (1 / 5) ×ˢ Ioi 0) := by
  rintro ⟨ε, R⟩ ⟨hε, hR⟩
  have hR2 : 0 < R ^ 2 := ENNReal.pow_pos hR 2
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hR2 |>.imp fun r h => h.2
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr
  simp only [cutKernelTop_eq]
  have hsub : ContinuousOn (fun q : ℝ × ℝ≥0∞ => subordConst q.1) (Icc (0 : ℝ) (1 / 5) ×ˢ Ioi 0) :=
    continuousOn_subordConst.comp continuous_fst.continuousOn fun q hq => hq.1
  refine ContinuousWithinAt.mul (hsub (ε, R) ⟨hε, hR⟩) ?_
  refine continuousWithinAt_of_dominated
    (bound := (Ioi r).indicator fun t : ℝ => t ^ (-(7 / 4) : ℝ) + t ^ (-(9 / 5) : ℝ)) ?_ ?_ ?_ ?_
  · refine .of_forall fun q => Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_const ENNReal.measurable_ofReal)
      ((Kernels.continuous_heatKernel x).measurable.mul (by fun_prop)) measurable_const
  · have hev : ∀ᶠ q : ℝ × ℝ≥0∞ in 𝓝 (ε, R), ENNReal.ofReal r < q.2 ^ 2 :=
      ((ENNReal.continuous_pow 2).comp continuous_snd).continuousAt.eventually (lt_mem_nhds hrR)
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with q hq hqr
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) => ?_)
    have hb : 0 ≤ (Ioi r).indicator (fun t : ℝ => t ^ (-(7 / 4) : ℝ) + t ^ (-(9 / 5) : ℝ)) t :=
      indicator_nonneg (fun t ht => by have : 0 < t := hr0.trans ht; positivity) t
    split_ifs with h
    · have hrt : t ∈ Ioi r := (ENNReal.ofReal_lt_ofReal_iff ht).mp (hqr.trans h)
      have hp : 0 ≤ t ^ (-1 - alphaExp q.1 / 2) := by positivity
      rw [indicator_of_mem hrt, Real.norm_of_nonneg (mul_nonneg (Kernels.heatKernel_nonneg ht.le x) hp)]
      exact (mul_le_of_le_one_left hp (Kernels.heatKernel_le_one ht.le x)).trans
        (rpow_le_add ht (by rw [alphaExp]; linarith [hq.1.1]) (by rw [alphaExp]; linarith [hq.1.2]))
    · rwa [norm_zero]
  · exact ((integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt (by norm_num) hr0).add
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hr0))).integrableOn
  · have hne : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), t ≠ (R ^ 2).toReal := ae_restrict_of_ae (Measure.ae_ne volume _)
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with t htne ht
    have ht0 : 0 < t := ht
    refine ContinuousAt.continuousWithinAt ?_
    have hsq : ContinuousAt (fun q : ℝ × ℝ≥0∞ => q.2 ^ 2) (ε, R) := ((ENNReal.continuous_pow 2).comp continuous_snd).continuousAt
    rcases lt_trichotomy (R ^ 2) (ENNReal.ofReal t) with h | h | h
    · have hcont : ContinuousAt (fun q : ℝ × ℝ≥0∞ => heatKernel t x * t ^ (-1 - alphaExp q.1 / 2)) (ε, R) := by
        refine (continuous_const.mul ?_).continuousAt
        exact Continuous.rpow continuous_const (continuous_const.sub (continuous_alphaExp_half.comp continuous_fst)) fun _ => Or.inl ht0.ne'
      refine hcont.congr ?_
      filter_upwards [hsq.eventually (gt_mem_nhds h)] with q hq
      simp only [hq, ite_true]
    · exact absurd (by rw [h, ENNReal.toReal_ofReal ht0.le]) htne
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hsq.eventually (lt_mem_nhds h)] with q hq
      simp only [not_lt_of_gt hq, ite_false]

/-- The entries of `J_R`, without the mass, are continuous in `(ε, R) ∈ [0, 1/5] × (0,∞]`. -/
theorem continuousOn_cutInteraction (x : Site) :
    ContinuousOn (fun q : ℝ × ℝ≥0∞ => cutInteraction q.1 0 q.2 x) (Icc (0 : ℝ) (1 / 5) ×ˢ Ioi 0) := by
  have hA : ContinuousOn (fun q : ℝ × ℝ≥0∞ => kineticKernel q.1 x) (Icc (0 : ℝ) (1 / 5) ×ˢ Ioi 0) :=
    (continuousOn_kineticKernel x).comp continuous_fst.continuousOn fun q hq => hq.1
  exact ((hA.add continuousOn_const).add (continuousOn_cutKernelTop x)).neg

end Interaction

end Phi44Eps.Proofs
