module

public import Phi44.Proofs.S9.Flow.LocalFourier
public import Phi44.Proofs.S9.Flow.PeriodicScore
public import Phi44.Proofs.S9.Flow.GaussianLimit
import Phi44.Proofs.S9.Flow.WeightedLimit
import Phi44.Proofs.S9.Flow.WeightedTight
import Phi44.Proofs.S9.Flow.WeightedMoments
import Phi44.Proofs.S9.Flow.MomentLimit
import Phi44.Proofs.S9.Flow.WeightedField
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weighted weak limit of the observation laws

A common second moment at every site and convergence of local Fourier
tests give weak convergence on the weighted field space and the
second-moment bound used when identifying the score (paper line 2940).
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44.Proofs

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

private theorem coordinate_eLpNorm {N : ℕ} [NeZero N]
    (γ : Measure (TorusField N)) {w : Site → ℝ} (hw : Summable (fun i => |w i|))
    {p : ℝ≥0∞} (i : Site) :
    eLpNorm (fun x : (lp (fun _ : Site => ℝ) 1) => x i) p (γ.map (criticalFlow_periodicField w hw)) =
      ENNReal.ofReal |w i| * eLpNorm (fun z : TorusField N => z (fun k => (i k : ZMod N))) p γ := by
  have hc : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => x i) :=
    (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 i).continuous
  rw [eLpNorm_map_measure hc.aestronglyMeasurable
    (criticalFlow_periodicField_continuous hw).measurable.aemeasurable]
  change eLpNorm (w i • fun z : TorusField N => z (fun k => (i k : ZMod N))) p γ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]

omit [BorelSpace (lp (fun _ : Site => ℝ) 1)] in
private theorem norm_sq {μ : Measure (lp (fun _ : Site => ℝ) 1)} {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) 2 μ ≤ ENNReal.ofReal M) :
    Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 2) μ ∧ (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 2 ∂μ) ≤ M ^ 2 := by
  have hh : MemLp (id : (lp (fun _ : Site => ℝ) 1) → (lp (fun _ : Site => ℝ) 1)) 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hh.integrable_norm_pow (p := 2) (by decide), ?_⟩
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal hM, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hh.aestronglyMeasurable] at h'
  simp only [ENNReal.toReal_ofNat, id_eq] at h'
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h'
  simpa only [Real.rpow_two] using (Real.sqrt_le_iff.mp h').2

/-- Local Fourier tests and a uniform bound on the site L² norms
give a weighted weak limit of the actual periodized laws. -/
public theorem criticalFlow_levelWeighted_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (γ : ∀ n, Measure (TorusField (N n))) [∀ n, IsProbabilityMeasure (γ n)]
    (hlocal : ∀ (s : Finset Site) (a : Site → ℝ), ∃ l : ℂ, Tendsto (fun n =>
      ∫ z, criticalFlow_fourierTest s a (periodize (N n) z) ∂γ n) atTop (𝓝 l))
    {K : ℝ} (hK : 0 ≤ K) (hLp : ∀ n i, eLpNorm (fun z : TorusField (N n) => z i) 2 (γ n) ≤ ENNReal.ofReal K)
    {a : ℝ} (ha : 0 < a) :
    let w (z : Site) := Real.exp (-a * siteNorm z)
    ∃ (μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)) (ξ : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)) (B : ℝ),
      Tendsto μ atTop (𝓝 ξ) ∧
      (∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) = (γ n).map
        (criticalFlow_periodicField w (criticalFlow_exponentialWeight_summable ha))) ∧
      (∀ n, Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 2) (μ n) ∧
        (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 2 ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B) ∧
      Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => ‖x‖ ^ 2) ξ ∧
        (∫ x : (lp (fun _ : Site => ℝ) 1), ‖x‖ ^ 2 ∂(ξ : Measure (lp (fun _ : Site => ℝ) 1))) ≤ B := by
  intro w
  let : SeparableSpace (lp (fun _ : Site => ℝ) 1) := criticalFlow_separableField
  let : SecondCountableTopology (lp (fun _ : Site => ℝ) 1) := UniformSpace.secondCountable_of_separable _
  let hw := criticalFlow_exponentialWeight_summable ha
  have hw₀ (i : Site) : 0 ≤ w i := (Real.exp_pos _).le
  let μ (n : ℕ) : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1) :=
    ⟨(γ n).map (criticalFlow_periodicField w hw), inferInstance⟩
  have hμLp (n : ℕ) (i : Site) : eLpNorm (fun x : (lp (fun _ : Site => ℝ) 1) => x i) 2 (μ n) ≤ ENNReal.ofReal (w i * K) := by
    change eLpNorm _ _ ((γ n).map _) ≤ _
    rw [coordinate_eLpNorm, abs_of_nonneg (hw₀ i), ENNReal.ofReal_mul (hw₀ i)]
    gcongr
    exact hLp n _
  have h1 (n : ℕ) (i : Site) : MemLp (fun x : (lp (fun _ : Site => ℝ) 1) => x i) 1 (μ n) :=
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (hμLp n i)).trans_lt
      ENNReal.ofReal_lt_top
  have hInt (n : ℕ) (i : Site) : Integrable (fun x : (lp (fun _ : Site => ℝ) 1) => |x i|) (μ n) :=
    ((h1 n i).integrable le_rfl).abs
  have hMean (n : ℕ) (i : Site) : (∫ x : (lp (fun _ : Site => ℝ) 1), |x i| ∂(μ n : Measure (lp (fun _ : Site => ℝ) 1))) ≤ w i * K := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (hμLp n i))
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm (h1 n i).aestronglyMeasurable,
      ENNReal.toReal_ofReal (mul_nonneg (hw₀ i) hK)] at hh
    simpa only [Real.norm_eq_abs] using hh
  let v (i : Site) := Real.exp (-(a / 2) * siteNorm i)
  have hv : Summable v := by
    simpa only [sub_zero] using refZ4_exp_summable (show 0 < a / 2 by positivity) 0
  have hTight : IsTightMeasureSet (range fun n => (μ n : Measure (lp (fun _ : Site => ℝ) 1))) := by
    apply criticalFlow_weightedTight μ hv (fun _ => Real.exp_pos _) _
      (fun i => mul_nonneg (hw₀ i) hK) hInt hMean
    convert hv.mul_right K using 1
    funext i
    dsimp only [v, w]
    rw [mul_comm _ K, mul_div_assoc, ← Real.exp_sub, mul_comm K]
    congr 2
    ring
  obtain ⟨ξ, hξ⟩ := criticalFlow_weightedLimit μ hTight (fun s b => by
    obtain ⟨l, hl⟩ := hlocal s (fun i => b i * w i)
    refine ⟨l, hl.congr fun n => ?_⟩
    have he : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => ∑ i ∈ s, b i * x i) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 i).continuous
    have hc : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => Complex.exp ((↑(∑ i ∈ s, b i * x i) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp he).mul continuous_const)
    change _ = ∫ x : (lp (fun _ : Site => ℝ) 1), _ ∂(γ n).map (criticalFlow_periodicField w hw)
    rw [integral_map (criticalFlow_periodicField_continuous hw).measurable.aemeasurable hc.aestronglyMeasurable]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [criticalFlow_fourierTest, criticalFlow_periodicField, periodize, mul_assoc, w])
  let B := ∑' i, w i * K
  have hB : 0 ≤ B := tsum_nonneg fun i => mul_nonneg (hw₀ i) hK
  have hB₂ (n : ℕ) := norm_sq hB (criticalFlow_weightedMoments (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((hw.congr fun i => abs_of_nonneg (hw₀ i)).mul_right K)
    (fun i => mul_nonneg (hw₀ i) hK) (hμLp n)).2
  exact ⟨μ, ξ, B ^ 2, hξ, fun _ => rfl, hB₂, criticalFlow_weakMoment hξ (continuous_norm.pow 2)
    (fun _ => sq_nonneg _) (fun n => (hB₂ n).1) (fun n => (hB₂ n).2)⟩

end Phi44.Proofs
