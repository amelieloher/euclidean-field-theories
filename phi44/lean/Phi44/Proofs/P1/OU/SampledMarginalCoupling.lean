module

public import Phi44.Proofs.P1.OU.SampledBracket
public import Phi44.Proofs.P1.OU.WeightedMarginalLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sitewise coupling for finite sums of sampled observations

Absolute summability in the joint index of time and site makes the
weighted marginal limit applicable to all observations simultaneously.
-/

open Filter MeasureTheory ProbabilityTheory Topology Finset
open scoped ENNReal

namespace Phi44.Proofs

/-- The real spin-wave sum equals the absolutely weighted periodized
test of line 4948. -/
public theorem ou_sampled_torus_test_real (hPoisson : TorusPoissonSummation.Stmt) (f : SchwartzTestFn)
    {R b : ℝ} (hR : 0 < R) (hband : b < Real.pi * R)
    (hSupport : ∀ q, ouAngularFourier f q ≠ 0 → euclidNorm q ≤ b)
    {L : ℕ} [NeZero L] (φ : TorusField L) :
    (∑ j, ouSampledCoeff f R j * wave j φ).re =
      ∑' x : Site, ouSampleWeight f R x * φ (toTorusSite L x) := by
  have he := congrArg Complex.re (ou_sampled_torus_test hPoisson f hR hband hSupport φ)
  have hh (x : Site) : periodize L φ x = φ (toTorusSite L x) := rfl
  simpa only [ouSampledCoeff, mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re, hh] using he.symm

/-- Uniform integrable coordinate bounds and summable weights imply
almost sure absolute convergence. -/
public theorem ou_weighted_ae_abs_summable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} (a : ι → ℝ) (ha : Summable (fun i => |a i|))
    (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) P) {C : ℝ}
    (hB : ∀ i, (∫ w, |X i w| ∂P) ≤ C) :
    ∀ᵐ w ∂P, Summable (fun i => |a i * X i w|) := by
  let f := fun i w => a i * X i w
  have hf (i : ι) : Integrable (f i) P := (hX i).const_mul _
  have hs : Summable (fun i => ∫ w, ‖f i w‖ ∂P) := by
    refine (ha.mul_right C).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    simp only [f, norm_mul, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
  have he (i : ι) : (∫⁻ w, ‖f i w‖ₑ ∂P) = ENNReal.ofReal (∫ w, ‖f i w‖ ∂P) := by
    simpa only [ofReal_norm] using
      (ofReal_integral_eq_lintegral_ofReal (hf i).norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
  have hm : AEMeasurable (fun w => ∑' i, ‖f i w‖ₑ) P := AEMeasurable.tsum fun i => (hf i).aemeasurable.enorm
  have hFin : (∫⁻ w, ∑' i, ‖f i w‖ₑ ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable.enorm)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hm hFin] with w hw
  simpa only [f, coe_nnnorm, Real.norm_eq_abs] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hw.ne

/-- A finite family of weighted tests converges in characteristic
function under sitewise second-moment coupling. -/
public theorem ou_sampled_sum_char_coupled
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (K : ℕ) (X : ℕ → Fin K → Site → Ω → ℝ) (Y : Fin K → Site → Ω → ℝ)
    (hX : ∀ M k i, AEStronglyMeasurable (X M k i) P)
    (hY : ∀ k i, AEStronglyMeasurable (Y k i) P) (C : ℝ≥0∞) (hC : C < ⊤)
    (hXB : ∀ M k i, (∫⁻ w, ‖X M k i w‖ₑ ^ 2 ∂P) ≤ C)
    (hYB : ∀ k i, (∫⁻ w, ‖Y k i w‖ₑ ^ 2 ∂P) ≤ C)
    (hLim : ∀ k i, Tendsto (fun M => ∫⁻ w, ‖X M k i w - Y k i w‖ₑ ^ 2 ∂P) atTop (𝓝 0))
    (a : Fin K → Site → ℝ) (ha : ∀ k, Summable (fun i => |a k i|))
    (hAbsX : ∀ M, ∀ᵐ w ∂P, ∀ k, Summable (fun i => |a k i * X M k i w|))
    (hAbsY : ∀ᵐ w ∂P, ∀ k, Summable (fun i => |a k i * Y k i w|)) :
    Tendsto (fun M => ∫ w, Complex.exp (((∑ k : Fin K, ∑' i, a k i * X M k i w : ℝ) : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ w, Complex.exp (((∑ k : Fin K, ∑' i, a k i * Y k i w : ℝ) : ℂ) * Complex.I) ∂P)) := by
  have ht := ou_weighted_marginal_charFun_limit (fun M (p : Fin K × Site) => X M p.1 p.2)
    (fun p => Y p.1 p.2) (fun M p => hX M p.1 p.2) (fun p => hY p.1 p.2) C hC
    (fun M p => hXB M p.1 p.2) (fun p => hYB p.1 p.2) (fun p => hLim p.1 p.2) (fun p => a p.1 p.2)
    ((summable_prod_of_nonneg (fun p => abs_nonneg (a p.1 p.2))).mpr ⟨ha, summable_of_hasFiniteSupport (Set.toFinite _)⟩)
  have he (V : Fin K → Site → Ω → ℝ)
      (hV : ∀ᵐ w ∂P, ∀ k, Summable (fun i => |a k i * V k i w|)) :
      (fun w => ∑' p : Fin K × Site, a p.1 p.2 * V p.1 p.2 w) =ᵐ[P]
        fun w => ∑ k : Fin K, ∑' i, a k i * V k i w := by
    filter_upwards [hV] with w hw
    have hh : Summable (fun p : Fin K × Site => |a p.1 p.2 * V p.1 p.2 w|) :=
      (summable_prod_of_nonneg (fun p => abs_nonneg (a p.1 p.2 * V p.1 p.2 w))).mpr
        ⟨hw, summable_of_hasFiniteSupport (Set.toFinite _)⟩
    have hsum : Summable (fun p : Fin K × Site => a p.1 p.2 * V p.1 p.2 w) :=
      summable_abs_iff.mp hh
    rw [hsum.tsum_prod, tsum_fintype]
  have hχ (V : Fin K → Site → Ω → ℝ)
      (hV : ∀ᵐ w ∂P, ∀ k, Summable (fun i => |a k i * V k i w|)) :
      (∫ w, Complex.exp (((∑' p : Fin K × Site, a p.1 p.2 * V p.1 p.2 w : ℝ) : ℂ) * Complex.I) ∂P) =
        ∫ w, Complex.exp (((∑ k : Fin K, ∑' i, a k i * V k i w : ℝ) : ℂ) * Complex.I) ∂P :=
    integral_congr_ae ((he V hV).mono fun _ h => congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) h)
  rw [hχ Y hAbsY] at ht
  exact ht.congr (fun M => hχ (X M) (hAbsX M))

end Phi44.Proofs
