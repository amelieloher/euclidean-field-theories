module

public import SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
public import SigmaModel.Proofs.FieldLimit.Coupling.SmoothStrong
public import SigmaModel.Proofs.FieldLimit.Resolvent.Strong

/-! # Smooth backward heat tests from the dual drift bound, L8155–L8191. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal
namespace SigmaModel.FieldCouplingProof

open Bg Spectrum FormCalc

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {n : ℕ}

/-- One constant controls all weighted backward heat jets on a finite window. -/
theorem backward_weighted_jet :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E2 → ℝ}, ContDiff ℝ 10 f →
    ∀ {B T : ℝ}, 0 ≤ B → 0 ≤ T →
    (∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
    ∀ t ∈ Icc 0 T, ContDiff ℝ 6 (backwardProfile T f t) ∧
      ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ j (backwardProfile T f t) x‖ ≤ C * B * (1 + T) ^ 4 := by
  obtain ⟨C, hC, H⟩ := Bg.PlaneHeatDerivatives.proof
  refine ⟨C, hC, ?_⟩
  intro f hf B T hB hT hb t ht
  have h := (H f (hf.of_le (by norm_num)) B hB (fun j hj => hb j (by omega))).1
  obtain ⟨hs, hb'⟩ := h (T - t) (sub_nonneg.mpr ht.2)
  refine ⟨hs, fun j hj x => (hb' j hj x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [ht.2])
    (by linarith [ht.1]) 4) (mul_nonneg hC.le hB)


private theorem weighted_integrable {f : E2 → ℝ} {D : ℝ}
    (hf : Continuous f) (hb : ∀ x, (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ D) :
    Integrable f := (fieldDecay_integral_bound hf hb).1


omit [Fintype ι] [DecidableEq ι] [MeasurableSingletonClass ι] in
private theorem real_backward_classes {μ : Measure (Config ι n)}
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (hP : IsFormCalculus (gradGraph μ) P) (θ : ℝ) (hθ : 0 < θ)
    (Y : (E2 → ℝ) →ₗ[ℝ] FunL2 μ)
    (hreal : ∀ f, Integrable f → ∀ᵐ q ∂μ, (Y f q).im = 0)
    {g : E2 → ℝ} (hg : Integrable (g + fieldLap g)) :
    (∀ᵐ q ∂μ, (fieldResolventTest P θ Y g q).im = 0) ∧
    (∀ᵐ q ∂μ, ((θ⁻¹ • (Y (g + fieldLap g) -
      fieldResolventTest P θ Y g) : FunL2 μ) q).im = 0) := by
  have hz : ∀ᵐ q ∂μ, (fieldResolventTest P θ Y g q).im = 0 :=
    shifted_resolvent_real P hP θ hθ (Y (g + fieldLap g)) (hreal _ hg)
  refine ⟨hz, ?_⟩
  filter_upwards [Lp.coeFn_smul θ⁻¹ (Y (g + fieldLap g) - fieldResolventTest P θ Y g),
    Lp.coeFn_sub (Y (g + fieldLap g)) (fieldResolventTest P θ Y g), hreal _ hg, hz]
    with q hs hd hr hq
  rw [hs, Pi.smul_apply, hd, Pi.sub_apply, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, hr, hq, sub_self, mul_zero]

/-- Uniform weighted jets for all backward profiles imply uniform strong
errors from one scalar dual estimate, including the shifted test. -/
theorem backward_strong_bounds {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (hP : IsFormCalculus G P) (θ : ℝ) (hθ : 0 < θ)
    (Y : (E2 → ℝ) →ₗ[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (hdual : ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ a, IsGenerator G (Y f) a ∧
        ENNReal.ofReal ‖P (fieldDualSymbol θ) (θ • a - Y (fieldLap f))‖ ≤
          ENNReal.ofReal c * fieldJet 4 f)
    {g : E2 → ℝ} (hg : ContDiff ℝ 6 g) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    let z := fieldResolventTest P θ Y
    (∃ d, WithLp.toLp 2 (z g - Y g, d) ∈ G ∧
      ‖z g - Y g‖ ^ 2 + θ * ‖d‖ ^ 2 ≤ (c * (5 * D)) ^ 2) ∧
    ∃ a, IsGenerator G (z g) a ∧
      ‖θ • a - z (fieldLap g)‖ ≤ c * (5 * (1 + ‖laplacianTrace‖) * D) := by
  have hj : fieldJet 4 g ≤ ENNReal.ofReal (5 * D) := by
    simpa using fieldJet_le_of_pointwise (j := 4) hD (fun j hj => hb j (by omega))
  obtain ⟨hs, hjs⟩ := profile_shifted_jet hg hD hb
  have hg₄ : ContDiff ℝ 4 g := hg.of_le (by norm_num)
  obtain ⟨a, ha, hda⟩ := hdual g hg₄ (hj.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨b, hb', hdb⟩ := hdual (g + fieldLap g) hs
    (hjs.trans_lt ENNReal.ofReal_lt_top)
  have hda' : ‖P (fieldDualSymbol θ) (θ • a - Y (fieldLap g))‖ ≤ c * (5 * D) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul hc]
    exact hda.trans (mul_le_mul' le_rfl hj)
  have hdb' : ‖P (fieldDualSymbol θ) (θ • b - Y (fieldLap (g + fieldLap g)))‖ ≤
      c * (5 * (1 + ‖laplacianTrace‖) * D) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul hc]
    exact hdb.trans (mul_le_mul' le_rfl hjs)
  exact FieldStrong.proof E F G P hP θ hθ Y g _ _ (by positivity) (by positivity)
    hg₄ ⟨a, ha, hda'⟩ ⟨b, hb', hdb'⟩

/-- The scalar smooth stopped test used in the martingale decomposition.
The weighted heat bound may be chosen independently of the generator and
the tolerance. -/
theorem smooth_backward_test (hn : 2 ≤ n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (P : (ℝ≥0 → ℂ) → FunL2 (expLaw U) →L[ℂ] FunL2 (expLaw U))
    (hP : IsFormCalculus (gradGraph (expLaw U)) P)
    (hG : IsClosedGraph (gradGraph (expLaw U)))
    (θ T η c : ℝ) (hθ : 0 < θ) (hT : 0 < T) (hη : 0 < η) (hc : 0 ≤ c)
    (Y : (E2 → ℝ) →ₗ[ℝ] FunL2 (expLaw U)) (C : ℝ)
    (hY : ∀ f, Integrable f → ‖Y f‖ ≤ C * ∫ x, |f x|)
    (H : (E2 → ℝ) → (ι → Amb n) → ℝ)
    (hH : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (H f))
    (hrep : ∀ f, Integrable f →
      (Y f : Config ι n → ℂ) =ᵐ[expLaw U] fun q => (H f (ambient q) : ℂ))
    (hdual : ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ a, IsGenerator (gradGraph (expLaw U)) (Y f) a ∧
        ENNReal.ofReal ‖P (fieldDualSymbol θ) (θ • a - Y (fieldLap f))‖ ≤
          ENNReal.ofReal c * fieldJet 4 f)
    {f : E2 → ℝ} (hf : ContDiff ℝ 10 f) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (hd : ∀ t ∈ Icc 0 T, ContDiff ℝ 6 (backwardProfile T f t) ∧
      ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ j (backwardProfile T f t) x‖ ≤ D) :
    ∃ G : ℝ × (ι → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ t ∈ Icc 0 T,
        eLpNorm (fun q => G (t, ambient q) - H (backwardProfile T f t) (ambient q))
          2 (expLaw U) ≤ ENNReal.ofReal (c * (5 * D) + η) ∧
        eLpNorm (fun q => deriv (fun u => G (u, ambient q)) t +
          θ * spinDiffusionGen V (fun w => G (t, w)) (ambient q)) 2 (expLaw U) ≤
            ENNReal.ofReal (c * (5 * (1 + ‖laplacianTrace‖) * D) + (1 + θ) * η) ∧
        eLpNorm (Real.sqrt θ • (realGradientArray (fun w => G (t, w)) -
          realGradientArray (H (backwardProfile T f t)))) 2 (expLaw U) ≤
            ENNReal.ofReal (c * (5 * D) + Real.sqrt θ * η) := by
  let μ := expLaw U
  let g := backwardProfile T f
  let Z := fieldResolventTest P θ Y
  let a := fun t => θ⁻¹ • (Y (g t + fieldLap (g t)) - Z (g t))
  let v := fun t => Z (fieldLap (g t))
  have hreal (f : E2 → ℝ) (hi : Integrable f) : ∀ᵐ q ∂μ, (Y f q).im = 0 := by
    filter_upwards [hrep f hi] with q hq
    rw [hq, Complex.ofReal_im]
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (g t) := by
    apply weighted_integrable (hd t ht).1.continuous
    intro x
    simpa only [norm_iteratedFDeriv_zero] using (hd t ht).2 0 (by norm_num) x
  have hil (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fieldLap (g t)) := by
    apply weighted_integrable
      (fieldLap_contDiff (j := 0) ((hd t ht).1.of_le (by norm_num))).continuous
    intro x
    simpa only [norm_iteratedFDeriv_zero] using
      weighted_lap_bound (j := 4) (by exact_mod_cast (hd t ht).1) (hd t ht).2
        0 (by norm_num) x
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) :=
    real_backward_classes P hP θ hθ Y hreal ((hi t ht).add (hil t ht))
  obtain ⟨hz, ha, hv, hgraph⟩ :=
    resolvent_backward_graph (gradGraph μ) P hP θ hθ Y C hY hf hB hT.le hb
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∃ d, WithLp.toLp 2 (Z (g t) - Y (g t), d) ∈ gradGraph μ ∧
        ‖Z (g t) - Y (g t)‖ ^ 2 + θ * ‖d‖ ^ 2 ≤ (c * (5 * D)) ^ 2) ∧
      ‖θ • a t - v t‖ ≤ c * (5 * (1 + ‖laplacianTrace‖) * D) := by
    obtain ⟨he, b, hb, hbound⟩ := backward_strong_bounds (gradGraph μ) P hP θ hθ Y c hc
      hdual (hd t ht).1 hD (hd t ht).2
    have heq : b = a t := generator_value_unique hG hb (hgraph t ht).1
    exact ⟨he, heq ▸ hbound⟩
  exact smooth_strong_approx hn U V hU hV hμ hG T θ _ _ η hT hθ
    (by positivity) hη (fun t => H (g t)) (fun t _ => hH (g t))
    (fun t => Y (g t)) (fun t => Z (g t)) a v (fun t ht => hrep _ (hi t ht))
    (fun t ht => (hr t ht).1) (fun t ht => (hr t ht).2) hz ha hv
    (fun t ht => (hgraph t ht).1) (fun t ht => (hgraph t ht).2) hs

end SigmaModel.FieldCouplingProof
