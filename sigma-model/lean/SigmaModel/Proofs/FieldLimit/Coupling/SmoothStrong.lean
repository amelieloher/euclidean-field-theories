module

public import SigmaModel.Proofs.FieldLimit.Coupling.RealResolvent
public import SigmaModel.Proofs.FieldLimit.Coupling.GradientNorm
import all SigmaModel.Proofs.FieldLimit.Coupling.RealGenerator

/-! # Smooth representatives retaining the strong drift and gradient estimates,
L8155–L8186 and L8192–L8218. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

open Bg FormCalc

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {n : ℕ}

private theorem lp_norm_read {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (f : Lp E 2 μ) {g : Ω → E} (h : (f : Ω → E) =ᵐ[μ] g) :
    eLpNorm g 2 μ = ENNReal.ofReal ‖f‖ := by
  rw [← eLpNorm_congr_ae h, ← Lp.enorm_def, ← ofReal_norm]

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem real_difference_norm {μ : Measure (Config ι n)} (f g : FunL2 μ)
    (hf : ∀ᵐ q ∂μ, (f q).im = 0) (hg : ∀ᵐ q ∂μ, (g q).im = 0) :
    ‖f - g‖ = ‖realClass μ f - realClass μ g‖ := by
  rw [← map_sub, norm_realClass_eq]
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with q hq h1 h2
  rw [hq, Pi.sub_apply, Complex.sub_im, h1, h2, sub_zero]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem smooth_drift_error (V : (ι → Amb n) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (w w' : realSmoothTests (ι := ι) (n := n))
    (a v : FunL2 μ) (θ B η : ℝ) (hθ : 0 ≤ θ)
    (hdrift : ‖θ • a - v‖ ≤ B)
    (h₂ : ‖realSmoothGenerator V hV μ w - realClass μ a‖ ≤ η)
    (h₃ : ‖realSmoothValue μ w' - realClass μ v‖ ≤ η) :
    eLpNorm (fun q => w'.val (ambient q) + θ * spinDiffusionGen V w.val (ambient q)) 2 μ ≤
      ENNReal.ofReal (B + (1 + θ) * η) := by
  let l := realSmoothValue μ w' - θ • realSmoothGenerator V hV μ w
  have hrep : (l : Config ι n → ℝ) =ᵐ[μ]
      fun q => w'.val (ambient q) + θ * spinDiffusionGen V w.val (ambient q) := by
    filter_upwards [Lp.coeFn_sub (realSmoothValue μ w') (θ • realSmoothGenerator V hV μ w),
      Lp.coeFn_smul θ (realSmoothGenerator V hV μ w),
      realSmoothValue_ae μ w', realSmoothGenerator_ae V hV μ w] with q hs hsm hq hq'
    dsimp only [l]
    rw [hs, Pi.sub_apply, hsm, Pi.smul_apply, hq, hq', smul_eq_mul, mul_neg, sub_neg_eq_add]
  rw [lp_norm_read _ hrep]
  apply ENNReal.ofReal_le_ofReal
  have hE : ‖realClass μ v - θ • realClass μ a‖ ≤ B := by
    rw [← map_smul, ← map_sub]
    exact (realClass_norm_le μ _).trans (by rw [norm_sub_rev]; exact hdrift)
  calc
    ‖l‖ = ‖(realSmoothValue μ w' - realClass μ v) +
        (realClass μ v - θ • realClass μ a) +
        θ • (realClass μ a - realSmoothGenerator V hV μ w)‖ := by
      congr 1
      dsimp [l]
      rw [smul_sub]
      abel
    _ ≤ ‖realSmoothValue μ w' - realClass μ v‖ +
        ‖realClass μ v - θ • realClass μ a‖ +
        ‖θ • (realClass μ a - realSmoothGenerator V hV μ w)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ η + B + θ * η := by
      rw [norm_smul, Real.norm_of_nonneg hθ, norm_sub_rev (realClass μ a)]
      exact add_le_add (add_le_add h₃ hE) (mul_le_mul_of_nonneg_left h₂ hθ)
    _ = _ := by ring

private theorem smooth_strong_at (hn : 2 ≤ n) (V : (ι → Amb n) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hμ : μ = spinEnergyLaw V) (hG : Spectrum.IsClosedGraph (gradGraph μ))
    (θ A B η : ℝ) (hθ : 0 < θ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (H : (ι → Amb n) → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (w w' : realSmoothTests (ι := ι) (n := n))
    (y z a v : FunL2 μ)
    (hy : (y : Config ι n → ℂ) =ᵐ[μ] fun q => (H (ambient q) : ℂ))
    (hrealZ : ∀ᵐ q ∂μ, (z q).im = 0) (hrealA : ∀ᵐ q ∂μ, (a q).im = 0)
    (hgen : Spectrum.IsGenerator (gradGraph μ) z a)
    (d : FormL2 μ) (hd : WithLp.toLp 2 (z - y, d) ∈ gradGraph μ)
    (he : ‖z - y‖ ^ 2 + θ * ‖d‖ ^ 2 ≤ A ^ 2)
    (hdrift : ‖θ • a - v‖ ≤ B)
    (h₁ : ‖realSmoothValue μ w - realClass μ z‖ ≤ η)
    (h₂ : ‖realSmoothGenerator V hV μ w - realClass μ a‖ ≤ η)
    (h₃ : ‖realSmoothValue μ w' - realClass μ v‖ ≤ η) :
    eLpNorm (fun q => w.val (ambient q) - H (ambient q)) 2 μ ≤ ENNReal.ofReal (A + η) ∧
    eLpNorm (fun q => w'.val (ambient q) + θ * spinDiffusionGen V w.val (ambient q)) 2 μ ≤
      ENNReal.ofReal (B + (1 + θ) * η) ∧
    eLpNorm (Real.sqrt θ • (realGradientArray w.val - realGradientArray H)) 2 μ ≤
      ENNReal.ofReal (A + Real.sqrt θ * η) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) w.val := w.property
  obtain ⟨f, g, hfg, hf, hg⟩ := real_test_generator (by omega) V hV μ hμ w.val hw
  have hf₀ : realClass μ f = realSmoothValue μ w := by
    apply Lp.ext
    filter_upwards [realClass_ae μ f, hf, realSmoothValue_ae μ w] with q hr hq hq'
    rw [hr, hq, hq', Complex.ofReal_re]
  have hg₀ : realClass μ g = realSmoothGenerator V hV μ w := by
    apply Lp.ext
    filter_upwards [realClass_ae μ g, hg, realSmoothGenerator_ae V hV μ w] with q hr hq hq'
    rw [hr, hq, hq', Complex.ofReal_re]
  have hfreal : ∀ᵐ q ∂μ, (f q).im = 0 := by
    filter_upwards [hf] with q hq
    rw [hq, Complex.ofReal_im]
  have hgreal : ∀ᵐ q ∂μ, (g q).im = 0 := by
    filter_upwards [hg] with q hq
    rw [hq, Complex.ofReal_im]
  have hz₁ : ‖f - z‖ ≤ η := by rw [real_difference_norm f z hfreal hrealZ, hf₀]; exact h₁
  have hz₂ : ‖g - a‖ ≤ η := by rw [real_difference_norm g a hgreal hrealA, hg₀]; exact h₂
  have hval : ‖z - y‖ ≤ A := (sq_le_sq₀ (norm_nonneg _) hA).mp
      (by nlinarith [he, mul_nonneg hθ.le (sq_nonneg ‖d‖)])
  have henergy : θ * ‖d‖ ^ 2 ≤ A ^ 2 := by linarith [sq_nonneg ‖z-y‖]
  refine ⟨?_, smooth_drift_error V hV μ w w' a v θ B η hθ.le hdrift h₂ h₃, ?_⟩
  · have hrep : (realClass μ (f - y) : Config ι n → ℝ) =ᵐ[μ]
        fun q => w.val (ambient q) - H (ambient q) := by
      filter_upwards [realClass_ae μ (f - y), Lp.coeFn_sub f y, hf, hy] with q hr hs hq hq'
      rw [hr, hs, Pi.sub_apply, hq, hq', Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    rw [lp_norm_read _ hrep]
    exact ENNReal.ofReal_le_ofReal ((realClass_norm_le μ _).trans (by
      calc
        ‖f - y‖ = ‖(f - z) + (z - y)‖ := by congr 1; abel
        _ ≤ ‖f - z‖ + ‖z - y‖ := norm_add_le _ _
        _ ≤ η + A := add_le_add hz₁ hval
        _ = A + η := add_comm _ _))
  · exact gradient_error_of_resolvent hG _ _ hw hH f y z a g hf hy hfg hgen d hd θ A η
      hθ hA hη henergy hz₁ hz₂

/-- A graph-norm polynomial approximation preserves both estimates of strong
resolvent correction, with an arbitrarily small additional tolerance. -/
theorem smooth_strong_approx (hn : 2 ≤ n) (U V : (ι → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    [IsFiniteMeasure (expLaw U)] (hμ : expLaw U = spinEnergyLaw V)
    (hG : Spectrum.IsClosedGraph (gradGraph (expLaw U)))
    (T θ A B η : ℝ) (hT : 0 < T) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hη : 0 < η)
    (H : ℝ → (ι → Amb n) → ℝ) (hH : ∀ t ∈ Icc 0 T, ContDiff ℝ (⊤ : ℕ∞) (H t))
    (y z a v : ℝ → FunL2 (expLaw U))
    (hy : ∀ t ∈ Icc 0 T, (y t : Config ι n → ℂ) =ᵐ[expLaw U] fun q => (H t (ambient q) : ℂ))
    (hrealZ : ∀ t ∈ Icc 0 T, ∀ᵐ q ∂expLaw U, (z t q).im = 0)
    (hrealA : ∀ t ∈ Icc 0 T, ∀ᵐ q ∂expLaw U, (a t q).im = 0)
    (hz : ContinuousOn z (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T))
    (hgen : ∀ t ∈ Icc 0 T, Spectrum.IsGenerator (gradGraph (expLaw U)) (z t) (a t))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hstrong : ∀ t ∈ Icc 0 T, (∃ d : FormL2 (expLaw U),
      WithLp.toLp 2 (z t - y t, d) ∈ gradGraph (expLaw U) ∧
        ‖z t - y t‖ ^ 2 + θ * ‖d‖ ^ 2 ≤ A ^ 2) ∧ ‖θ • a t - v t‖ ≤ B) :
    ∃ G : ℝ × (ι → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ t ∈ Icc 0 T,
        eLpNorm (fun q => G (t, ambient q) - H t (ambient q)) 2 (expLaw U) ≤
          ENNReal.ofReal (A + η) ∧
        eLpNorm (fun q => deriv (fun u => G (u, ambient q)) t +
          θ * spinDiffusionGen V (fun w => G (t, w)) (ambient q)) 2 (expLaw U) ≤
            ENNReal.ofReal (B + (1 + θ) * η) ∧
        eLpNorm (Real.sqrt θ • (realGradientArray (fun w => G (t, w)) -
          realGradientArray (H t))) 2 (expLaw U) ≤ ENNReal.ofReal (A + Real.sqrt θ * η) := by
  let μ := expLaw U
  obtain ⟨k, b, hb⟩ := approximate_generator_time hn U V hU hV hμ hG T η hT hη
    z a v hz ha hv hgen hderiv
  let G := fun p : ℝ × (ι → Amb n) => (smoothTimePoly b p.1).val p.2
  refine ⟨G, smoothTimePoly_smooth b, fun t ht => ?_⟩
  let w := smoothTimePoly b t
  let w' := smoothTimePolyDeriv b t
  have hw : ContDiff ℝ (⊤ : ℕ∞) w.val := w.property
  obtain ⟨h₁, h₂, h₃⟩ := hb t ht
  obtain ⟨⟨d, hd, he⟩, hdrift⟩ := hstrong t ht
  have h := smooth_strong_at hn V hV μ hμ hG θ A B η hθ hA hη.le
    (H t) (hH t ht) w w' (y t) (z t) (a t) (v t) (hy t ht)
    (hrealZ t ht) (hrealA t ht) (hgen t ht) d hd he hdrift h₁ h₂ h₃
  refine ⟨h.1, ?_, h.2.2⟩
  change eLpNorm (fun q => deriv (fun u => (smoothTimePoly b u).val (ambient q)) t +
    θ * spinDiffusionGen V w.val (ambient q)) 2 μ ≤ _
  simp_rw [smoothTimePoly_deriv]
  exact h.2.1

end

end SigmaModel.FieldCouplingProof
