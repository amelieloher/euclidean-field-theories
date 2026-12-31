module

public import SigmaModel.Proofs.FieldLimit.Coupling.ResolventGraph
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import SigmaModel.Defs.FieldLimit.Drift
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import all SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Reading the form energy in the Euclidean bracket coordinates, L8165–L8223. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldCouplingProof

open Bg

noncomputable section

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ}

/-- The real tangent gradient array of a scalar ambient test. -/
def realGradientArray (F : (ι → Amb n) → ℝ) (q : Config ι n) :
    EuclideanSpace ℝ (ι × Fin n) :=
  WithLp.toLp 2 fun ij => fderiv ℝ F (ambient q) (FormCalc.frame q ij)

/-- The closed gradient of a smooth scalar class agrees with the explicit
ambient tangent derivatives. -/
theorem smooth_gradient_rep (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hG : Spectrum.IsClosedGraph (gradGraph μ))
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (f : FunL2 μ) (d : FormL2 μ)
    (hf : (f : Config ι n → ℂ) =ᵐ[μ] fun q => (F (ambient q) : ℂ))
    (hd : WithLp.toLp 2 (f, d) ∈ gradGraph μ) :
    ∀ᵐ z ∂(μ.prod Measure.count), ∀ i : Fin n,
      d z i = (realGradientArray F z.1 (z.2, i) : ℂ) := by
  let L := TorusProcessExists.fullTest (fun u => (F u : ℂ))
    (Complex.ofRealCLM.contDiff.comp hF)
  let d₀ : FormL2 μ := (TorusProcessExists.gradient_memLp μ L).toLp _
  have hrep : d₀ =ᵐ[μ.prod Measure.count] fun z => L.grad z.1 z.2 :=
    (TorusProcessExists.gradient_memLp μ L).coeFn_toLp
  have hmem : WithLp.toLp 2 (f, d₀) ∈ gradGraph μ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨L, hf, hrep⟩)
  have hdiff : WithLp.toLp 2 ((0 : FunL2 μ), d - d₀) ∈ gradGraph μ := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using (gradGraph μ).sub_mem hd hmem
  have he : d = d₀ := sub_eq_zero.mp (hG.single_valued _ hdiff)
  rw [he]
  filter_upwards [hrep] with z hz
  intro i
  rw [hz, ← Penalty.extendLocal_grad]
  have hL : Penalty.extendLocal L = fun u => (F u : ℂ) := rfl
  rw [hL]
  have hD := (Complex.ofRealCLM.hasFDerivAt.comp (ambient z.1)
    (hF.differentiable (by simp) _).hasFDerivAt).fderiv
  change (fderiv ℝ (Complex.ofRealCLM ∘ F) (ambient z.1)) (FormCalc.frame z.1 (z.2, i)) = _
  rw [hD, ContinuousLinearMap.comp_apply]
  rfl

/-- The L² norm squared of a class equals the integral of its squared norm. -/
theorem lp_norm_sq_integral {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- The Euclidean array of tangent frame derivatives has exactly the closed
gradient norm. -/
theorem gradient_array_norm {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (d : FormL2 μ)
    (hd : ∀ᵐ z ∂(μ.prod Measure.count), ∀ i : Fin n,
      d z i = (realGradientArray F z.1 (z.2, i) : ℂ)) :
    eLpNorm (realGradientArray F) 2 μ = ENNReal.ofReal ‖d‖ := by
  have hc : Continuous (realGradientArray F) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro ij
    have hd := hF.continuous_fderiv (by simp)
    exact (hd.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))).clm_apply
      (by
        classical
        unfold FormCalc.frame FormCalc.ambFrame tang ambient
        apply continuous_pi
        intro j
        by_cases hj : j = ij.1
        · subst j
          simp only [Pi.single_eq_same]
          fun_prop
        · simp only [Pi.single_eq_of_ne hj]
          fun_prop)
  have hmem : MemLp (realGradientArray F) 2 μ :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg d), lp_norm_sq_integral]
  congr 2
  rw [integral_prod _ ((Lp.memLp d).integrable_norm_pow' (p := 2))]
  simp only [integral_count]
  apply integral_congr_ae
  have hcoords : ∀ᵐ q ∂μ, ∀ x : ι, ∀ i : Fin n,
      d (q, x) i = (realGradientArray F q (x, i) : ℂ) := by
    have h := (Measure.ae_ae_of_ae_prod hd)
    filter_upwards [h] with q hq
    exact Measure.ae_count_iff.mp hq
  filter_upwards [hcoords] with q hq
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq x i, Complex.norm_real]

/-- The form difference can be read as the difference of the real tangent
arrays on smooth tests. -/
theorem gradient_array_difference {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) (F H : (ι → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (f h : FunL2 μ) (d : FormL2 μ)
    (hf : (f : Config ι n → ℂ) =ᵐ[μ] fun q => (F (ambient q) : ℂ))
    (hh : (h : Config ι n → ℂ) =ᵐ[μ] fun q => (H (ambient q) : ℂ))
    (hd : WithLp.toLp 2 (f - h, d) ∈ gradGraph μ) :
    eLpNorm (realGradientArray F - realGradientArray H) 2 μ = ENNReal.ofReal ‖d‖ := by
  have hrep : (f - h : FunL2 μ) =ᵐ[μ] fun q => ((F - H) (ambient q) : ℂ) := by
    filter_upwards [Lp.coeFn_sub f h, hf, hh] with q hq hfq hhq
    rw [hq, Pi.sub_apply, hfq, hhq, Pi.sub_apply, Complex.ofReal_sub]
  have h := smooth_gradient_rep μ hG (F - H) (hF.sub hH) (f - h) d hrep hd
  have he : realGradientArray (F - H) = realGradientArray F - realGradientArray H := by
    ext q ij
    simp only [realGradientArray, Pi.sub_apply, PiLp.sub_apply,
      fderiv_sub (hF.differentiable (by simp) _) (hH.differentiable (by simp) _), sub_apply]
  rw [← he]
  exact gradient_array_norm (F - H) (hF.sub hH) d h

/-- The energy error of the resolvent correction and the generator-graph
approximation add in the gradient norm. -/
theorem gradient_error_of_resolvent {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) (F H : (ι → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (f h z a g : FunL2 μ)
    (hf : (f : Config ι n → ℂ) =ᵐ[μ] fun q => (F (ambient q) : ℂ))
    (hh : (h : Config ι n → ℂ) =ᵐ[μ] fun q => (H (ambient q) : ℂ))
    (hfg : Spectrum.IsGenerator (gradGraph μ) f g)
    (hza : Spectrum.IsGenerator (gradGraph μ) z a)
    (d : FormL2 μ) (hd : WithLp.toLp 2 (z - h, d) ∈ gradGraph μ)
    (θ A η : ℝ) (hθ : 0 < θ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (henergy : θ * ‖d‖ ^ 2 ≤ A ^ 2)
    (hvalue : ‖f - z‖ ≤ η) (hgen : ‖g - a‖ ≤ η) :
    eLpNorm (Real.sqrt θ • (realGradientArray F - realGradientArray H)) 2 μ ≤
      ENNReal.ofReal (A + Real.sqrt θ * η) := by
  obtain ⟨df, hdf, hfg⟩ := hfg
  obtain ⟨dz, hdz, hza⟩ := hza
  let e := df - dz
  have he : WithLp.toLp 2 (f - z, e) ∈ gradGraph μ := by
    simpa only [e, ← WithLp.toLp_sub, Prod.mk_sub_mk] using (gradGraph μ).sub_mem hdf hdz
  have hea : GraphAdjoint (gradGraph μ) e (g - a) := by
    intro w hw
    simp [e, inner_sub_left, hfg w hw, hza w hw]
  have hen := generator_gradient_bound he hea
  have heη : ‖e‖ ≤ η := by
    apply (sq_le_sq₀ (norm_nonneg _) hη).mp
    exact hen.trans (by rw [pow_two]; exact mul_le_mul hvalue hgen (norm_nonneg _) hη)
  have hall : WithLp.toLp 2 (f - h, e + d) ∈ gradGraph μ := by
    have h := (gradGraph μ).add_mem he hd
    rw [← WithLp.toLp_add, Prod.mk_add_mk, sub_add_sub_cancel] at h
    exact h
  have hdA : Real.sqrt θ * ‖d‖ ≤ A := by
    apply (sq_le_sq₀ (by positivity) hA).mp
    rwa [mul_pow, Real.sq_sqrt hθ.le]
  rw [eLpNorm_const_smul, gradient_array_difference hG F H hF hH f h (e + d) hf hh hall,
    ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.sqrt θ * (‖e‖ + ‖d‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_add, add_comm A]
      exact add_le_add (mul_le_mul_of_nonneg_left heη (Real.sqrt_nonneg _)) hdA

end

end SigmaModel.FieldCouplingProof
