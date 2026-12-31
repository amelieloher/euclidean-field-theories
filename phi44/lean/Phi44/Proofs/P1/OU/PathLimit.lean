module

public import Phi44.Proofs.P1.OU.PathConvergence
public import Phi44.Proofs.P1.OU.KolmogorovTight
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convergence in law on path space from moment bounds and characteristic functions

Theorem D, Step 1 and Step 4 (paper lines 4945 and 5007): Kolmogorov tightness, applied to a tail of
the family, together with the convergence of all finite-dimensional marginals, gives convergence in
law on `C([0,∞), ℝⁿ)`. The finite-dimensional marginals are identified by their characteristic
functions (Lévy's theorem).
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

/-- Tightness of a tail of the family and convergence of the finite marginals give convergence. -/
public theorem ou_tendsto_of_eventually_tight
    {ι : Type*} {l : Filter ι} {n : ℕ}
    (μs : ι → ProbabilityMeasure C(ℝ≥0, Fin n → ℝ))
    (μ : ProbabilityMeasure C(ℝ≥0, Fin n → ℝ)) (S : Set ι) (hS : S ∈ l)
    (hTight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' (μs '' S)))
    (hMarg : ∀ I : Finset ℝ≥0,
      Tendsto (fun i => (μs i).map (fun p => fun t : I => p t)) l
        (𝓝 (μ.map (fun p => fun t : I => p t)))) :
    Tendsto μs l (𝓝 μ) := by
  have hrange : range (Subtype.val : S → ι) ∈ l := by rwa [Subtype.range_coe]
  have h := ou_tendsto_of_tight_finiteMarginals (l := comap (Subtype.val : S → ι) l)
    (fun i : S => μs i) μ (by rwa [← Set.image_eq_range]) (fun I => (hMarg I).comp tendsto_comap)
  rw [← map_comap_of_mem hrange, tendsto_map'_iff]
  exact h

private theorem ou_charFun_map {K : Type*} [Fintype K] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : Ω → K → ℝ) (hV : AEMeasurable V P) (t : EuclideanSpace ℝ K) :
    charFun (P.map fun ω => (EuclideanSpace.equiv K ℝ).symm (V ω)) t =
      ∫ ω, Complex.exp (((∑ k, t k * V ω k : ℝ) : ℂ) * Complex.I) ∂P := by
  have hm : AEMeasurable (fun ω => (EuclideanSpace.equiv K ℝ).symm (V ω)) P :=
    (EuclideanSpace.equiv K ℝ).symm.continuous.measurable.comp_aemeasurable hV
  rw [charFun_apply, integral_map hm (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 3

/-- Convergence in law of finite-dimensional random vectors from the characteristic functions of all
real linear combinations (Lévy's theorem). -/
public theorem ou_tendstoInDistribution_of_charFun {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : Type*} [Fintype K]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ι → Ω → K → ℝ} {V' : Ω' → K → ℝ}
    (hV : ∀ i, AEMeasurable (V i) P) (hV' : AEMeasurable V' P')
    (h : ∀ a : K → ℝ, Tendsto (fun i => ∫ ω, Complex.exp (((∑ k, a k * V i ω k : ℝ) : ℂ) *
        Complex.I) ∂P) l (𝓝 (∫ ω, Complex.exp (((∑ k, a k * V' ω k : ℝ) : ℂ) * Complex.I) ∂P'))) :
    TendstoInDistribution V l V' (fun _ => P) P' := by
  have hm : ∀ i, AEMeasurable (fun ω => (EuclideanSpace.equiv K ℝ).symm (V i ω)) P := fun i =>
    (EuclideanSpace.equiv K ℝ).symm.continuous.measurable.comp_aemeasurable (hV i)
  have hm' : AEMeasurable (fun ω => (EuclideanSpace.equiv K ℝ).symm (V' ω)) P' :=
    (EuclideanSpace.equiv K ℝ).symm.continuous.measurable.comp_aemeasurable hV'
  have hE : TendstoInDistribution (fun i ω => (EuclideanSpace.equiv K ℝ).symm (V i ω)) l (fun ω => (EuclideanSpace.equiv K ℝ).symm (V' ω))
      (fun _ => P) P' := by
    refine ⟨hm, hm', ?_⟩
    refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
    have hc : ∀ t : EuclideanSpace ℝ K, Tendsto (fun m => charFun
        ((P).map (fun ω => (EuclideanSpace.equiv K ℝ).symm (V (u m) ω))) t) atTop
        (𝓝 (charFun (P'.map fun ω => (EuclideanSpace.equiv K ℝ).symm (V' ω)) t)) := fun t => by
      simp only [ou_charFun_map P _ (hV _), ou_charFun_map P' _ hV']
      exact (h (fun k => t k)).comp hu
    exact (TendstoInDistribution.of_tendsto_charFun (P := fun _ => P)
      (X := fun m ω => (EuclideanSpace.equiv K ℝ).symm (V (u m) ω)) (X' := fun ω => (EuclideanSpace.equiv K ℝ).symm (V' ω))
      (fun m => hm (u m)) hm' hc).tendsto
  have := hE.continuous_comp (EuclideanSpace.equiv K ℝ).continuous
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using this

/-- **Convergence in law on path space** (Theorem D, Steps 1 and 4): uniform moment bounds
(`𝔼‖X_0‖² ≤ C`, `𝔼‖X_t − X_s‖⁴ ≤ C_T |t−s|²`, eventually along `l`) and convergence of the
characteristic functions of all finite-dimensional real linear combinations imply convergence in law
in `C([0,∞), ℝⁿ)`. -/
public theorem ou_tendstoInDistribution_of_moments_charFun
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (X : ι → Ω → C(ℝ≥0, Fin n → ℝ)) (Z : Ω' → C(ℝ≥0, Fin n → ℝ))
    (hX : ∀ i, AEMeasurable (X i) P) (hZ : AEMeasurable Z P')
    (S : Set ι) (hS : S ∈ l)
    (h0 : ∃ C : ℝ≥0, ∀ i ∈ S, ∫⁻ ω, ‖X i ω 0‖ₑ ^ 2 ∂P ≤ C)
    (h4 : ∀ T : ℕ, ∃ C : ℝ≥0, ∀ i ∈ S, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
      ∫⁻ ω, ‖X i ω t - X i ω s‖ₑ ^ 4 ∂P ≤ C * edist s t ^ 2)
    (hchar : ∀ (I : Finset ℝ≥0) (a : I × Fin n → ℝ),
      Tendsto (fun i => ∫ ω, Complex.exp (((∑ k, a k * X i ω k.1 k.2 : ℝ) : ℂ) * Complex.I) ∂P) l
        (𝓝 (∫ ω, Complex.exp (((∑ k, a k * Z ω k.1 k.2 : ℝ) : ℂ) * Complex.I) ∂P'))) :
    TendstoInDistribution X l Z (fun _ => P) P' := by
  let μs : ι → ProbabilityMeasure C(ℝ≥0, Fin n → ℝ) := fun i =>
    ⟨P.map (X i), inferInstance⟩
  let μ : ProbabilityMeasure C(ℝ≥0, Fin n → ℝ) := ⟨P'.map Z, inferInstance⟩
  have hmom : ∀ (f : C(ℝ≥0, Fin n → ℝ) → ℝ≥0∞) (hf : Measurable f) (i : ι),
      ∫⁻ p, f p ∂(μs i : Measure _) = ∫⁻ ω, f (X i ω) ∂P := fun f hf i =>
    lintegral_map' hf.aemeasurable (hX i)
  have hTight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' (μs '' S)) := by
    have := ou_isTightMeasureSet_of_moments (fun i : S => μs i)
      (by
        obtain ⟨C, hC⟩ := h0
        refine ⟨C, fun i => ?_⟩
        rw [hmom (fun p => ‖p 0‖ₑ ^ 2)
          ((continuous_eval_const (0 : ℝ≥0)).enorm.measurable.pow_const 2)]
        exact hC i i.2)
      (fun T => by
        obtain ⟨C, hC⟩ := h4 T
        refine ⟨C, fun i s t hs ht => ?_⟩
        rw [hmom (fun p => ‖p t - p s‖ₑ ^ 4)
          ((((continuous_eval_const t).sub (continuous_eval_const s)).enorm.measurable).pow_const 4)]
        exact hC i i.2 s t hs ht)
    rw [Set.image_image, Set.image_eq_range]
    rwa [← Set.image_eq_range, Set.image_image, Set.image_eq_range] at this
  refine ⟨hX, hZ, ou_tendsto_of_eventually_tight μs μ S hS hTight fun I => ?_⟩
  let g : (I × Fin n → ℝ) → (I → Fin n → ℝ) := fun v t j => v (t, j)
  have hg : Continuous g := by fun_prop
  let g' : C(ℝ≥0, Fin n → ℝ) → (I × Fin n → ℝ) := fun p k => p k.1 k.2
  have hg' : Continuous g' := continuous_pi fun k =>
    (continuous_apply k.2).comp (continuous_eval_const (k.1 : ℝ≥0))
  let V : ι → Ω → (I × Fin n → ℝ) := fun i ω => g' (X i ω)
  let V' : Ω' → (I × Fin n → ℝ) := fun ω => g' (Z ω)
  have hT := (ou_tendstoInDistribution_of_charFun (l := l) (P := P) (P' := P') (V := V) (V' := V')
    (fun i => hg'.measurable.comp_aemeasurable (hX i)) (hg'.measurable.comp_aemeasurable hZ)
    (fun a => hchar I a)).continuous_comp hg
  have hr : Continuous (fun (p : C(ℝ≥0, Fin n → ℝ)) (t : I) => p t) :=
    continuous_pi fun t => continuous_eval_const (t : ℝ≥0)
  have e1 : ∀ i, (μs i).map (fun (p : C(ℝ≥0, Fin n → ℝ)) (t : I) => p t) =
      ⟨P.map (g ∘ V i), inferInstance⟩ := fun i =>
    Subtype.ext (AEMeasurable.map_map_of_aemeasurable hr.measurable.aemeasurable (hX i))
  have e2 : μ.map (fun (p : C(ℝ≥0, Fin n → ℝ)) (t : I) => p t) =
      ⟨P'.map (g ∘ V'), inferInstance⟩ :=
    Subtype.ext (AEMeasurable.map_map_of_aemeasurable hr.measurable.aemeasurable hZ)
  rw [e2]
  exact (tendsto_congr e1).2 hT.tendsto

end Phi44.Proofs
