module

public import Phi44.Defs.S12.Forward
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The one-step joint law in fine and coarse coordinates

The joint measure used in paper lines 3975 and 3982 has the two
level laws as marginals. Its reverse-kernel presentation allows
conditional averaging before integration over the coarse field.
-/

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs

private theorem metric_tilted_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : Y × X → ℝ) (hV : Measurable V) :
    Measurable (fun y => μ.tilted fun x => V (y, x)) := by
  let Z (y : Y) := ∫ x, Real.exp (V (y, x)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_right'.measurable
  let w (p : Y × X) := ENNReal.ofReal (Real.exp (V p) / Z p.1)
  have hw : Measurable w := (hV.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  rw [Measure.measurable_measure]
  intro s hs
  convert (hw.indicator (measurable_snd hs)).lintegral_prod_right' (ν := μ) using 1
  funext y
  rw [Measure.tilted, withDensity_apply _ hs, ← lintegral_indicator hs]
  rfl

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The conditional Gibbs measures form a measurable kernel. -/
public noncomputable def metric_conditionalKernel {H : TorusField (b * N) → ℝ}
    (hH : Measurable H) : Kernel (TorusField N) (TorusField (b * N)) where
  toFun := conditionalLaw b H
  measurable' := by
    refine metric_tilted_measurable volume (fun p => -conditionalPotential b H p.1 p.2) ?_
    have h : Measurable (fun p : TorusField N × TorusField (b * N) =>
         (1 / 2 : ℝ) * ∑ y, ((blockAvg b N *ᵥ p.2) y - p.1 y) ^ 2) := by
      unfold mulVec dotProduct
      fun_prop
    exact ((hH.comp measurable_snd).add h).neg

/-- At every coarse field, normalization of the Gibbs density makes the
conditional kernel Markov. -/
public theorem metric_conditionalKernel_markov {H : TorusField (b * N) → ℝ}
    (hH : Measurable H) (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw b H s)) :
    IsMarkovKernel (metric_conditionalKernel hH) :=
  ⟨hprob⟩

private theorem metric_forward_pair_measurable (C : ObservationChain) (e : ℕ) (he : e ≤ C.M) :
    Measurable (fun φ => (C.stepForward e he φ).map fun φ' => (φ, φ')) := by
  let ν := multivariateGaussian 0 (C.noiseCov e)
  let f : TorusField (C.extSide e) × EuclideanSpace ℝ (TorusSite (C.extSide (e + 1))) →
      TorusField (C.extSide e) × TorusField (C.extSide (e + 1)) :=
    fun p => (p.1, C.stepMean e he *ᵥ p.1 + WithLp.ofLp p.2)
  have hf : Measurable f := by
    refine measurable_fst.prodMk ?_
    refine Measurable.add ?_ ((WithLp.measurable_ofLp _ _).comp measurable_snd)
    unfold mulVec dotProduct
    fun_prop
  have hm : Measurable (fun x => ν.map fun y => f (x, y)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
    funext x
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  convert hm using 1
  funext φ
  change (ν.map fun ξ => C.stepMean e he *ᵥ φ + WithLp.ofLp ξ).map (fun φ' => (φ, φ')) = _
  rw [Measure.map_map measurable_prodMk_left]
  · rfl
  · exact measurable_const.add (WithLp.measurable_ofLp _ _)

private theorem metric_castField_measurable {a a' : ℕ} (h : a = a') :
    Measurable (castField h) := by subst a'; exact measurable_id

private theorem metric_castField_cancel {a a' : ℕ} (h : a = a') (x : TorusField a') :
    castField h (castField h.symm x) = x := by subst a'; rfl

private theorem metric_forward_probability (C : ObservationChain) (e : ℕ) (he : e ≤ C.M)
    (φ : TorusField (C.extSide e)) : IsProbabilityMeasure (C.stepForward e he φ) := by
  unfold ObservationChain.stepForward
  infer_instance

/-- The joint law on the types used by the one-link estimate has the
native fine marginal and the ordinary coarse marginal. -/
public theorem metric_joint_law_marginals (C : ObservationChain) (j : ℕ) (hj : j < C.M)
    (hH : Measurable (C.stepEnergy j hj))
    (hprob : ∀ s, IsProbabilityMeasure (conditionalLaw C.b (C.stepEnergy j hj) s))
    (hμ : IsProbabilityMeasure (C.extLaw (j + 1 + 1)))
    (hcons : (C.extLaw (j + 1)).bind
      (fun φ => (C.stepForward (j + 1) (by omega) φ).map fun φ' => (φ, φ')) =
      (C.extLaw (j + 1 + 1)).bind
      (fun φ' => (C.stepLaw (j + 1) (by omega) φ').map fun φ => (φ, φ'))) :
    let κ := metric_conditionalKernel hH
    let μ := C.extLaw (j + 1 + 1)
    (μ ⊗ₘ κ).map Prod.snd = (C.extLaw (j + 1)).map (castField (C.side_step j hj)) ∧
      (μ ⊗ₘ κ).map Prod.fst = μ := by
  intro κ μ
  let μ' : Measure (TorusField (C.side (j + 1))) := μ
  let ν : Measure (TorusField (C.side j)) := C.extLaw (j + 1)
  change Measure.map (Prod.snd : TorusField (C.side (j + 1)) ×
    TorusField (C.b * C.side (j + 1)) → _) (μ' ⊗ₘ κ) = _ ∧
      Measure.map (Prod.fst : TorusField (C.side (j + 1)) ×
        TorusField (C.b * C.side (j + 1)) → _) (μ' ⊗ₘ κ) = μ'
  let : IsMarkovKernel κ := metric_conditionalKernel_markov hH hprob
  let : IsProbabilityMeasure μ' := hμ
  refine ⟨?_, ?_⟩
  · let f := castField (C.side_step j hj)
    let g := castField (C.side_step j hj).symm
    have hf : Measurable f := metric_castField_measurable _
    have hg : Measurable g := metric_castField_measurable _
    have hfg (x : TorusField (C.b * C.side (j + 1))) : f (g x) = x :=
      metric_castField_cancel _ x
    let L : TorusField (C.side (j + 1)) → Measure (TorusField (C.side j) ×
        TorusField (C.side (j + 1))) :=
      fun φ' => (C.stepLaw (j + 1) (by omega) φ').map fun φ => (φ, φ')
    have hL (s) : L s = (κ s).map (fun x => (g x, s)) := by
      change ((κ s).map g).map (fun φ => (φ, s)) = _
      rw [Measure.map_map measurable_prodMk_right hg]
      rfl
    have hLm : Measurable L := by
      rw [funext hL]
      rw [Measure.measurable_measure]
      intro t ht
      have hh : Measurable (fun p : TorusField (C.side (j + 1)) ×
          TorusField (C.b * C.side (j + 1)) => (g p.2, p.1)) :=
        (hg.comp measurable_snd).prodMk measurable_fst
      convert (Kernel.measurable_kernel_prodMk_left (κ := κ) (hh ht)) using 1
      funext s
      rw [Measure.map_apply (hg.prodMk measurable_const) ht]
      rfl
    ext s hs
    have ht : MeasurableSet ((f ∘ Prod.fst) ⁻¹' s :
        Set (TorusField (C.side j) × TorusField (C.side (j + 1)))) :=
      (hf.comp measurable_fst) hs
    change (μ' ⊗ₘ κ).map Prod.snd s = ν.map f s
    rw [Measure.map_apply measurable_snd hs, Measure.map_apply hf hs,
      Measure.compProd_apply (measurable_snd hs)]
    have hb (x) : κ x (Prod.mk x ⁻¹' (Prod.snd ⁻¹' s)) =
        L x ((f ∘ Prod.fst) ⁻¹' s) := by
      rw [hL x, Measure.map_apply (hg.prodMk measurable_const) ht]
      congr 1
      ext z
      simp only [mem_preimage, Function.comp_apply, hfg]
    simp_rw [hb]
    let R : TorusField (C.side j) → Measure (TorusField (C.side j) ×
        TorusField (C.side (j + 1))) :=
      fun φ => (C.stepForward (j + 1) (by omega) φ).map fun φ' => (φ, φ')
    have hR : Measurable R := metric_forward_pair_measurable C (j + 1) (by omega)
    have hLR : ν.bind R = μ'.bind L := hcons
    rw [← Measure.bind_apply ht hLm.aemeasurable, ← hLR, Measure.bind_apply ht hR.aemeasurable]
    have he (φ : TorusField (C.side j)) : R φ ((f ∘ Prod.fst) ⁻¹' s) =
        (f ⁻¹' s).indicator 1 φ := by
      let K : Measure (TorusField (C.side (j + 1))) := C.stepForward (j + 1) (by omega) φ
      change (K.map (fun φ' => (φ, φ'))) _ = _
      let : IsProbabilityMeasure K := metric_forward_probability C (j + 1) (by omega) φ
      rw [Measure.map_apply measurable_prodMk_left ht]
      by_cases hφ : f φ ∈ s
      · have : ((fun φ' => (φ, φ')) ⁻¹' ((f ∘ Prod.fst) ⁻¹' s) :
            Set (TorusField (C.side (j + 1)))) = univ := by ext x; simp [hφ]
        rw [this, measure_univ, indicator_of_mem (show φ ∈ f ⁻¹' s from hφ)]
        rfl
      · have : ((fun φ' => (φ, φ')) ⁻¹' ((f ∘ Prod.fst) ⁻¹' s) :
            Set (TorusField (C.side (j + 1)))) = ∅ := by ext x; simp [hφ]
        rw [this, measure_empty, indicator_of_notMem (show φ ∉ f ⁻¹' s from hφ)]
    simp_rw [he]
    rw [lintegral_indicator (hf hs), Pi.one_def, setLIntegral_const, one_mul]
  · exact Measure.fst_compProd μ' κ

end Phi44.Proofs
