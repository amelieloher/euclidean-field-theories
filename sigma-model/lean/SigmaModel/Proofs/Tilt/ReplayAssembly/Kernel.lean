module

public import SigmaModel.Proofs.Tilt.ReplayAssembly.Recurrence

/-!
# The kernel of one step from the couplings of the observations and of the words
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.ReplayAsm

/-- Observations, words and margins, sorted by the run. -/
def shuffle (W H M : Type*) [MeasurableSpace W] [MeasurableSpace H] [MeasurableSpace M] :
    (W × W) × ((H × H) × M) ≃ᵐ ((W × H) × (W × H)) × M where
  toFun q := (((q.1.1,q.2.1.1),(q.1.2,q.2.1.2)),q.2.2)
  invFun z := ((z.1.1.1,z.1.2.1),((z.1.1.2,z.1.2.2),z.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun q : (W × W) × ((H × H) × M) =>
      (((q.1.1,q.2.1.1),(q.1.2,q.2.1.2)),q.2.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun z : ((W × H) × (W × H)) × M =>
      ((z.1.1.1,z.1.2.1),((z.1.1.2,z.1.2.2),z.2))
    fun_prop

section kernel
variable {V W H M : Type*} [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace H]
  [MeasurableSpace M]

theorem measurable_starts : Measurable fun p : (V × V) × (W × W) =>
    (((p.1.1,p.2.1),(p.1.2,p.2.2)) : (V × W) × (V × W)) := by fun_prop

theorem measurable_start (v v' : V) : Measurable fun p : W × W =>
    (((v,p.1),(v',p.2)) : (V × W) × (V × W)) := by fun_prop

/-- Draw the observations, then the words. -/
noncomputable def stepKernel (N : Kernel (V × V) (W × W))
    (κ : Kernel ((V × W) × (V × W)) ((H × H) × M)) :
    Kernel (V × V) (((W × H) × (W × H)) × M) :=
  (N ⊗ₖ κ.comap _ measurable_starts).map (shuffle W H M)

instance (N : Kernel (V × V) (W × W)) (κ : Kernel ((V × W) × (V × W)) ((H × H) × M))
    [IsMarkovKernel N] [IsMarkovKernel κ] : IsMarkovKernel (stepKernel N κ) := by
  unfold stepKernel
  exact Kernel.IsMarkovKernel.map _ (shuffle W H M).measurable

theorem stepKernel_apply (N : Kernel (V × V) (W × W))
    (κ : Kernel ((V × W) × (V × W)) ((H × H) × M)) [IsMarkovKernel N] [IsMarkovKernel κ]
    (v v' : V) : stepKernel N κ (v,v') =
      (N (v,v') ⊗ₘ κ.comap _ (measurable_start v v')).map (shuffle W H M) := by
  unfold stepKernel
  rw [Kernel.map_apply _ (shuffle W H M).measurable]
  congr 1
  ext A hA
  rw [Kernel.compProd_apply hA, Measure.compProd_apply hA]
  rfl

/-- What holds almost surely for the observations and for the words. -/
theorem stepKernel_ae (N : Kernel (V × V) (W × W))
    (κ : Kernel ((V × W) × (V × W)) ((H × H) × M)) [IsMarkovKernel N] [IsMarkovKernel κ]
    (v v' : V) {P : W × W → Prop} {Q : (W × W) × ((H × H) × M) → Prop}
    (hP : ∀ᵐ p ∂N (v,v'), P p) (hQm : MeasurableSet {q | Q q})
    (hQ : ∀ᵐ p ∂N (v,v'), ∀ᵐ x ∂κ ((v,p.1),(v',p.2)), Q (p,x))
    {R : ((W × H) × (W × H)) × M → Prop} (hR : ∀ q, P q.1 → Q q → R (shuffle W H M q)) :
    ∀ᵐ z ∂stepKernel N κ (v,v'), R z := by
  rw [stepKernel_apply]
  refine (shuffle W H M).measurableEmbedding.ae_map_iff.mpr ?_
  have h1 : ∀ᵐ q ∂(N (v,v') ⊗ₘ κ.comap _ (measurable_start v v')), P q.1 := by
    have h : Filter.Tendsto Prod.fst (ae (N (v,v') ⊗ₘ κ.comap _ (measurable_start v v')))
        (ae (N (v,v'))) := by
      have hq : Measure.QuasiMeasurePreserving Prod.fst
          (N (v,v') ⊗ₘ κ.comap _ (measurable_start v v')) (N (v,v')) :=
        ⟨measurable_fst, by
          have := Measure.fst_compProd (N (v,v')) (κ.comap _ (measurable_start v v'))
          unfold Measure.fst at this
          rw [this]⟩
      exact hq.tendsto_ae
    exact h.eventually hP
  have h2 : ∀ᵐ q ∂(N (v,v') ⊗ₘ κ.comap _ (measurable_start v v')), Q q :=
    (Measure.ae_compProd_iff hQm).mpr hQ
  filter_upwards [h1, h2] with q a b using hR q a b

theorem stepKernel_moment (N : Kernel (V × V) (W × W))
    (κ : Kernel ((V × W) × (V × W)) ((H × H) × M)) [IsMarkovKernel N] [IsMarkovKernel κ]
    (v v' : V) {f : M → ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (h : ∀ᵐ p ∂N (v,v'), ∫⁻ x, f x.2 ∂κ ((v,p.1),(v',p.2)) ≤ K) :
    ∫⁻ z, f z.2 ∂stepKernel N κ (v,v') ≤ K := by
  have hf2 : Measurable fun z : ((W × H) × (W × H)) × M => f z.2 := hf.comp measurable_snd
  rw [stepKernel_apply, lintegral_map hf2 (shuffle W H M).measurable]
  have hm : Measurable fun q : (W × W) × ((H × H) × M) => f ((shuffle W H M) q).2 :=
    (hf.comp measurable_snd).comp (shuffle W H M).measurable
  rw [Measure.lintegral_compProd hm]
  refine (lintegral_mono_ae (g := fun _ => K) ?_).trans ?_
  · filter_upwards [h] with p hp using hp
  · rw [lintegral_const, measure_univ, mul_one]

theorem stepKernel_marginal (N : Kernel (V × V) (W × W))
    (κ : Kernel ((V × W) × (V × W)) ((H × H) × M)) [IsMarkovKernel N] [IsMarkovKernel κ]
    (v v' : V) (ν ν' : Measure W) (hν : (N (v,v')).map Prod.fst = ν)
    (hν' : (N (v,v')).map Prod.snd = ν') (D D' : W → Measure H) (T T' : Measure (W × H))
    (hT : ∀ A, MeasurableSet A → T A = ∫⁻ w, D w {h | (w,h) ∈ A} ∂ν)
    (hT' : ∀ A, MeasurableSet A → T' A = ∫⁻ w, D' w {h | (w,h) ∈ A} ∂ν')
    (hD : ∀ A : Set (W × H), MeasurableSet A → Measurable fun w => D w {h | (w,h) ∈ A})
    (hD' : ∀ A : Set (W × H), MeasurableSet A → Measurable fun w => D' w {h | (w,h) ∈ A})
    (h : ∀ᵐ p ∂N (v,v'), Bg.IsCoupling (D p.1) (D' p.2) ((κ ((v,p.1),(v',p.2))).map Prod.fst)) :
    Bg.IsCoupling T T' ((stepKernel N κ (v,v')).map Prod.fst) := by
  have hs := (shuffle W H M).measurable
  rw [stepKernel_apply]
  constructor
  · rw [Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) hs]
    refine marginal (N (v,v')) (κ.comap _ (measurable_start v v')) measurable_fst
      (k := fun x : (H × H) × M => x.1.1) (measurable_fst.comp measurable_fst) ν hν D T hT hD ?_
    filter_upwards [h] with p hp
    rw [← hp.1, Measure.map_map measurable_fst measurable_fst, Kernel.comap_apply]
    rfl
  · rw [Measure.map_map measurable_snd measurable_fst,
      Measure.map_map (measurable_snd.comp measurable_fst) hs]
    refine marginal (N (v,v')) (κ.comap _ (measurable_start v v')) measurable_snd
      (k := fun x : (H × H) × M => x.1.2) (measurable_snd.comp measurable_fst) ν' hν' D' T' hT' hD' ?_
    filter_upwards [h] with p hp
    rw [← hp.2, Measure.map_map measurable_snd measurable_fst, Kernel.comap_apply]
    rfl

end kernel
end SigmaModel.Tilt.ReplayAsm
