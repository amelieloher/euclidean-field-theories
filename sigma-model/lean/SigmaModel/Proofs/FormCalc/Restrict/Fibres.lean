module

public import SigmaModel.Proofs.FormCalc.Restrict.Arrays
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-! Conditional restriction of the square integrable fields (L4836–L4840, L5924–L5927). -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.FormCalc.Restrict

open Bg Subdivision

variable {n t w : ℕ}

/-- Parent-region data, including the embedding of the child labels. -/
structure Region (n t w : ℕ) where
  β : ℝ
  Y : Finset (Site t w)
  Q : Finset (Site t w)
  subset : Y ⊆ Q
  η : Config (Site t w) n
  hn : 2 ≤ n

namespace Region

variable (R : Region n t w)

@[expose] def s : R.Y → R.Q := fun x => ⟨x, R.subset x.property⟩
theorem s_injective : Function.Injective R.s :=
  fun _ _ h => Subtype.ext (congrArg (fun x : R.Q => x.val) h)

@[expose] def g (q : Config R.Q n) : Config (Site t w) n := glue R.Q q R.η
@[expose] def e (q : Config R.Q n) (r : Config R.Y n) : Config R.Q n :=
  resample R.Q R.Y R.η q r
@[expose] noncomputable def ν := condLaw R.β R.Q R.η
@[expose] noncomputable def μ (q : Config R.Q n) := condLaw R.β R.Y (R.g q)

instance : IsProbabilityMeasure R.ν := isProbabilityMeasure_condLaw (by have := R.hn; omega) _ _ _
instance (q : Config R.Q n) : IsProbabilityMeasure (R.μ q) :=
  isProbabilityMeasure_condLaw (by have := R.hn; omega) _ _ _

theorem measurable_g : Measurable R.g := (continuous_glue R.Q R.η).measurable

theorem measurable_e (q : Config R.Q n) : Measurable (R.e q) :=
  R.Q.measurable_restrict.comp (continuous_glue R.Y (R.g q)).measurable

theorem e_at (q : Config R.Q n) (r : Config R.Y n) (x : R.Y) : R.e q r (R.s x) = r x := by
  exact glue_of_mem r (R.g q) x.property

theorem e_off (q : Config R.Q n) (r : Config R.Y n) (x : R.Q) (hx : x ∉ Set.range R.s) :
    R.e q r x = q x := by
  have hxY : x.val ∉ R.Y := fun hy => hx ⟨⟨x.val, hy⟩, Subtype.ext rfl⟩
  exact (glue_of_notMem r (R.g q) hxY).trans (glue_of_mem q R.η x.property)

noncomputable def K : Kernel (Config R.Q n) (Config R.Q n) :=
  (Classical.choose (CondUpdateKernel.proof n t w (by have := R.hn; omega : 0 < n) R.β R.Y)).map
    R.Q.restrict |>.comap R.g R.measurable_g

theorem K_apply (q : Config R.Q n) : R.K q = (R.μ q).map (R.e q) := by
  have h (η : Config (Site t w) n) := (Classical.choose_spec
    (CondUpdateKernel.proof n t w (by have := R.hn; omega : 0 < n) R.β R.Y)).2 η
  unfold K
  rw [Kernel.comap_apply, Kernel.map_apply _ R.Q.measurable_restrict, h, condUpdate,
    Measure.map_map R.Q.measurable_restrict (continuous_glue R.Y (R.g q)).measurable]
  rfl

theorem lintegral_fibre (f : Config R.Q n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, ∫⁻ r, f (R.e q r) ∂R.μ q ∂R.ν) = ∫⁻ q, f q ∂R.ν := by
  let M := condUpdate R.β R.Q R.η
  have hM : M = R.ν.map R.g := rfl
  have hG : ∀ q, R.Q.restrict (R.g q) = q := restrict_glue R.Q R.η
  have hinv := (CondTower.proof n t w (by have := R.hn; omega : 0 < n) R.β R.Y R.Q R.subset R.η).1
  obtain ⟨κ, _, hκ⟩ := CondUpdateKernel.proof n t w (by have := R.hn; omega : 0 < n) R.β R.Y
  have hb : M.bind (⇑κ) = M := by
    rw [show (⇑κ : Config (Site t w) n → Measure _) = condUpdate R.β R.Y from funext hκ]
    exact hinv
  let F := fun u : Config (Site t w) n => f (R.Q.restrict u)
  have hF : Measurable F := hf.comp R.Q.measurable_restrict
  have hfold (q : Config R.Q n) :
      (∫⁻ r, f (R.e q r) ∂R.μ q) = ∫⁻ u, F u ∂κ (R.g q) := by
    rw [hκ, condUpdate, lintegral_map hF (continuous_glue R.Y (R.g q)).measurable]
    rfl
  simp_rw [hfold]
  rw [← lintegral_map (hF.lintegral_kernel) R.measurable_g, ← hM,
    ← Measure.lintegral_bind κ.aemeasurable hF.aemeasurable, hb, hM,
    lintegral_map hF R.measurable_g]
  exact lintegral_congr fun q => congrArg f (hG q)

theorem K_invariant : R.K ∘ₘ R.ν = R.ν := by
  ext S hS
  have he := R.lintegral_fibre (S.indicator fun _ => (1 : ℝ≥0∞))
    (measurable_const.indicator hS)
  have h := Measure.lintegral_bind (m := R.ν)
    (f := S.indicator fun _ => (1 : ℝ≥0∞)) R.K.aemeasurable
    (measurable_const.indicator hS).aemeasurable
  simp_rw [R.K_apply, lintegral_map (measurable_const.indicator hS) (R.measurable_e _)] at h
  rw [he, lintegral_indicator hS, setLIntegral_const, one_mul] at h
  rw [lintegral_indicator hS, setLIntegral_const, one_mul] at h
  exact h

theorem ae_fibre {P : Config R.Q n → Prop} (h : ∀ᵐ q ∂R.ν, P q) :
    ∀ᵐ q ∂R.ν, ∀ᵐ r ∂R.μ q, P (R.e q r) := by
  have h' := Measure.ae_ae_of_ae_comp (R.K_invariant.symm ▸ h)
  filter_upwards [h'] with q hq
  rw [R.K_apply] at hq
  exact ae_of_ae_map (R.measurable_e q).aemeasurable hq

variable {𝕜 : Type} [RCLike 𝕜] {p : ℕ}

/-- Restriction of a representative to the child spins and labels. -/
@[expose] def restrictField (W : Config R.Q n → Idx R.Q n p → 𝕜)
    (q : Config R.Q n) (r : Config R.Y n) : Idx R.Y n p → 𝕜 :=
  W (R.e q r) ∘ idx R.s

theorem ae_memLp_fibre {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : Config R.Q n → E}
    (hf : Measurable f) (hfL : MemLp f 2 R.ν) :
    ∀ᵐ q ∂R.ν, MemLp (fun r => f (R.e q r)) 2 (R.μ q) := by
  have hfL' : MemLp f 2 (R.K ∘ₘ R.ν) := R.K_invariant.symm ▸ hfL
  have hm := ae_memLp_two_kernel R.K hf hfL'
  filter_upwards [hm] with q hq
  rw [R.K_apply] at hq
  exact hq.comp_of_map (R.measurable_e q).aemeasurable

theorem memLp_restrictArray {W : Config R.Q n → Idx R.Q n p → 𝕜}
    {V : FormSp 𝕜 R.ν p} (hV : IsClass V W) :
    MemLp (fun q => restrictArray R.s (arr (W q))) 2 R.ν := by
  change (V.val : Config R.Q n → Arr 𝕜 R.Q n p) =ᵐ[R.ν] (fun q => arr (W q)) at hV
  have hv : MemLp (V.val : Config R.Q n → Arr 𝕜 R.Q n p) 2 R.ν := Lp.memLp V.val
  have hL : MemLp (fun q => arr (W q)) 2 R.ν := (memLp_congr_ae hV).mp hv
  let L : Arr 𝕜 R.Q n p →L[𝕜] Arr 𝕜 R.Y n p := restrictArray R.s
  change MemLp (L ∘ (fun q => arr (W q))) 2 R.ν
  exact L.comp_memLp' hL

theorem ae_memLp_restrict {W : Config R.Q n → Idx R.Q n p → 𝕜}
    {V : FormSp 𝕜 R.ν p} (hW : Measurable W) (hV : IsClass V W) :
    ∀ᵐ q ∂R.ν, MemLp (fun r => arr (R.restrictField W q r)) 2 (R.μ q) := by
  let f : Config R.Q n → Arr 𝕜 R.Y n p := fun q => restrictArray R.s (arr (W q))
  have hf : Measurable f := (restrictArray R.s).continuous.measurable.comp
    (Bg.FibreFields.continuous_arr.measurable.comp hW)
  have hfL : MemLp f 2 R.ν := R.memLp_restrictArray hV
  filter_upwards [R.ae_memLp_fibre hf hfL] with q hq
  have he (r : Config R.Y n) : f (R.e q r) = arr (R.restrictField W q r) :=
    restrictArray_arr R.s _
  exact (memLp_congr_ae (.of_forall he)).mp hq

theorem ae_class_restrict {W : Config R.Q n → Idx R.Q n p → 𝕜}
    {V : FormSp 𝕜 R.ν p} (hW : Measurable W) (hV : IsClass V W) :
    ∀ᵐ q ∂R.ν, IsClass (cls (R.μ q) (R.restrictField W q)) (R.restrictField W q) := by
  have hform : ∀ᵐ q ∂R.ν, arr (W q) ∈ fibre 𝕜 q p := by
    filter_upwards [hV, V.property] with q he hq
    exact he ▸ hq
  filter_upwards [R.ae_memLp_restrict hW hV, R.ae_fibre hform] with q hq hq'
  refine (FieldClass.proof 𝕜 R.Y n p (R.μ q)).1 _ hq ?_
  filter_upwards [hq'] with r hr
  change arr (W (R.e q r) ∘ idx R.s) ∈ _
  rw [← restrictArray_arr]
  have hs : R.e q r ∘ R.s = r := funext (R.e_at q r)
  simpa only [hs] using restrictArray_mem_fibre R.s (R.e q r) (arr (W (R.e q r))) hr

theorem ae_limit_fibre {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (f : ℕ → Config R.Q n → E)
    (v : Config R.Q n → E) (hf : ∀ k, Measurable (f k)) (hv : Measurable v)
    (hfL : ∀ k, MemLp (f k) 2 R.ν) (hvL : MemLp v 2 R.ν)
    (hs : Summable fun k => ∫ q, ‖f k q - v q‖ ^ 2 ∂R.ν) :
    ∀ᵐ q ∂R.ν, Tendsto (fun k => eLpNorm (fun r => f k (R.e q r) - v (R.e q r))
      2 (R.μ q)) atTop (𝓝 0) := by
  have ht := ae_tendsto_eLpNorm_kernel_of_summable_sq R.K (fun k q => f k q - v q)
    (fun k => (hf k).sub hv) (fun k => R.K_invariant.symm ▸ (hfL k).sub hvL)
    (R.K_invariant.symm ▸ hs)
  filter_upwards [ht] with q hq
  refine hq.congr fun k => ?_
  rw [R.K_apply]
  exact eLpNorm_map_measure ((hf k).sub hv).aestronglyMeasurable
    (R.measurable_e q).aemeasurable

end Region
end SigmaModel.FormCalc.Restrict

