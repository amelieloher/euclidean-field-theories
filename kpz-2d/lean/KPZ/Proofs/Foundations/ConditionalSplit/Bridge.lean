module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.Bridge

/-! # Bridge integration at the two observed times

The cuts at (a) and (a') in Step 2 of the proof of Proposition 10.5 separate the retained weights.
The heat factor for the uncut bridge cancels against the densities at the cuts.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ConditionalSplitProof

open Measurability

private theorem cut_integral {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Plane) {F G : Path → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      (∫⁻ X, F (Path.clamp s r X) * (G (Path.clamp r t X) * f (X r)) ∂bridge s t x y) =
      ∫⁻ z, (ENNReal.ofReal (heatKernel (r - s) (z - x)) * ∫⁻ X, F X ∂bridge s r x z) *
        (ENNReal.ofReal (heatKernel (t - r) (y - z)) * ∫⁻ X, G X ∂bridge r t z y) * f z := by
  have hc (X : Path) : Path.clamp r t X r = X r := by
    change X (max r (min t r)) = _
    rw [min_eq_right hrt.le, max_self]
  have hs := bridgeSplit s r t hsr hrt x y F (fun X => G X * f (X r)) hF
    (hG.mul (hf.comp (ContinuousMap.measurable_eval r)))
  simp only [hc] at hs
  rw [hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have htest : (∫⁻ X, G X * f (X r) ∂bridge r t z y) =
      (∫⁻ X, G X ∂bridge r t z y) * f z := by
    rw [← lintegral_mul_const _ hG]
    exact lintegral_congr_ae ((KPZ.bridge_ae_left r t z y).mono fun X hX => congrArg (fun w => G
      X * f w) hX)
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
  have hl := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr hsr) (z - x)
  have hheat : ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      ENNReal.ofReal (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) /
        heatKernel (t - s) (y - x)) =
      ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        ENNReal.ofReal (heatKernel (t - r) (y - z)) := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hl.le]
    congr 1
    field_simp
  rw [htest, ← mul_assoc, hheat]
  ac_rfl

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

public theorem measurable_transition (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) (s t : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun q : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ I s t q.1.1 q.1.2 q.2) := by
  unfold transitionKernel
  refine (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul ?_
  have hw := (measurable_weight η hd hv hl hm (hI.inter measurableSet_Icc)
    ((Metric.isBounded_Icc s t).subset inter_subset_right)).ennreal_ofReal
  exact measurable_lintegral_bridge s t (hw.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The factorisation of a test at two cuts for an already separated path weight. -/
public theorem bridge_two_cut (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {s a r u : ℝ}
    (hsa : s < a) (har : a < r) (hru : r < u)
    {I₁ I₂ I₃ : Set ℝ} (hm₁ : MeasurableSet I₁) (hm₂ : MeasurableSet I₂)
    (hm₃ : MeasurableSet I₃) (h₁ : I₁ ⊆ Icc s a) (h₂ : I₂ ⊆ Icc a r)
    (h₃ : I₃ ⊆ Icc r u) (ω : Ω) (w y : Plane)
    {f g : Plane → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ENNReal.ofReal (heatKernel (u - s) (y - w)) *
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ I₁ X ω) *
        ENNReal.ofReal (weight η d v ξ I₂ X ω) *
        ENNReal.ofReal (weight η d v ξ I₃ X ω) * f (X a) * g (X r) ∂bridge s u w y) =
    ∫⁻ z, (∫⁻ x, transitionKernel η d v ξ I₁ s a w x ω *
        transitionKernel η d v ξ I₂ a r x z ω * f x) *
        transitionKernel η d v ξ I₃ r u z y ω * g z := by
  let W (I : Set ℝ) (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
  have hW {I : Set ℝ} {p q : ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc p q) :
      Measurable (W I) :=
    (measurable_weight_path η hd hv hl hm hI ((Metric.isBounded_Icc p q).subset hsub) ω).ennreal_ofReal
  have hcl {I : Set ℝ} {p q : ℝ} (hsub : I ⊆ Icc p q) (X : Path) :
      W I (Path.clamp p q X) = W I X :=
    congrArg ENNReal.ofReal (Additivity.weight_clamp η hsub X ω)
  let F (X : Path) := W I₁ X * W I₂ X * f (X a)
  have hF : Measurable F := ((hW hm₁ h₁).mul (hW hm₂ h₂)).mul
    (hf.comp (ContinuousMap.measurable_eval a))
  have hs := cut_integral (hsa.trans har) hru w y hF (hW hm₃ h₃) hg
  have ht (z : Plane) := cut_integral hsa har w z (hW hm₁ h₁) (hW hm₂ h₂) hf
  have h₁' : I₁ ⊆ Icc s r := h₁.trans (Icc_subset_Icc le_rfl har.le)
  have h₂' : I₂ ⊆ Icc s r := h₂.trans (Icc_subset_Icc hsa.le le_rfl)
  simp only [F, hcl h₁', hcl h₂', hcl h₃, KPZ.clamp_eval_inside hsa.le har.le] at hs
  simp only [hcl h₁, hcl h₂] at ht
  change _ * (∫⁻ X, W I₁ X * W I₂ X * W I₃ X * f (X a) * g (X r) ∂bridge s u w y) = _
  rw [lintegral_congr (fun X => show
    W I₁ X * W I₂ X * W I₃ X * f (X a) * g (X r) =
      W I₁ X * W I₂ X * f (X a) * (W I₃ X * g (X r)) by ac_rfl), hs]
  simp only [transitionKernel, inter_eq_left.mpr h₁, inter_eq_left.mpr h₂, inter_eq_left.mpr h₃]
  apply lintegral_congr
  intro z
  rw [← ht z]
  congr 2
  exact congrArg (_ * ·) (lintegral_congr fun X => mul_assoc (W I₁ X) (W I₂ X) (f (X a)))

/-- The three disjoint retained intervals contribute a product of weights. -/
public theorem weight_three_ae {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s u : ℝ} (hsu : s < u) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {I₁ I₂ I₃ : Set ℝ} (hm₁ : MeasurableSet I₁) (hm₂ : MeasurableSet I₂)
    (hm₃ : MeasurableSet I₃) (hb₁ : volume I₁ < ⊤) (hb₂ : volume I₂ < ⊤)
    (hb₃ : volume I₃ < ⊤) (hd₁₂ : Disjoint I₁ I₂) (hd₁₂₃ : Disjoint (I₁ ∪ I₂) I₃) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, ∀ᵐ X ∂bridge s u z.1 z.2,
      ENNReal.ofReal (weight η d v ξ (I₁ ∪ I₂ ∪ I₃) X ω) =
        ENNReal.ofReal (weight η d v ξ I₁ X ω) *
        ENNReal.ofReal (weight η d v ξ I₂ X ω) *
        ENNReal.ofReal (weight η d v ξ I₃ X ω) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hb₁₂ := (measure_union_le I₁ I₂).trans_lt (ENNReal.add_lt_top.2 ⟨hb₁, hb₂⟩)
  filter_upwards [
    additivityAlongBridges η d v l hd hv hl Ω P ξ hξ I₁ I₂ hm₁ hm₂ hb₁ hb₂ hd₁₂
      s u hsu ν inferInstance,
    additivityAlongBridges η d v l hd hv hl Ω P ξ hξ (I₁ ∪ I₂) I₃
      (hm₁.union hm₂) hm₃ hb₁₂ hb₃ hd₁₂₃ s u hsu ν inferInstance] with ω hω hω'
  filter_upwards [hω, hω'] with z hz hz'
  filter_upwards [hz, hz'] with X hX hX'
  unfold weight
  rw [hX', hX, measure_union hd₁₂₃ hm₃, measure_union hd₁₂ hm₂,
    ENNReal.toReal_add (ENNReal.add_lt_top.2 ⟨hb₁, hb₂⟩).ne hb₃.ne, ENNReal.toReal_add hb₁.ne hb₂.ne]
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

end KPZ.Foundations.ConditionalSplitProof
