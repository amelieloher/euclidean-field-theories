module

public import SigmaModel.Proofs.Exp.WeightSplit.Gaussian
public import SigmaModel.Proofs.Exp.WeightSplit.Product

/-!
# Product integration for WeightSplit (L1485, L1505)

Two independent pairs of marginals give separate iterated integrals
of the corresponding measurable functions.
-/

public section

namespace SigmaModel.ExpWeightSplit

open MeasureTheory

/-- Products of two measurable functions integrate separately when the
pair of read variables has a product distribution. -/
theorem integral_split_of_map {Ω A B 𝕜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [RCLike 𝕜]
    (μ : Measure Ω) (μA : Measure A) (μB : Measure B) [SFinite μA] [SFinite μB]
    (p : Ω → A) (q : Ω → B) (hp : Measurable p) (hq : Measurable q)
    (hlaw : μ.map (fun x => (p x,q x)) = μA.prod μB)
    (f : A → 𝕜) (g : B → 𝕜) (hf : Measurable f) (hg : Measurable g) :
    (∫ x, f (p x) * g (q x) ∂μ) = (∫ a, f a ∂μA) * ∫ b, g b ∂μB := by
  have hfg : Measurable (fun z : A × B => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫ z : A × B, f z.1 * g z.2 ∂μ.map (fun x => (p x,q x)) := by
      rw [integral_map (hp.prodMk hq).aemeasurable hfg.aestronglyMeasurable]
    _ = _ := by rw [hlaw, integral_prod_mul]

/-- Two successive integrals split if both pairs of read variables have product laws. -/
theorem nested_integral_split {Ω A B Λ I J 𝕜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Λ] [MeasurableSpace I] [MeasurableSpace J] [RCLike 𝕜]
    (μ : Measure Ω) (μA : Measure A) (μB : Measure B) [SFinite μA] [SFinite μB]
    (ν : Measure Λ) (νI : Measure I) (νJ : Measure J) [SFinite νI] [SFinite νJ]
    (p : Ω → A) (q : Ω → B) (hp : Measurable p) (hq : Measurable q)
    (i : Λ → I) (j : Λ → J) (hi : Measurable i) (hj : Measurable j)
    (hμ : μ.map (fun x => (p x,q x)) = μA.prod μB)
    (hν : ν.map (fun z => (i z,j z)) = νI.prod νJ)
    (f : A × I → 𝕜) (g : B × J → 𝕜) (hf : Measurable f) (hg : Measurable g) :
    (∫ x, ∫ z, f (p x,i z) * g (q x,j z) ∂ν ∂μ) =
      (∫ a, ∫ w, f (a,w) ∂νI ∂μA) * ∫ b, ∫ w, g (b,w) ∂νJ ∂μB := by
  have hF : Measurable (fun a => ∫ w, f (a,w) ∂νI) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have hG : Measurable (fun b => ∫ w, g (b,w) ∂νJ) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ x, (∫ w, f (p x,w) ∂νI) * ∫ w, g (q x,w) ∂νJ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        integral_split_of_map ν νI νJ i j hi hj hν
          (fun w => f (p x,w)) (fun w => g (q x,w))
          (hf.comp (measurable_const.prodMk measurable_id))
          (hg.comp (measurable_const.prodMk measurable_id))
    _ = _ := integral_split_of_map μ μA μB p q hp hq hμ _ _ hF hG

end SigmaModel.ExpWeightSplit
