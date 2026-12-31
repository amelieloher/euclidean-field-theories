module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Field

/-! Proofs of `Bg.FibreMeasurable` (L4753, L4923–L4926) and
`Bg.FibreLabelsMeasurable` (L5410–L5414, L5739). -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {X : Type} [MeasurableSpace X] (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]

theorem measurable_sitePair_of_class (V : ∀ η, FormSp 𝕜 (κ η) (p + 1))
    (W : X × Config ι n → Idx ι n (p + 1) → 𝕜) (hW : Measurable W)
    (hV : ∀ η, IsClass (V η) (fun q => W (η, q))) (x y : ι) :
    Measurable fun η => sitePair (V η) x y := by
  classical
  have he : (fun η => sitePair (V η) x y) = fun η =>
      ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p,
        (starRingEnd 𝕜) (arr (W (η, q)) (Fin.cons (x, i) I)) *
          arr (W (η, q)) (Fin.cons (y, i) I) ∂κ η := by
    funext η
    unfold sitePair
    apply integral_congr_ae
    filter_upwards [hV η] with q hq
    change (V η).val q = arr (W (η, q)) at hq
    change (∑ i : Fin n, ∑ I : Idx ι n p,
      (starRingEnd 𝕜) ((V η).val q (Fin.cons (x, i) I)) *
        (V η).val q (Fin.cons (y, i) I)) = _
    rw [hq]
  rw [he]
  have ha (I : Idx ι n (p + 1)) : Measurable fun z => arr (W z) I :=
    (PiLp.continuous_apply 2 _ I).measurable.comp (continuous_arr.measurable.comp hW)
  have hj : Measurable fun z : X × Config ι n => ∑ i : Fin n, ∑ I : Idx ι n p,
      (starRingEnd 𝕜) (arr (W z) (Fin.cons (x, i) I)) *
        arr (W z) (Fin.cons (y, i) I) := by
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun I _ =>
      ((RCLike.continuous_conj.measurable.comp (ha (Fin.cons (x, i) I)))).mul
        (ha (Fin.cons (y, i) I))
  exact (hj.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem measurable_siteEnergy_of_class (V : ∀ η, FormSp 𝕜 (κ η) (p + 1))
    (W : X × Config ι n → Idx ι n (p + 1) → 𝕜) (hW : Measurable W)
    (hV : ∀ η, IsClass (V η) (fun q => W (η, q))) (x : ι) :
    Measurable fun η => siteEnergy (V η) x := by
  classical
  have he : (fun η => siteEnergy (V η) x) = fun η =>
      ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p,
        ‖arr (W (η, q)) (Fin.cons (x, i) I)‖ ^ 2 ∂κ η := by
    funext η
    unfold siteEnergy
    apply integral_congr_ae
    filter_upwards [hV η] with q hq
    change (V η).val q = arr (W (η, q)) at hq
    change (∑ i : Fin n, ∑ I : Idx ι n p, ‖(V η).val q (Fin.cons (x, i) I)‖ ^ 2) = _
    rw [hq]
  rw [he]
  have ha (I : Idx ι n (p + 1)) : Measurable fun z => arr (W z) I :=
    (PiLp.continuous_apply 2 _ I).measurable.comp (continuous_arr.measurable.comp hW)
  have hj : Measurable fun z : X × Config ι n => ∑ i : Fin n, ∑ I : Idx ι n p,
      ‖arr (W z) (Fin.cons (x, i) I)‖ ^ 2 :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun I _ =>
      (ha (Fin.cons (x, i) I)).norm.pow_const 2
  exact (hj.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end SigmaModel.Bg.FibreFields

namespace SigmaModel.Bg

open FormCalc FibreFields

theorem FibreMeasurable.proof : FibreMeasurable.Stmt := by
  intro 𝕜 _ ι _ n p X _ κ _ hκ w W hW P
  obtain ⟨Y, T, hY, hT, hc⟩ := exists_joint_representatives κ hκ w W hW
  have h₁ := measurable_norm_of_class κ (fun η => (P η).fst) Y hY (fun η => (hc η).1)
  have h₂ := measurable_norm_of_class κ (fun η => (P η).snd) T hT (fun η => (hc η).2)
  have hn : (fun η => ‖P η‖) = fun η => Real.sqrt (‖(P η).fst‖ ^ 2 + ‖(P η).snd‖ ^ 2) := by
    funext η
    rw [← WithLp.prod_norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, h₁, ?_, ?_⟩
  · rw [hn]
    exact Real.continuous_sqrt.measurable.comp ((h₁.pow_const 2).add (h₂.pow_const 2))
  · intro W' hW'
    exact measurable_inner_cls_of_class κ W' Y hW' hY _ (fun η => (hc η).1)
  · intro W' hW'
    exact measurable_inner_cls_of_class κ W' T hW' hT _ (fun η => (hc η).2)

theorem FibreLabelsMeasurable.proof : FibreLabelsMeasurable.Stmt := by
  intro 𝕜 _ ι _ n p X _ κ _ hκ w W hW P x y
  obtain ⟨Y, T, hY, hT, hc⟩ := exists_joint_representatives κ hκ w W hW
  exact ⟨measurable_sitePair_of_class κ (fun η => (P η).fst) Y hY (fun η => (hc η).1) x y,
    measurable_sitePair_of_class κ (fun η => (P η).snd) T hT (fun η => (hc η).2) x y,
    measurable_siteEnergy_of_class κ (fun η => (P η).fst) Y hY (fun η => (hc η).1) x,
    measurable_siteEnergy_of_class κ (fun η => (P η).snd) T hT (fun η => (hc η).2) x⟩

end SigmaModel.Bg
