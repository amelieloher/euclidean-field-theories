module

public import SigmaModel.Statements.Bg.Forms.Complex

/-!
# Classes of square-integrable fields

Proof of `Bg.FieldClass` for the component pairing and normalization at L217–L231.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

namespace FieldClass

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

private theorem class_of_memLp (W : Config ι n → Idx ι n p → 𝕜)
    (h : MemLp (fun q => arr (W q)) 2 ν)
    (hW : ∀ᵐ q ∂ν, arr (W q) ∈ fibre 𝕜 q p) : IsClass (cls ν W) W := by
  have hmem : h.toLp _ ∈ formSpace 𝕜 ν p := by
    change ∀ᵐ q ∂ν, h.toLp _ q ∈ fibre 𝕜 q p
    filter_upwards [h.coeFn_toLp, hW] with q he hq using he ▸ hq
  let V : FormSp 𝕜 ν p := ⟨h.toLp _, hmem⟩
  unfold cls
  rw [dite_eq_left h, show h.toLp _ = V.val from rfl,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact h.coeFn_toLp

private theorem pairing_arr (A B : Idx ι n p → 𝕜) :
    ⟪arr A, arr B⟫_𝕜 = (((p.factorial : ℝ)⁻¹ : ℝ) : 𝕜) *
      ∑ I, (starRingEnd 𝕜) (A I) * B I := by
  have hs : (Real.sqrt (p.factorial : ℝ))⁻¹ * (Real.sqrt (p.factorial : ℝ))⁻¹ =
      (p.factorial : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [arr, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  rw [← hs, RCLike.ofReal_mul]
  ring

private theorem class_pairing (V V' : FormSp 𝕜 ν p)
    (W W' : Config ι n → Idx ι n p → 𝕜) (h : IsClass V W) (h' : IsClass V' W') :
    Integrable (fun q => ∑ I, (starRingEnd 𝕜) (W q I) * W' q I) ν ∧
      ⟪V, V'⟫_𝕜 = (((p.factorial : ℝ)⁻¹ : ℝ) : 𝕜) *
        ∫ q, ∑ I, (starRingEnd 𝕜) (W q I) * W' q I ∂ν := by
  let c : 𝕜 := ((p.factorial : ℝ)⁻¹ : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p) : _)
  have he : (fun q => ⟪V.val q, V'.val q⟫_𝕜) =ᵐ[ν]
      fun q => c * ∑ I, (starRingEnd 𝕜) (W q I) * W' q I := by
    filter_upwards [h, h'] with q hq hq'
    rw [show V.val q = arr (W q) from hq, show V'.val q = arr (W' q) from hq']
    exact pairing_arr _ _
  refine ⟨?_, ?_⟩
  · apply ((L2.integrable_inner (𝕜 := 𝕜) V.val V'.val).const_mul c⁻¹).congr
    filter_upwards [he] with q hq
    change c⁻¹ * ⟪V.val q, V'.val q⟫_𝕜 = _
    rw [hq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · change ⟪V.val, V'.val⟫_𝕜 = _
    rw [L2.inner_def, integral_congr_ae he, integral_const_mul]

private theorem measurable_fibre_set (v : Config ι n → Arr 𝕜 ι n p) (hv : Measurable v) :
    MeasurableSet {q | v q ∈ fibre 𝕜 q p} := by
  classical
  have he (I : Idx ι n p) : Measurable fun q => v q I :=
    (PiLp.continuous_apply 2 _ I).measurable.comp hv
  change MeasurableSet {q |
    (∀ (I : Idx ι n p) (k l : Fin p), k ≠ l → v q (I ∘ Equiv.swap k l) = -v q I) ∧
    ∀ (I : Idx ι n p) (k : Fin p) (x : ι),
      ∑ i, (((q x : Amb n) i : ℝ) : 𝕜) * v q (Function.update I k (x, i)) = 0}
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet (Set.ofPred _)
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun I => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun l => MeasurableSet.iInter fun (_ : k ≠ l) => ?_
    exact measurableSet_eq_fun (he (I ∘ Equiv.swap k l)) (he I).neg
  · change MeasurableSet (Set.ofPred _)
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun I => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun x => measurableSet_eq_fun ?_ measurable_const
    refine Finset.measurable_sum _ fun i _ => ?_
    have hqi : Continuous fun q : Config ι n => (q x : Amb n) i :=
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp (continuous_apply x))
    exact (RCLike.continuous_ofReal.comp hqi).measurable.mul (he (Function.update I k (x, i)))

private theorem arr_component (v : Arr 𝕜 ι n p) : arr (component v) = v := by
  have h : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  apply PiLp.ext
  intro I
  simp only [arr, component, WithLp.ofLp_toLp, ← mul_assoc, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ h, RCLike.ofReal_one, one_mul]

private theorem class_representative (V : FormSp 𝕜 ν p) :
    ∃ W : Config ι n → Idx ι n p → 𝕜, Measurable W ∧
      (∀ q, arr (W q) ∈ fibre 𝕜 q p) ∧ IsClass V W := by
  let s : Set (Config ι n) := {q | V.val q ∈ fibre 𝕜 q p}
  have hV : Measurable (V.val : Config ι n → Arr 𝕜 ι n p) :=
    (Lp.stronglyMeasurable V.val).measurable
  have hs : MeasurableSet s := measurable_fibre_set _ hV
  let v : Config ι n → Arr 𝕜 ι n p := s.indicator V.val
  have hv : Measurable v := hV.indicator hs
  refine ⟨fun q => component (v q), Measurable.of_eval fun I => ?_, ?_, ?_⟩
  · exact measurable_const.mul ((PiLp.continuous_apply 2 _ I).measurable.comp hv)
  · intro q
    rw [arr_component]
    by_cases hq : q ∈ s
    · simpa only [v, Set.indicator_of_mem hq] using
        (show V.val q ∈ fibre 𝕜 q p from hq)
    · rw [show v q = 0 from Set.indicator_of_notMem hq _]
      exact Submodule.zero_mem _
  · filter_upwards [V.property] with q hq
    change V.val q = arr (component (v q))
    have hqs : q ∈ s := hq
    rw [arr_component, show v q = V.val q from Set.indicator_of_mem hqs _]

theorem proof : FieldClass.Stmt := by
  intro 𝕜 _ ι _ n p ν
  exact ⟨class_of_memLp, class_pairing, class_representative⟩

end FieldClass
end SigmaModel.Bg
