module

public import SigmaModel.Proofs.Cost.ExteriorTwo.FibreEnergy
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.ClassLimit
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.KernelLimits
public import SigmaModel.Proofs.FormCalc.Subdivision.Conditional

/-! Restriction of square integrable arrays to a subset of their labels (L4836–L4840). -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Topology

namespace SigmaModel.FormCalc.Restrict

variable {𝕜 : Type} [RCLike 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ] {n p : ℕ}

/-- The injection of component indices induced by an injection of sites. -/
@[expose] def idx (s : κ → ι) (I : Idx κ n p) : Idx ι n p := fun k => (s (I k).1, (I k).2)

omit [Fintype ι] [Fintype κ] in
theorem idx_injective {s : κ → ι} (hs : Function.Injective s) :
    Function.Injective (idx (n := n) (p := p) s) := by
  intro I J h
  funext k
  have hk := congrFun h k
  exact Prod.ext (hs (congrArg Prod.fst hk)) (congrArg (fun z : ι × Fin n => z.2) hk)

/-- Coordinate restriction of arrays, in the ordered-index normalization. -/
@[expose] noncomputable def restrictArray (s : κ → ι) : Arr 𝕜 ι n p →L[𝕜] Arr 𝕜 κ n p :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Idx κ n p => 𝕜)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => PiLp.proj 2 _ (idx s I))

@[simp] theorem restrictArray_apply (s : κ → ι) (v : Arr 𝕜 ι n p) (I : Idx κ n p) :
    restrictArray s v I = v (idx s I) := rfl

theorem norm_restrictArray_le {s : κ → ι} (hs : Function.Injective s) (v : Arr 𝕜 ι n p) :
    ‖restrictArray s v‖ ≤ ‖v‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [restrictArray_apply]
  exact Finset.sum_le_sum_of_injOn (idx s) (idx_injective hs).injOn
    (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

theorem restrictArray_arr (s : κ → ι) (W : Idx ι n p → 𝕜) :
    restrictArray s (arr W) = arr (W ∘ idx s) := by
  ext I
  rfl

theorem restrictArray_mem_fibre (s : κ → ι)
    (q : Config ι n) (v : Arr 𝕜 ι n p) (hv : v ∈ fibre 𝕜 q p) :
    restrictArray s v ∈ fibre 𝕜 (q ∘ s) p := by
  classical
  obtain ⟨ha, ht⟩ := hv
  refine ⟨fun I k l hkl => ?_, fun I k x => ?_⟩
  · simpa only [restrictArray_apply, show idx s (I ∘ Equiv.swap k l) =
      idx s I ∘ Equiv.swap k l from rfl] using ha (idx s I) k l hkl
  · have he (i : Fin n) : idx s (Function.update I k (x,i)) =
        Function.update (idx s I) k (s x,i) := by
      funext j
      by_cases hj : j = k <;> simp [idx, hj, Function.update_of_ne]
    simp only [restrictArray_apply, Function.comp_apply, he]
    exact ht (idx s I) k (s x)

theorem norm_class_lintegral {ν : Measure (Config ι n)} {V : FormSp 𝕜 ν p}
    {W : Config ι n → Idx ι n p → 𝕜} (h : IsClass V W) :
    ENNReal.ofReal (‖V‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖arr (W q)‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
  change ENNReal.ofReal ‖V.val‖ ^ 2 = _
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae h]
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num) (by norm_num) ((Lp.memLp V.val).aestronglyMeasurable.congr h),
    ← ENNReal.rpow_mul]
  norm_num

end SigmaModel.FormCalc.Restrict
