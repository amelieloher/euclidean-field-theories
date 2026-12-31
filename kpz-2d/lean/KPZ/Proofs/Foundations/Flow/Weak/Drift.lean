module

public import KPZ.Defs.Flow
import KPZ.Proofs.Foundations.Noise.Limit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Measurable spatial drift

On smooth heights the drift is the expression in Section 2.
First derivatives are Borel on the height-position space. Difference quotients
of the first derivatives give a measurable representative of the Laplacian.
-/

open Filter MeasureTheory InnerProductSpace Laplacian
open scoped ENNReal Topology ContDiff

namespace KPZ.Foundations

private noncomputable def planarBasis : OrthonormalBasis (Fin 2) ℝ Plane :=
  EuclideanSpace.basisFun (Fin 2) ℝ

/-- Borel measurability of the spatial derivative on height-position pairs. -/
public theorem flowWeak_measurable_fderiv :
    Measurable (fun p : Height × Plane => fderiv ℝ (p.1 : Plane → ℝ) p.2) :=
  measurable_fderiv_with_param ℝ continuous_eval

private noncomputable def laplacianApprox (n : ℕ) (e : Plane) (p : Height × Plane) : ℝ :=
  let u := ((n : ℝ) + 1)⁻¹
  (fderiv ℝ (p.1 : Plane → ℝ) (p.2 + u • e) e -
    fderiv ℝ (p.1 : Plane → ℝ) p.2 e) / u

private theorem measurable_laplacianApprox (n : ℕ) (e : Plane) :
    Measurable (laplacianApprox n e) := by
  let u := ((n : ℝ) + 1)⁻¹
  let step (p : Height × Plane) := (p.1, p.2 + u • e)
  have he := (ContinuousLinearMap.measurable_apply e).comp flowWeak_measurable_fderiv
  have hs : Measurable step := measurable_fst.prodMk (measurable_snd.add_const _)
  exact ((he.comp hs).sub he).div_const _

private theorem laplacianApprox_tendsto {h : Height} (hh : ContDiff ℝ 2 h) (x e : Plane) :
    Tendsto (fun n => laplacianApprox n e (h, x)) atTop
      (𝓝 (iteratedFDeriv ℝ 2 (h : Plane → ℝ) x ![e, e])) := by
  let L := ContinuousLinearMap.apply ℝ ℝ e
  have hd : Differentiable ℝ (fderiv ℝ (h : Plane → ℝ)) :=
    (hh.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have hf : HasFDerivAt (fun y : Plane => fderiv ℝ (h : Plane → ℝ) y e)
      (L.comp (fderiv ℝ (fderiv ℝ (h : Plane → ℝ)) x)) x :=
    L.hasFDerivAt.comp x (hd x).hasFDerivAt
  have hline : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hff : HasFDerivAt (fun y : Plane => fderiv ℝ (h : Plane → ℝ) y e)
      (L.comp (fderiv ℝ (fderiv ℝ (h : Plane → ℝ)) x)) (x + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using hf
  have ht := (hff.comp_hasDerivAt 0 hline).tendsto_slope_zero
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact inv_ne_zero (by positivity)
  have hlim := ht.comp hu
  rw [iteratedFDeriv_two_apply]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    L, laplacianApprox, zero_smul, add_zero, zero_add, smul_eq_mul, div_eq_inv_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hlim

/-- Measurable representative of the drift, read at twice continuously differentiable heights. -/
public noncomputable def flowWeakDrift (w : ℝ) (p : Height × Plane) : ℝ :=
  ((∑ i : Fin 2, Noise.sequenceLimit (fun n => laplacianApprox n (planarBasis i) p)) +
    ‖fderiv ℝ (p.1 : Plane → ℝ) p.2‖ ^ 2 - w) / 2

public theorem flowWeak_measurable_drift (w : ℝ) : Measurable (flowWeakDrift w) := by
  have hm := Finset.measurable_sum Finset.univ fun i _ =>
    Noise.measurable_sequenceLimit (fun n => measurable_laplacianApprox n (planarBasis i))
  unfold flowWeakDrift
  simpa only [Pi.add_apply] using
    ((hm.add (flowWeak_measurable_fderiv.norm.pow_const 2)).sub_const w).div_const 2

public theorem flowWeak_drift_eq {w : ℝ} {h : Height} (hh : ContDiff ℝ 2 h) (x : Plane) :
    flowWeakDrift w (h, x) = (Δ (h : Plane → ℝ) x + ‖fderiv ℝ h x‖ ^ 2 - w) / 2 := by
  unfold flowWeakDrift
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (h : Plane → ℝ) planarBasis]
  simp only [Noise.sequenceLimit_eq (laplacianApprox_tendsto hh x _)]

end KPZ.Foundations
