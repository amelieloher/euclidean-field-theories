module

public import SigmaModel.Proofs.FormCalc.Additive.Trial
public import SigmaModel.Proofs.Model.Response.ResponseDual

/-!
# Regional dual tests and their centered scalar residuals (L5635–L5644)
-/

public section

open MeasureTheory SigmaModel.Bg
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.FormCalc.Additive

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} (ν : Measure (Config ι n)) [IsFiniteMeasure ν]

private theorem cylinder_constant (c : ℂ) :
    ∃ p ∈ gradGraph ν, p.fst =ᵐ[ν] (fun _ => c) ∧ p.snd = 0 := by
  let F : LocalFun ι n := ⟨∅, fun _ => c, contDiff_const⟩
  let p := PointSlow.cylinderPair ν F
  refine ⟨p, PointSlow.cylinderPair_mem ν F, PointSlow.cylinderPair_val ν F, ?_⟩
  apply Lp.ext
  filter_upwards [PointSlow.cylinderPair_grad ν F,
    Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin n)) (p := 2) (μ := ν.prod Measure.count)]
    with q hq hz
  change p.snd q = (0 : FormL2 ν) q
  rw [hq]
  change (0 : FormL2 ν) q = 0 at hz
  rw [hz]
  exact PointSlow.grad_off F q.1 (by simp [F])

/-- The adjoint of a gradient has vanishing integral. -/
theorem adjoint_mean_zero (V : FormL2 ν) (f : FunL2 ν)
    (ha : GraphAdjoint (gradGraph ν) V f) :
    (∫ q, conj (f q) ∂ν) = 0 := by
  obtain ⟨p, hp, hc, hd⟩ := cylinder_constant ν 1
  have h := ha p hp
  rw [hd, inner_zero_right, L2.inner_def] at h
  calc
    _ = ∫ q, ⟪f q, p.fst q⟫_ℂ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hc] with q hq
      simp [hq, RCLike.inner_apply]
    _ = 0 := h

private theorem scalar_pairing (F : LocalFun ι n) (f : FunL2 ν) :
    ⟪f, (PointSlow.cylinderPair ν F).fst⟫_ℂ = ∫ q, conj (f q) * F.val q ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PointSlow.cylinderPair_val ν F] with q hq
  simp [hq, RCLike.inner_apply, mul_comm]

private theorem scalar_pairing_integrable (F : LocalFun ι n) (f : FunL2 ν) :
    Integrable (fun q => conj (f q) * F.val q) ν := by
  apply (L2.integrable_inner (𝕜 := ℂ) f (PointSlow.cylinderPair ν F).fst).congr
  filter_upwards [PointSlow.cylinderPair_val ν F] with q hq
  simp [hq, RCLike.inner_apply, mul_comm]

/-- Dual energy on one region, with an arbitrary trial and an exterior-dependent constant. -/
theorem local_dual_bound (Y X F : LocalFun ι n) (c : ℂ)
    (hXY : ∀ q, X.val q = Y.val q + c) (V : FormL2 ν) (f : FunL2 ν)
    (ha : GraphAdjoint (gradGraph ν) V f) :
    2 * (⟪(PointSlow.cylinderPair ν Y).snd, V⟫_ℂ).re - ‖V‖ ^ 2 ≤
      (∫ q, ∑ x, ‖F.grad q x‖ ^ 2 ∂ν) +
        2 * (∫ q, conj (f q) * (X.val q - F.val q) ∂ν).re := by
  have hY := congrArg Complex.re (ha _ (PointSlow.cylinderPair_mem ν Y))
  have hF := congrArg Complex.re (ha _ (PointSlow.cylinderPair_mem ν F))
  rw [scalar_pairing] at hY hF
  have hcenter := adjoint_mean_zero ν V f ha
  let oneFun : LocalFun ι n := ⟨∅, fun _ => 1, contDiff_const⟩
  have hconj : Integrable (fun q => conj (f q)) ν := by
    simpa [oneFun, LocalFun.val] using scalar_pairing_integrable ν oneFun f
  have hp : (∫ q, conj (f q) * (X.val q - F.val q) ∂ν) =
      (∫ q, conj (f q) * Y.val q ∂ν) -
        (∫ q, conj (f q) * F.val q ∂ν) := by
    simp_rw [hXY, mul_sub, mul_add]
    have hi : Integrable (fun q => conj (f q) * Y.val q + conj (f q) * c) ν :=
      (scalar_pairing_integrable ν Y f).add (hconj.mul_const c)
    rw [integral_sub hi (scalar_pairing_integrable ν F f),
      integral_add (scalar_pairing_integrable ν Y f) (hconj.mul_const c),
      integral_mul_const, hcenter, zero_mul, add_zero]
  have hsym : (⟪(PointSlow.cylinderPair ν Y).snd, V⟫_ℂ).re =
      (⟪V, (PointSlow.cylinderPair ν Y).snd⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [hp, Complex.sub_re, hsym]
  have hgrad := PointSlow.cylinderPair_energy ν F
  have hsum (q : Config ι n) :
      ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2 = ∑ x, ‖F.grad q x‖ ^ 2 := by
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      simp [PointSlow.grad_off F q hx]
  simp_rw [hsum] at hgrad
  rw [← hgrad]
  have hsq := sq_nonneg ‖V - (PointSlow.cylinderPair ν F).snd‖
  rw [norm_sub_sq (𝕜 := ℂ)] at hsq
  change 0 ≤ ‖V‖ ^ 2 - 2 * (⟪V, (PointSlow.cylinderPair ν F).snd⟫_ℂ).re +
    ‖(PointSlow.cylinderPair ν F).snd‖ ^ 2 at hsq
  linarith

end SigmaModel.FormCalc.Additive
