module

import KPZ.Proofs.Common.HeatAverages
import KPZ.Proofs.Sec05.Contacts.GaussianBarrier
public import KPZ.Statements.Sec05.Background
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The forward equation for the lifted kernel

Multiply the bridge-ratio equation by the free Gaussian kernel. The cross
term from the Laplacian cancels the bridge-ratio drift. This is the planar
equation used in Step 2 of the proof of Proposition 5.13, before summing the lifts.
-/

open Filter InnerProductSpace Laplacian
open scoped ENNReal RealInnerProductSpace Topology

namespace KPZ.ContactSquare

private theorem heat_space (t : ℝ) (x v : Plane) :
    fderiv ℝ (heatKernel t) x v = -(⟪x, v⟫ / t) * heatKernel t x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
    (-(2 * t)⁻¹)).exp.const_mul (2 * Real.pi * t)⁻¹)
  have he : (fun y : Plane => (2 * Real.pi * t)⁻¹ * Real.exp (-(2 * t)⁻¹ * ‖y‖ ^ 2)) =
      heatKernel t := by
    funext y
    unfold heatKernel
    congr 2
    ring
  rw [he] at h
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul,
    two_smul, add_apply, heatKernel]
  by_cases ht : t = 0
  · simp [ht]
  change _ = -(⟪x, v⟫ / t) * _
  have heval : (innerSL ℝ x) v = ⟪x, v⟫ := rfl
  rw [heval]
  field_simp
  ring

private theorem second_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hfd (differentiableAt_const v)]
  simp

private theorem second_mul {f g : Plane → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x e : Plane) :
    iteratedFDeriv ℝ 2 (fun z => f z * g z) x ![e, e] =
      iteratedFDeriv ℝ 2 f x ![e, e] * g x +
      2 * fderiv ℝ f x e * fderiv ℝ g x e +
      f x * iteratedFDeriv ℝ 2 g x ![e, e] := by
  let df := fun z => fderiv ℝ f z e
  let dg := fun z => fderiv ℝ g z e
  have hf₁ := hf.differentiable (by norm_num)
  have hg₁ := hg.differentiable (by norm_num)
  have hdf : Differentiable ℝ df := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)).clm_apply (differentiable_const e)
  have hdg : Differentiable ℝ dg := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)).clm_apply (differentiable_const e)
  have hh (z : Plane) : fderiv ℝ (fun y => f y * g y) z e = df z * g z + f z * dg z := by
    change (fderiv ℝ (f * g) z) e = _
    rw [((hf₁ z).hasFDerivAt.mul (hg₁ z).hasFDerivAt).fderiv]
    simp only [df, dg, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [second_apply (hf.mul hg).contDiffAt, second_apply hf.contDiffAt, second_apply hg.contDiffAt]
  simp_rw [hh]
  change (fderiv ℝ (df * g + f * dg) x) e = _
  rw [(((hdf x).hasFDerivAt.mul (hg₁ x).hasFDerivAt).add
      ((hf₁ x).hasFDerivAt.mul (hdg x).hasFDerivAt)).fderiv]
  simp only [df, dg, add_apply, smul_apply, smul_eq_mul]
  ring

private noncomputable def gaussian {n : ℕ} (x : Fin n → Plane) (t : ℝ)
    (y : Fin n → Plane) : ℝ := ∏ i, heatKernel t (y i - x i)

private theorem gaussian_smooth {n : ℕ} (x : Fin n → Plane) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussian x t) :=
  contDiff_prod fun i _ =>
    (KPZ.contDiff_heatKernel t).comp ((contDiff_apply ℝ _ i).sub contDiff_const)

private theorem gaussian_slice {n : ℕ} (x y : Fin n → Plane) (t : ℝ) (i : Fin n)
    (z : Plane) :
    gaussian x t (Function.update y i z) =
      (∏ j ∈ Finset.univ.erase i, heatKernel t (y j - x j)) * heatKernel t (z - x i) := by
  unfold gaussian
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem laplacian_shift (f : Plane → ℝ) (a z : Plane) :
    Δ (fun p => f (p - a)) z = Δ f (z - a) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]

private theorem gaussian_slice_laplacian {n : ℕ} (x y : Fin n → Plane) (t : ℝ) (i : Fin n) :
    Δ (fun z => gaussian x t (Function.update y i z)) (y i) =
      (∏ j ∈ Finset.univ.erase i, heatKernel t (y j - x j)) * Δ (heatKernel t) (y i - x i) := by
  simp_rw [gaussian_slice]
  let c := ∏ j ∈ Finset.univ.erase i, heatKernel t (y j - x j)
  let f := fun z : Plane => heatKernel t (z - x i)
  have hc : ContDiff ℝ 2 f := ((KPZ.contDiff_heatKernel t).of_le (by simp)).comp
    (contDiff_id.sub contDiff_const)
  change Δ (c • f) (y i) = _
  rw [laplacian_smul c hc.contDiffAt]
  change c * Δ (fun z => heatKernel t (z - x i)) (y i) = _
  rw [laplacian_shift]

private theorem gaussian_time {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → Plane) :
    HasDerivAt (fun u => gaussian x u y)
      ((∑ i, Δ (fun z => gaussian x t (Function.update y i z)) (y i)) / 2) t := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ =>
    KPZ.Contacts.contact_heat_hasDerivAt ht (y i - x i)
  simp_rw [gaussian_slice_laplacian, Finset.sum_div, mul_div_assoc]
  exact h

private theorem gaussian_slice_space {n : ℕ} (x y : Fin n → Plane) (t : ℝ) (i : Fin n)
    (e : Plane) :
    fderiv ℝ (fun z => gaussian x t (Function.update y i z)) (y i) e =
      -(⟪y i - x i, e⟫ / t) * gaussian x t y := by
  simp_rw [gaussian_slice]
  have h := ((((KPZ.contDiff_heatKernel t).differentiable (by simp) (y i - x i)).hasFDerivAt).comp
    (y i) ((hasFDerivAt_id (y i)).sub_const (x i))).const_mul
      (∏ j ∈ Finset.univ.erase i, heatKernel t (y j - x j))
  have hh := h.fderiv
  simp only [Function.comp_apply, id_eq] at hh
  rw [hh]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    heat_space]
  rw [show gaussian x t y =
    (∏ j ∈ Finset.univ.erase i, heatKernel t (y j - x j)) * heatKernel t (y i - x i) from
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm]
  ring

private theorem fderiv_slice {n : ℕ} {f : (Fin n → Plane) → ℝ} {y : Fin n → Plane}
    (hf : DifferentiableAt ℝ f y) (i : Fin n) (e : Plane) :
    fderiv ℝ (fun z => f (Function.update y i z)) (y i) e = fderiv ℝ f y (Pi.single i e) := by
  have he : Function.update y i (y i) = y := Function.update_eq_self _ _
  have hh := (he.symm ▸ hf.hasFDerivAt).comp (y i) (hasFDerivAt_update y (y i))
  have hh' := hh.fderiv
  simp only [Function.comp_def, he] at hh'
  rw [hh', ContinuousLinearMap.comp_apply]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

private theorem gaussian_slice_product {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : Fin n → Plane) (t : ℝ) (i : Fin n) :
    Δ (fun z => gaussian x t (Function.update y i z) * f (Function.update y i z)) (y i) =
      Δ (fun z => gaussian x t (Function.update y i z)) (y i) * f y +
      gaussian x t y * Δ (fun z => f (Function.update y i z)) (y i) -
      2 * t⁻¹ * gaussian x t y * fderiv ℝ f y (Pi.single i (y i - x i)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hc : ContDiff ℝ 2 (Function.update y i) := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_id
    · simp only [Function.update_of_ne hj]
      exact contDiff_const
  have hG : ContDiff ℝ 2 (fun z => gaussian x t (Function.update y i z)) :=
    ((gaussian_smooth x t).of_le (by simp)).comp hc
  have hF : ContDiff ℝ 2 (fun z => f (Function.update y i z)) := hf.comp hc
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, second_mul hG hF]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Function.update_eq_self]
  let L : Plane →L[ℝ] (Fin n → Plane) :=
    ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i
  have hs : (∑ j, ⟪y i - x i, b j⟫ • L (b j)) = L (y i - x i) := by
    have hh := congrArg L (b.sum_repr' (y i - x i))
    simpa only [map_sum, map_smul, real_inner_comm (y i - x i)] using hh
  have hcross :
      (∑ j, 2 * fderiv ℝ (fun z => gaussian x t (Function.update y i z)) (y i) (b j) *
        fderiv ℝ (fun z => f (Function.update y i z)) (y i) (b j)) =
        -(2 * t⁻¹ * gaussian x t y * fderiv ℝ f y (Pi.single i (y i - x i))) := by
    simp_rw [gaussian_slice_space, fderiv_slice (hf.differentiable (by norm_num) y)]
    change _ = -(2 * t⁻¹ * gaussian x t y * fderiv ℝ f y (L (y i - x i)))
    rw [← hs, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
    simp only [L, ContinuousLinearMap.single_apply]
    ring
  -- Keep each pure second derivative grouped while collecting the cross term.
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hcross]
  ring

private theorem sum_single_positions {n : ℕ} (y : Fin n → Plane) :
    (∑ i, Pi.single i (y i)) = y := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    exact Pi.single_eq_of_ne h.symm _
  · simp

private theorem gaussian_ratio_equation {n : ℕ} {V : (Fin n → Plane) → ℝ}
    {κ : ℝ → (Fin n → Plane) → (Fin n → Plane) → ℝ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → Plane) (hκ : ContDiff ℝ 2 (κ t x))
    (hder : HasDerivAt (fun u => κ u x y)
      ((∑ i, Δ (fun z : Plane => κ t x (Function.update y i z)) (y i)) / 2 -
        t⁻¹ * fderiv ℝ (κ t x) y (y - x) + V y * κ t x y) t) :
    HasDerivAt (fun u => gaussian x u y * κ u x y)
      ((∑ i, Δ (fun z : Plane =>
        gaussian x t (Function.update y i z) * κ t x (Function.update y i z)) (y i)) / 2 +
        V y * (gaussian x t y * κ t x y)) t := by
  have h := (gaussian_time ht x y).fun_mul hder
  simp_rw [gaussian_slice_product hκ, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    sum_single_positions]
  change HasDerivAt _ (_ / 2 + V y * (gaussian x t y * κ t x y)) t
  convert h using 1
  simp only [Pi.sub_def]
  ring

/-- The nonnegative planar FK density is jointly continuous for positive times,
smooth in its terminal point, and satisfies the forward heat equation. -/
public theorem forward_kernel_of (hFK : Foundations.FeynmanKacRegularity.Stmt)
    {n : ℕ} (V : (Fin n → Plane) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hB : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j V x‖ ≤ C) :
    let K := fun (t : ℝ) (x y : Fin n → Plane) => (feynmanKacKernel V 0 t x y).toReal
    ContinuousOn (fun p : ℝ × (Fin n → Plane) × (Fin n → Plane) =>
      K p.1 p.2.1 p.2.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
    ∀ t, 0 < t → ∀ x y, feynmanKacKernel V 0 t x y < ⊤ ∧
      ContDiff ℝ (⊤ : ℕ∞) (K t x) ∧ HasDerivAt (fun u => K u x y)
        ((∑ i, Δ (fun z : Plane => K t x (Function.update y i z)) (y i)) / 2 +
          V y * K t x y) t := by
  obtain ⟨κ, hκ, _, hc, hspace, _, htime⟩ := hFK n V hV hB
  have hge (t : ℝ) (ht : 0 < t) (x y : Fin n → Plane) : 0 ≤ gaussian x t y :=
    Finset.prod_nonneg fun i _ => by unfold heatKernel; positivity
  intro K
  have he t (ht : 0 < t) x y : K t x y = gaussian x t y * κ t x y := by
    change (feynmanKacKernel V 0 t x y).toReal = _
    rw [(hκ t ht x y).2]
    exact ENNReal.toReal_ofReal (mul_nonneg (hge t ht x y) (hκ t ht x y).1)
  constructor
  · refine (ContinuousOn.mul ?_ (hc.mono (Set.prod_mono Set.Ioi_subset_Ici_self
      Set.Subset.rfl))).congr (fun p hp => he p.1 hp.1 p.2.1 p.2.2)
    apply continuousOn_finsetProd
    intro i _
    unfold heatKernel
    have ht (p : ℝ × (Fin n → Plane) × (Fin n → Plane))
        (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) : p.1 ≠ 0 := (show 0 < p.1 from hp.1).ne'
    have hden : Continuous (fun p : ℝ × (Fin n → Plane) × (Fin n → Plane) => 2 * Real.pi * p.1) :=
      continuous_const.mul continuous_fst
    refine (hden.continuousOn.inv₀ (fun p hp => mul_ne_zero (by positivity) (ht p hp))).mul ?_
    refine Real.continuous_exp.comp_continuousOn (?_ : ContinuousOn _ _)
    have hden' : Continuous (fun p : ℝ × (Fin n → Plane) × (Fin n → Plane) => 2 * p.1) :=
      continuous_const.mul continuous_fst
    apply ContinuousOn.div _ hden'.continuousOn (fun p hp => mul_ne_zero (by positivity) (ht p hp))
    exact (((continuous_apply i).comp continuous_snd.snd).sub
      ((continuous_apply i).comp continuous_snd.fst)).norm.pow 2 |>.neg |>.continuousOn
  · intro t ht x y
    refine ⟨(hκ t ht x y).2 ▸ ENNReal.ofReal_lt_top, ?_, ?_⟩
    · rw [funext (he t ht x)]
      exact (gaussian_smooth x t).mul (hspace t ht x)
    · simp_rw [he t ht x]
      apply (gaussian_ratio_equation ht x y ((hspace t ht x).of_le (by simp))
        (htime t ht x y)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact he u hu x y

end KPZ.ContactSquare
