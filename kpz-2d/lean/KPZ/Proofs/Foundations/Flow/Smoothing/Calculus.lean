module

public import KPZ.Defs.Heights
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import KPZ.Proofs.Foundations.Flow.Smoothing.Bounds
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import KPZ.Proofs.Common.Cell

/-!
# Differentiating the Cole–Hopf integral

Differentiate the kernel under the compact-cell integral, normalize by the initial mass,
and estimate the derivatives of the logarithm on the resulting positive range.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Nat

namespace KPZ.Foundations.Smoothing

private theorem taylor_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {F : Plane → Plane → ℝ} {p : Plane → Plane → (m : ℕ) → Plane [×m]→L[ℝ] ℝ}
    (ht : ∀ x, HasFTaylorSeriesUpTo (⊤ : ℕ∞) (F x) (p x))
    (hc : ∀ m : ℕ, Continuous (fun z : Plane × Plane => p z.2 z.1 m)) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun y => ∫ x in cell l, F x y)
      (fun y m => ∫ x in cell l, p x y m) := by
  let μ : Measure Plane := volume.restrict (cell l)
  have hc' (m : ℕ) (y : Plane) : Continuous (fun x => p x y m) :=
    (hc m).comp (continuous_const.prodMk continuous_id)
  have hi (m : ℕ) (y : Plane) : Integrable (fun x => p x y m) μ :=
    integrable_on_cell hl hlt (hc' m y)
  constructor
  · intro y
    let L := (continuousMultilinearCurryFin0 ℝ Plane ℝ).toLinearIsometry
    change L (∫ x, p x y 0 ∂μ) = _
    rw [← L.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun x => (ht x).zero_eq y)
  · intro m hm y
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Plane) ℝ
    have hk := (isCompact_closedBall y (1 : ℝ)).prod (isCompact_closedBall (0 : Plane) l.toReal)
    obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hc (m + 1)).continuousOn
    let L' : (Plane [×(m + 1)]→L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] (Plane [×m]→L[ℝ] ℝ)) :=
      L.toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivAt (fun z => ∫ x, p x z m ∂μ) (L' (∫ x, p x y (m + 1) ∂μ)) y
    have hcomm : (∫ x, L' (p x y (m + 1)) ∂μ) = L' (∫ x, p x y (m + 1) ∂μ) :=
      ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (Fₗ := Plane →L[ℝ] (Plane [×m]→L[ℝ] ℝ)) L' (hi (m + 1) y)
    have hm' : AEStronglyMeasurable (fun x => L' (p x y (m + 1))) μ :=
      L'.continuous.comp_aestronglyMeasurable (hi (m + 1) y).aestronglyMeasurable
    rw [← hcomm]
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball y 1) (bound := fun _ => C) (Metric.ball_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun z => (hc' m z).aestronglyMeasurable) (hi m y)
      hm'
    · refine (ae_restrict_iff' (KPZ.Maps.measurableSet_cell l)).2 (ae_of_all _ fun x hx z hz => ?_)
      change ‖L (p x z (m + 1))‖ ≤ C
      rw [L.norm_map]
      exact hC (z, x) ⟨Metric.ball_subset_closedBall hz, KPZ.cell_subset_ball hl hlt hx⟩
    · exact integrable_on_cell hl hlt continuous_const
    · exact ae_of_all _ fun x z _ => (ht x).fderiv m hm z
  · intro m _
    have hμ : μ.restrict (Metric.closedBall (0 : Plane) l.toReal) = μ := by
      exact (Measure.restrict_restrict measurableSet_closedBall).trans
        (congrArg (volume.restrict) (inter_eq_right.mpr (KPZ.cell_subset_ball hl hlt)))
    simpa only [hμ] using continuous_parametric_integral_of_continuous
      (μ := μ) (hc m) (isCompact_closedBall (0 : Plane) l.toReal)

private theorem fiber_deriv {K : Plane × Plane → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    (x y : Plane) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y' => K (x, y')) y =
      (iteratedFDeriv ℝ m K (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Plane Plane) := by
  let e := ContinuousLinearMap.inr ℝ Plane Plane
  let G := fun z : Plane × Plane => K ((x, 0) + z)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hK.comp (contDiff_const.add contDiff_id)
  have he : (fun y' => K (x, y')) = G ∘ e := by
    funext y'
    simp [G, e]
  rw [he, e.iteratedFDeriv_comp_right hG y (by exact_mod_cast le_top)]
  rw [show G = fun z => K ((x, 0) + z) by rfl, iteratedFDeriv_comp_add_left]
  simp [e]

private theorem weighted_kernel_integral {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {K : Plane × Plane → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    {w : Plane → ℝ} (hw : Continuous w) (hwn : ∀ x, 0 ≤ w x)
    {B : ℝ} {j : ℕ} (hjet : ∀ z, ∀ i ≤ j, ‖iteratedFDeriv ℝ i K z‖ ≤ B) :
    let U := fun y => ∫ x in cell l, w x * K (x, y)
    ContDiff ℝ (⊤ : ℕ∞) U ∧
      ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ i U y‖ ≤ B * ∫ x in cell l, w x := by
  let F (x y : Plane) := w x * K (x, y)
  let p (x y : Plane) (m : ℕ) := iteratedFDeriv ℝ m (F x) y
  have hF (x : Plane) : ContDiff ℝ (⊤ : ℕ∞) (F x) :=
    contDiff_const.mul (hK.comp (contDiff_const.prodMk contDiff_id))
  have hp (m : ℕ) (x y : Plane) :
      p x y m = w x • (iteratedFDeriv ℝ m K (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Plane Plane) := by
    change iteratedFDeriv ℝ m (fun y' => w x • K (x, y')) y = _
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Plane => K (x, y')) :=
      hK.comp (contDiff_const.prodMk contDiff_id)
    have h : ContDiff ℝ m (fun y' : Plane => K (x, y')) := hs.of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' h.contDiffAt, fiber_deriv hK]
  have hcont (m : ℕ) : Continuous (fun z : Plane × Plane => p z.2 z.1 m) := by
    simp_rw [hp]
    exact (hw.comp continuous_snd).smul
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (F := ℝ) (fun _ : Fin m => ContinuousLinearMap.inr ℝ Plane Plane)).continuous.comp
        ((hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_snd.prodMk continuous_fst)))
  have ht := taylor_integral hl hlt
    (fun x => (contDiff_iff_ftaylorSeries.1 (hF x))) hcont
  refine ⟨ht.contDiff, fun i hij y => ?_⟩
  rw [← ht.eq_iteratedFDeriv (by exact_mod_cast le_top) y]
  refine (norm_integral_le_of_norm_le
    ((integrable_on_cell hl hlt hw).const_mul B) (ae_of_all _ fun x => ?_)).trans_eq ?_
  · change ‖p x y i‖ ≤ B * w x
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hwn x), mul_comm B]
    apply mul_le_mul_of_nonneg_left _ (hwn x)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ Plane Plane‖) ≤ 1 := by
      simpa using pow_le_one₀ (norm_nonneg (ContinuousLinearMap.inr ℝ Plane Plane))
        (ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane) (n := i)
    exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hjet _ i hij)
  · exact integral_const_mul B w

private theorem log_deriv_bound {B z : ℝ} (hB : 1 ≤ B) (hlo : B⁻¹ ≤ z) (hhi : z ≤ B)
    {i j : ℕ} (hij : i ≤ j) :
    ‖iteratedFDeriv ℝ i Real.log z‖ ≤ (j ! : ℝ) * B ^ (j + 1) := by
  have hBp := zero_lt_one.trans_le hB
  have hz := (inv_pos.mpr hBp).trans_le hlo
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hfac (k : ℕ) (hk : k ≤ j) : (k ! : ℝ) ≤ (j ! : ℝ) := by
    exact_mod_cast Nat.factorial_le hk
  have hfac₁ : 1 ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
  cases i with
  | zero =>
    rw [iteratedDeriv_zero]
    have h₁ := Real.log_le_log (inv_pos.mpr hBp) hlo
    rw [Real.log_inv] at h₁
    have h₂ := Real.log_le_log hz hhi
    calc
      _ ≤ Real.log B := abs_le.mpr ⟨h₁, h₂⟩
      _ ≤ B := (Real.log_le_sub_one_of_pos hBp).trans (sub_le_self _ zero_le_one)
      _ ≤ B ^ (j + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ j + 1 by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hfac₁
  | succ k =>
    have he := iteratedDerivWithin_one_div k isOpen_univ (mem_univ z)
    rw [iteratedDerivWithin_univ] at he
    rw [iteratedDeriv_succ', Real.deriv_log', show (Inv.inv : ℝ → ℝ) = fun v => 1 / v by
      funext v; exact (one_div v).symm, he]
    dsimp only
    rw [show (-1 - (k : ℤ)) = -(↑(k + 1) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (by positivity : 0 ≤ (k ! : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (z⁻¹) ^ (k + 1))]
    have hzinv : z⁻¹ ≤ B := by
      rw [← inv_inv B]
      exact inv_anti₀ (inv_pos.mpr hBp) hlo
    exact mul_le_mul (hfac k (by omega))
      ((pow_le_pow_left₀ (inv_nonneg.mpr hz.le) hzinv _).trans
        (pow_le_pow_right₀ hB (by omega))) (by positivity) (by positivity)

/-- The normalized Cole–Hopf integral has uniformly bounded logarithmic derivatives. -/
theorem kernel_height_smooth {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {K : Plane × Plane → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    {B : ℝ} (hB : 1 ≤ B) (hlo : ∀ z, B⁻¹ ≤ K z)
    {j : ℕ} (hjet : ∀ z, ∀ i ≤ j, ‖iteratedFDeriv ℝ i K z‖ ≤ B)
    {h H : Height} (hH : ∀ y, Real.exp (H y) = ∫ x in cell l, K (x, y) * Real.exp (h x)) :
    ContDiff ℝ (⊤ : ℕ∞) H ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ y : Plane,
        ‖iteratedFDeriv ℝ i H y‖ ≤ (j ! : ℝ) ^ 2 * B ^ (2 * j + 2) := by
  have hBp := zero_lt_one.trans_le hB
  have hhi (z : Plane × Plane) : K z ≤ B := by
    have he := hjet z 0 (Nat.zero_le j)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at he
    exact (le_abs_self _).trans he
  let M := ∫ x in cell l, Real.exp (h x)
  have hm := (kernel_integral_bounds hl hlt hK.continuous hlo hhi h 0).1
  let w := fun x => M⁻¹ * Real.exp (h x)
  let U := fun y => ∫ x in cell l, w x * K (x, y)
  have hw (x : Plane) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_pos _).le
  have hwint : ∫ x in cell l, w x = 1 := by
    rw [show w = (fun x => M⁻¹ * Real.exp (h x)) by rfl, integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have hu (y : Plane) : U y = M⁻¹ * Real.exp (H y) := by
    simp_rw [U, w, mul_assoc, mul_comm (Real.exp (h _)) (K _)]
    rw [integral_const_mul, hH]
  have hrange (y : Plane) : U y ∈ Ioi (0 : ℝ) := by
    rw [mem_Ioi, hu]
    exact mul_pos (inv_pos.mpr hm) (Real.exp_pos _)
  have hinterval (y : Plane) : B⁻¹ ≤ U y ∧ U y ≤ B := by
    have hb := (kernel_integral_bounds hl hlt hK.continuous hlo hhi h y).2
    rw [← hH y] at hb
    rw [hu]
    constructor
    · rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hm).2 hb.1
    · rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hm).2 hb.2
  have hU : ContDiff ℝ (⊤ : ℕ∞) U ∧
      ∀ i ≤ j, ∀ y, ‖iteratedFDeriv ℝ i U y‖ ≤ B * ∫ x in cell l, w x :=
    weighted_kernel_integral hl hlt hK
    (continuous_const.mul (Real.continuous_exp.comp h.continuous)) hw hjet
  have hc : ContDiff ℝ (⊤ : ℕ∞) (Real.log ∘ U) :=
    hU.1.log (fun y => (mem_Ioi.mp (hrange y)).ne')
  have he : (H : Plane → ℝ) = (fun _ => Real.log M) + (Real.log ∘ U) := by
    funext y
    change H y = Real.log M + Real.log (U y)
    rw [hu, Real.log_mul (inv_ne_zero hm.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  refine ⟨he.symm ▸ contDiff_const.add hc, fun i hi hij y => ?_⟩
  rw [he, iteratedFDeriv_add_apply contDiffAt_const
    ((hc.of_le (by exact_mod_cast le_top)).contDiffAt)]
  have hzero : iteratedFDeriv ℝ i (fun _ : Plane => Real.log M) y = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (by omega : i ≠ 0) (Real.log M)) y
  rw [hzero, zero_add]
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞) Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono (fun _ hx => (mem_Ioi.mp hx).ne')
  have hcomp := norm_iteratedFDeriv_comp_le'
    (show range U ⊆ Ioi 0 by rintro _ ⟨x, rfl⟩; exact hrange x)
    (uniqueDiffOn_Ioi (0 : ℝ)) hlog hU.1 (n := i) (by exact_mod_cast le_top) y
    (C := (j ! : ℝ) * B ^ (j + 1)) (D := B)
    (fun k hk => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ioi (0 : ℝ))
        ((Real.contDiffAt_log).2 (mem_Ioi.mp (hrange y)).ne') (hrange y)]
      exact log_deriv_bound hB (hinterval y).1 (hinterval y).2 (hk.trans hij))
    (fun k hk hk' => by
      have hh := hU.2 k (hk'.trans hij) y
      rw [hwint, mul_one] at hh
      exact hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB hk))
  refine hcomp.trans ?_
  have hfac : (i ! : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.factorial_le hij
  calc
    _ ≤ (j ! : ℝ) * ((j ! : ℝ) * B ^ (j + 1)) * B ^ j :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
        (pow_le_pow_right₀ hB hij) (by positivity) (by positivity)
    _ = (j ! : ℝ) ^ 2 * B ^ (j + 1 + j) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity)

end KPZ.Foundations.Smoothing
