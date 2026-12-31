module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Gaussian.XU1

/-!
# The remainder `D_m` (Step 4 of l.maxwell, 06:541-546)

Let `D` be `C⁵` on `[-π,π]⁴ \ {0}` with `‖D^i D(k)‖ ≤ C|k|⁻³` (`i ≤ 5`) there, and `2π`-periodic in `k₄`
off the poles (x.maxwellsymbol). On each line `t ↦ (y, t)` with all `y_j ≠ 0` the function
`t ↦ D(y, t)` is `C⁵` near `[-π,π]` and periodic, and `|∂_t⁵ D| ≤ ‖D⁵D‖ ≤ C‖k‖⁻³ ≤
C Π_j|y_j|^{-3/4} |t|^{-3/4}`. Five integrations by parts on each line and Fubini give
`|∫_{[-π,π]⁴} D(k) e^{-ik·x} dk| ≤ C K₀ |x₄|⁻⁵` (`box_D`). The lines avoid `0`, so the sphere `|k| = ε`
of the paper is not needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M2.Proofs.MaxwellCone

open YMFlow

/-- `e_4`. -/
def e3 : Dir → ℝ := Pi.single 3 1

private lemma last_eq : (Fin.last 3 : Dir) = 3 := rfl

theorem kpt_eq (y : Fin 3 → ℝ) (t : ℝ) : Lib.Laplace.kpt y t = Lib.Laplace.kpt y 0 + t • e3 := by
  funext α
  refine Fin.lastCases ?_ (fun j => ?_) α
  · simp [e3, last_eq]
  · have h : (Fin.castSucc j : Dir) ≠ 3 := by
      rw [← last_eq]; exact Fin.castSucc_ne_last j
    simp [e3, h]

private lemma kpt_add_two_pi (y : Fin 3 → ℝ) (t : ℝ) :
    Lib.Laplace.kpt y (t + 2 * Real.pi) = Lib.Laplace.kpt y t + Pi.single 3 (2 * Real.pi) := by
  funext α
  refine Fin.lastCases ?_ (fun j => ?_) α
  · simp [last_eq]
  · have h : (Fin.castSucc j : Dir) ≠ 3 := by
      rw [← last_eq]; exact Fin.castSucc_ne_last j
    simp [h]

private lemma norm_e3_le : ‖e3‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  unfold e3
  rw [Pi.single_apply]
  split_ifs <;> simp

/-- The fifth derivative along `e_4` is at most the fifth derivative. -/
theorem line_deriv_le (D : (Dir → ℝ) → ℂ) (c : Dir → ℝ) (t : ℝ)
    (hD : ContDiffAt ℝ 5 D (c + t • e3)) :
    ‖iteratedDeriv 5 (fun s => D (c + s • e3)) t‖ ≤ ‖iteratedFDeriv ℝ 5 D (c + t • e3)‖ := by
  set D' : (Dir → ℝ) → ℂ := fun z => D (c + z) with hD'def
  set L : ℝ →L[ℝ] (Dir → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight e3 with hLdef
  have hL : ∀ s, L s = s • e3 := fun s => rfl
  have hu : (fun s => D (c + s • e3)) = D' ∘ L := by
    funext s
    simp only [Function.comp_apply, hL, D']
  set S := {z | ContDiffAt ℝ 5 D' z}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 5 D' z from hz).eventually (by simp)
  have hD' : L t ∈ S := by
    show ContDiffAt ℝ 5 D' (L t)
    rw [hL]
    exact hD.comp _ (contDiffAt_const.add contDiffAt_id)
  have hSon : ContDiffOn ℝ 5 D' S := fun z hz => (show ContDiffAt ℝ 5 D' z from hz).contDiffWithinAt
  have hpre : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hSon hS.uniqueDiffOn hpre.uniqueDiffOn hD' le_rfl
  rw [iteratedFDerivWithin_of_isOpen 5 hpre (show t ∈ L ⁻¹' S from hD'),
    iteratedFDerivWithin_of_isOpen 5 hS hD'] at h1
  have h2 : iteratedFDeriv ℝ 5 D' (L t) = iteratedFDeriv ℝ 5 D (c + t • e3) := by
    rw [hL]; exact iteratedFDeriv_comp_add_left 5 c (t • e3)
  rw [hu, iteratedDeriv_eq_iteratedFDeriv, h1, h2,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ((iteratedFDeriv ℝ 5 D (c + t • e3)).le_opNorm _).trans ?_
  have hp : ∏ _i : Fin 5, ‖L 1‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by rw [hL, one_smul]; exact norm_e3_le
  calc ‖iteratedFDeriv ℝ 5 D (c + t • e3)‖ * ∏ _i : Fin 5, ‖L 1‖ ≤
      ‖iteratedFDeriv ℝ 5 D (c + t • e3)‖ * 1 := by gcongr
    _ = _ := mul_one _

theorem kEuc_zpow_le {k : Dir → ℝ} (hk : 0 < ‖k‖) : kEuc k ^ (-3 : ℤ) ≤ (‖k‖ ^ 3)⁻¹ := by
  rw [zpow_neg, zpow_ofNat]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hk.le (Lib.Resolvent.norm_le_kEuc k) 3)

/-! ## The hypotheses on `D` -/

/-- The properties of `D_m` which Step 4 uses (x.maxwellsymbol). -/
structure HypD (D : (Dir → ℝ) → ℂ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ k ∈ kbox, k ≠ 0 → ContDiffAt ℝ 5 D k
  bound : ∀ k ∈ kbox, k ≠ 0 → ∀ i : ℕ, i ≤ 5 → ‖iteratedFDeriv ℝ i D k‖ ≤ C * kEuc k ^ (-3 : ℤ)
  per : ∀ k : Dir → ℝ, hsq k ≠ 0 → D (k + Pi.single 3 (2 * Real.pi)) = D k

variable {D : (Dir → ℝ) → ℂ} {C : ℝ} {y : Fin 3 → ℝ}

private lemma kpt_ne_zero (hy : y 0 ≠ 0) (t : ℝ) : Lib.Laplace.kpt y t ≠ 0 := by
  intro h
  apply hy
  have := congrFun h 0
  rwa [Lib.Laplace.kpt_zero] at this

private lemma fibre_per (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : y 0 ≠ 0) (t : ℝ) :
    D (Lib.Laplace.kpt y (t + 2 * Real.pi)) = D (Lib.Laplace.kpt y t) := by
  rw [kpt_add_two_pi]
  refine H.per _ (Lib.Gaussian.hsq_ne_zero_of (α := 0) ?_ ?_ ?_) <;> rw [Lib.Laplace.kpt_zero]
  · exact (hy 0 (mem_univ _)).1
  · exact (hy 0 (mem_univ _)).2
  · exact hy0

private lemma fibre_boundary (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : y 0 ≠ 0) (j : ℕ) :
    iteratedDeriv j (fun t => D (Lib.Laplace.kpt y t)) (-Real.pi) =
      iteratedDeriv j (fun t => D (Lib.Laplace.kpt y t)) Real.pi := by
  have h := congrFun (iteratedDeriv_comp_add_const (n := j) (f := fun t => D (Lib.Laplace.kpt y t))
    (s := 2 * Real.pi)) (-Real.pi)
  have hf : (fun z => D (Lib.Laplace.kpt y (z + 2 * Real.pi))) = fun t => D (Lib.Laplace.kpt y t) :=
    funext (fibre_per H hy hy0)
  rw [hf, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h

private lemma fibre_eq (y : Fin 3 → ℝ) :
    (fun t => D (Lib.Laplace.kpt y t)) = fun s => D (Lib.Laplace.kpt y 0 + s • e3) :=
  funext fun t => by rw [← kpt_eq]

private lemma fibre_contDiffAt (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : y 0 ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (-Real.pi) Real.pi) : ContDiffAt ℝ 5 (fun t => D (Lib.Laplace.kpt y t)) t := by
  have hk := H.smooth (Lib.Laplace.kpt y t) (Lib.Laplace.kpt_mem_kbox.2 ⟨hy, ht⟩) (kpt_ne_zero hy0 t)
  rw [fibre_eq]
  rw [kpt_eq] at hk
  exact hk.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

private def fibreJ (D : (Dir → ℝ) → ℂ) (y : Fin 3 → ℝ) : Set ℝ :=
  {t | ContDiffAt ℝ 5 (fun t => D (Lib.Laplace.kpt y t)) t}

private lemma isOpen_fibreJ : IsOpen (fibreJ D y) :=
  isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 5 (fun t => D (Lib.Laplace.kpt y t)) z from hz).eventually (by simp)

private lemma fibre_deriv_le (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : ∀ j, y j ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖iteratedDeriv 5 (fun t => D (Lib.Laplace.kpt y t)) t‖ ≤
      C * ((∏ j, |y j| ^ (-(3 / 4) : ℝ)) * |t| ^ (-(3 / 4) : ℝ)) := by
  have hmem := Lib.Laplace.kpt_mem_kbox.2 ⟨hy, ht⟩
  have hk0 := kpt_ne_zero (hy0 0) t
  have hk := H.smooth _ hmem hk0
  rw [kpt_eq] at hk
  have h1 := line_deriv_le D (Lib.Laplace.kpt y 0) t hk
  rw [← fibre_eq, ← kpt_eq] at h1
  have hn : 0 < ‖Lib.Laplace.kpt y t‖ := lt_of_lt_of_le (abs_pos.2 ht0) (Lib.Laplace.abs_le_norm_kpt y t)
  refine h1.trans ((H.bound _ hmem hk0 5 le_rfl).trans ?_)
  gcongr
  · exact H.nonneg
  · exact (kEuc_zpow_le hn).trans (Lib.Laplace.inv_norm_cube_le hy0 ht0)

private lemma fibre_integral_le (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : ∀ j, y j ≠ 0) :
    ∫ t in (-Real.pi)..Real.pi, ‖iteratedDeriv 5 (fun t => D (Lib.Laplace.kpt y t)) t‖ ≤
      C * (∏ j, |y j| ^ (-(3 / 4) : ℝ)) * ∫ t in (-Real.pi)..Real.pi, |t| ^ (-(3 / 4) : ℝ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hIJ : Icc (-Real.pi) Real.pi ⊆ fibreJ D y := fun t ht => fibre_contDiffAt H hy (hy0 0) ht
  have hcont := (Lib.Gaussian.continuousOn_iteratedDeriv isOpen_fibreJ (fun t ht => ContDiffAt.contDiffWithinAt ht)
    (j := 5) le_rfl).mono hIJ
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hpi
    (hcont.norm.intervalIntegrable_of_Icc hpi)
    ((Lib.Laplace.intervalIntegrable_abs_rpow (by norm_num) _ _).const_mul _) ?_
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h0] with t ht0 ht
  refine (fibre_deriv_le H hy hy0 ht ht0).trans (le_of_eq ?_)
  ring

/-- Five integrations by parts on a line. -/
theorem fibre_D (H : HypD D C) (hy : y ∈ Lib.Laplace.box3) (hy0 : ∀ j, y j ≠ 0) (R : ℤ) (hR : R ≠ 0) :
    ‖∫ t in Icc (-Real.pi) Real.pi, D (Lib.Laplace.kpt y t) * Lib.Gaussian.wave (-(R : ℝ)) t‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * (C * (∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
        ∫ t in (-Real.pi)..Real.pi, |t| ^ (-(3 / 4) : ℝ)) := by
  have hIJ : Icc (-Real.pi) Real.pi ⊆ fibreJ D y := fun t ht => fibre_contDiffAt H hy (hy0 0) ht
  refine (Lib.Gaussian.fibre_box R hR (fun t => D (Lib.Laplace.kpt y t)) (fibreJ D y) isOpen_fibreJ hIJ
    (fun t ht => ContDiffAt.contDiffWithinAt ht) fun j _ => fibre_boundary H hy (hy0 0) j).trans ?_
  gcongr
  exact fibre_integral_le H hy hy0

/-! ## The integral over the box -/

private lemma kdot_kpt (y : Fin 3 → ℝ) (t : ℝ) (x : Pt ℤ) :
    kdot (Lib.Laplace.kpt y t) x = kdot (Lib.Laplace.kpt y 0) x + t * x 3 := by
  unfold kdot
  simp only [Fin.sum_univ_four, Lib.Laplace.kpt_zero, Lib.Laplace.kpt_one, Lib.Laplace.kpt_two, Lib.Laplace.kpt_three]
  ring

theorem ewave_kpt (y : Fin 3 → ℝ) (t : ℝ) (x : Pt ℤ) :
    star (ewave (Lib.Laplace.kpt y t) x) = star (ewave (Lib.Laplace.kpt y 0) x) * Lib.Gaussian.wave (-(x 3 : ℝ)) t := by
  unfold ewave Lib.Gaussian.wave
  rw [kdot_kpt]
  push_cast
  rw [add_mul, Complex.exp_add, star_mul']
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

private lemma integrableOn_prod_abs :
    IntegrableOn (fun k : Dir → ℝ => ∏ α, |k α| ^ (-(3 / 4) : ℝ)) kbox := by
  have hf : IntegrableOn (fun t : ℝ => |t| ^ (-(3 / 4) : ℝ)) (Icc (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).1
      (Lib.Laplace.intervalIntegrable_abs_rpow (by norm_num) _ _)
  unfold IntegrableOn kbox
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun _ t => |t| ^ (-(3 / 4) : ℝ)) fun _ => hf

private lemma kpt_init (k : Dir → ℝ) : Lib.Laplace.kpt (Fin.init k) (k 3) = k := Fin.snoc_init_self k

/-- `D e` is integrable on the box. -/
theorem integrableOn_D (H : HypD D C) (x : Pt ℤ) :
    IntegrableOn (fun k => D k * star (ewave k x)) kbox := by
  have hkb : MeasurableSet kbox := measurableSet_Icc
  have hS : MeasurableSet (kbox \ {0}) := hkb.diff (measurableSet_singleton 0)
  have hcont : ContinuousOn D (kbox \ {0}) := fun k hk =>
    (H.smooth k hk.1 hk.2).continuousAt.continuousWithinAt
  have hm : AEStronglyMeasurable D (volume.restrict kbox) := by
    have h := hcont.aestronglyMeasurable (μ := volume) hS
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))] at h
  have hm' : AEStronglyMeasurable (fun k => D k * star (ewave k x)) (volume.restrict kbox) :=
    hm.mul (continuous_ewave x).star.aestronglyMeasurable
  refine Integrable.mono' (integrableOn_prod_abs.const_mul C) hm' ?_
  have h0 : ∀ᵐ k : Dir → ℝ, ∀ α, k α ≠ 0 := by
    rw [ae_all_iff]
    intro α
    exact Measure.ae_eval_ne (fun _ => volume) α 0
  rw [ae_restrict_iff' hkb]
  filter_upwards [h0] with k hk hkb
  have hk0 : k ≠ 0 := fun h => hk 0 (by rw [h]; rfl)
  rw [norm_mul, norm_star, norm_ewave, mul_one]
  have hb := H.bound k hkb hk0 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at hb
  refine hb.trans ?_
  have hn : 0 < ‖k‖ := norm_pos_iff.2 hk0
  gcongr
  · exact H.nonneg
  refine (kEuc_zpow_le hn).trans ?_
  have hy : ∀ j, Fin.init k j ≠ 0 := fun j => hk _
  have h := Lib.Laplace.inv_norm_cube_le hy (hk 3)
  rw [kpt_init] at h
  refine h.trans (le_of_eq ?_)
  rw [← kpt_init k, Lib.Laplace.prod_dir_kpt (fun t => |t| ^ (-(3 / 4) : ℝ)), kpt_init]

/-- The constant of the bound on the box integral. -/
def K0 : ℝ := (∫ y in Lib.Laplace.box3, ∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
  ∫ t in (-Real.pi)..Real.pi, |t| ^ (-(3 / 4) : ℝ)

/-- **Step 4**: `|∫_{[-π,π]⁴} D(k) e^{-ik·x} dk| ≤ C K₀ |x₄|⁻⁵`. -/
theorem box_D (H : HypD D C) (x : Pt ℤ) (hx : x 3 ≠ 0) :
    ‖∫ k in kbox, D k * star (ewave k x)‖ ≤ (|(x 3 : ℝ)| ^ 5)⁻¹ * (C * K0) := by
  set c0 := ∫ t in (-Real.pi)..Real.pi, |t| ^ (-(3 / 4) : ℝ)
  have hP := Lib.Laplace.integrableOn_box3_prod (fun t => |t| ^ (-(3 / 4) : ℝ))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).1
      (Lib.Laplace.intervalIntegrable_abs_rpow (by norm_num) _ _))
  refine (Lib.Laplace.norm_integral_box_le _ (integrableOn_D H x)
    (fun y => (|(x 3 : ℝ)| ^ 5)⁻¹ * (C * (∏ j, |y j| ^ (-(3 / 4) : ℝ)) * c0))
    (((hP.const_mul _).mul_const _).const_mul _) ?_).trans (le_of_eq ?_)
  · intro y hy hy0
    have he : (fun t => D (Lib.Laplace.kpt y t) * star (ewave (Lib.Laplace.kpt y t) x)) = fun t =>
        star (ewave (Lib.Laplace.kpt y 0) x) * (D (Lib.Laplace.kpt y t) * Lib.Gaussian.wave (-(x 3 : ℝ)) t) :=
      funext fun t => by rw [ewave_kpt]; ring
    rw [he, integral_const_mul, norm_mul, norm_star, norm_ewave, one_mul]
    exact fibre_D H hy hy0 (x 3) hx
  · unfold K0
    rw [integral_const_mul, integral_mul_const, integral_const_mul]
    ring

end YMFlow.M2.Proofs.MaxwellCone
