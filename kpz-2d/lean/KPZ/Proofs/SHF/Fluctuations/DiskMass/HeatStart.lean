module

public import KPZ.Defs.Products
public import KPZ.Defs.Noise
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Split
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# The start from the heat kernel as a two-ended mass (Step 1 of the proof of Lemma 6.2)

Source: `paper-shf/sections/06-fluctuations.tex:103-106`: "By (e.intro.Av) on `[-1, T+1]`, and since
`∫ p_{T-1}(x) p_1(x'-x) dx = p_T(x')` and `∫ p_1(y-y') dy = 1`,
`∬ p_T(x') 𝒵_{0,T}(x',y') dx' dy' = ∬ p_{T-1}(x) p_{T+2}(y-x) e^{G_{-1,T+1}(x,y)} dx dy`."

`heat_start_eq`: at every sample point,
`∬ p_T(x') Π_{0,T}(x',y') = ∫∫ p_{T-1}(x) p_{T+2}(y-x) M_{-1,T+1}(x,y)` with the two-ended mass
`M_{-1,T+1}(x,y) = e^{G_{-1,T+1}(x,y)}` (`twoEndedMass`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

public section

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The two-ended mass times the heat kernel is the kernel with the noise during `[s+1, t-1]`. -/
theorem heat_mul_twoEndedMass (s t : ℝ) (x y : Plane) (ω : Ω) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) * twoEndedMass η d v ξ s t x y ω =
      transitionKernel η d v ξ (Icc (s + 1) (t - 1)) s t x y ω := by
  simp only [twoEndedMass, mass, transitionKernel, ProbabilityTheory.Kernel.const_apply]
  rw [lintegral_dirac]

/-- **The start from `p_T` is a two-ended mass over `[-1, T+1]`**, at every sample point. -/
theorem heat_start_eq (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {T : ℝ} (hT : 1 < T)
    (ω : Ω) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel T z.1) *
        transitionKernel η d v ξ (Icc 0 T) 0 T z.1 z.2 ω =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T - 1) x) *
        (ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
          twoEndedMass η d v ξ (-1) (T + 1) x y ω) := by
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have hm := hξ.measurable_uncurry
  have hT0 : (0 : ℝ) < T := by linarith
  have hK₀ := measurable_transitionKernel η hξ hd hv (I := Icc 0 T) measurableSet_Icc hT0 ω
  have hK₂ := measurable_transitionKernel η hξ hd hv (I := Icc 0 T) measurableSet_Icc
    (show (0 : ℝ) < T + 1 by linarith) ω
  set K₀ := fun u y => transitionKernel η d v ξ (Icc 0 T) 0 T u y ω with hK₀def
  set K₂ := fun u y => transitionKernel η d v ξ (Icc 0 T) 0 (T + 1) u y ω with hK₂def
  have hK₀r : ∀ u, Measurable fun y => K₀ u y := fun u =>
    hK₀.comp (f := fun y : Plane => (u, y)) (measurable_const.prodMk measurable_id)
  have hK₂r : ∀ u, Measurable fun y => K₂ u y := fun u =>
    hK₂.comp (f := fun y : Plane => (u, y)) (measurable_const.prodMk measurable_id)
  -- the kernel over `[-1, T+1]`
  have h1 : ∀ x y, ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
      twoEndedMass η d v ξ (-1) (T + 1) x y ω =
      ∫⁻ u, ENNReal.ofReal (heatKernel 1 (u - x)) * K₂ u y := by
    intro x y
    have e := heat_mul_twoEndedMass η (d := d) (v := v) (ξ := ξ) (-1) (T + 1) x y ω
    rw [show T + 1 - -1 = T + 2 by ring, show (-1 : ℝ) + 1 = 0 by ring,
      show T + 1 - 1 = T by ring] at e
    rw [e, transitionKernel_split_left η hd hv hl hm measurableSet_Icc (by norm_num : (-1 : ℝ) < 0)
      (by linarith) (Icc_subset_Icc le_rfl (by linarith)) x y ω]
    simp only [sub_neg_eq_add, zero_add, K₂]
  -- integrating the end
  have hF : ∀ u, ∫⁻ y, K₂ u y = ∫⁻ y, K₀ u y := by
    intro u
    exact lintegral_transitionKernel_split_right η hd hv hl hm measurableSet_Icc hT0
      (by linarith) subset_rfl u ω (hK₀r u)
  have h2 : ∀ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
      twoEndedMass η d v ξ (-1) (T + 1) x y ω =
      ∫⁻ u, ENNReal.ofReal (heatKernel 1 (u - x)) * ∫⁻ y, K₀ u y := by
    intro x
    simp_rw [h1]
    have hj : Measurable (Function.uncurry fun (y u : Plane) =>
        ENNReal.ofReal (heatKernel 1 (u - x)) * K₂ u y) :=
      ((measurable_ofReal_heatKernel 1).comp (measurable_snd.sub_const x)).mul
        (hK₂.comp (f := fun p : Plane × Plane => (p.2, p.1))
          (measurable_snd.prodMk measurable_fst))
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [lintegral_const_mul _ (hK₂r u), hF u]
  have hFm : Measurable fun u => ∫⁻ y, K₀ u y := hK₀.lintegral_prod_right'
  -- the right side
  have hR : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T - 1) x) *
      (ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
        twoEndedMass η d v ξ (-1) (T + 1) x y ω) =
      ∫⁻ u, ENNReal.ofReal (heatKernel T u) * ∫⁻ y, K₀ u y := by
    have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (heatKernel (T - 1) x) *
        (ENNReal.ofReal (heatKernel (T + 2) (y - x)) *
          twoEndedMass η d v ξ (-1) (T + 1) x y ω) =
        ∫⁻ u, ENNReal.ofReal (heatKernel (T - 1) x) *
          (ENNReal.ofReal (heatKernel 1 (u - x)) * ∫⁻ y, K₀ u y) := by
      intro x
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2 x,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hin]
    have hj : Measurable (Function.uncurry fun (x u : Plane) =>
        ENNReal.ofReal (heatKernel (T - 1) x) *
          (ENNReal.ofReal (heatKernel 1 (u - x)) * ∫⁻ y, K₀ u y)) :=
      ((measurable_ofReal_heatKernel _).comp measurable_fst).mul
        (((measurable_ofReal_heatKernel 1).comp (measurable_snd.sub measurable_fst)).mul
          (hFm.comp measurable_snd))
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun u => ?_
    have he : ∀ x : Plane, ENNReal.ofReal (heatKernel (T - 1) x) *
        (ENNReal.ofReal (heatKernel 1 (u - x)) * ∫⁻ y, K₀ u y) =
        ENNReal.ofReal (heatKernel (T - 1) (x - 0) * heatKernel 1 (u - x)) * ∫⁻ y, K₀ u y := by
      intro x
      rw [sub_zero, ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos (by linarith) x).le]
      ring
    simp_rw [he]
    have hmx : Measurable fun x : Plane =>
        ENNReal.ofReal (heatKernel (T - 1) (x - 0) * heatKernel 1 (u - x)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      unfold heatKernel
      fun_prop
    rw [lintegral_mul_const _ hmx, lintegral_heatKernel_mul (by linarith) one_pos 0 u,
      sub_add_cancel, sub_zero]
  have hmeas : Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel T z.1) *
      transitionKernel η d v ξ (Icc 0 T) 0 T z.1 z.2 ω :=
    ((measurable_ofReal_heatKernel T).comp measurable_fst).mul hK₀
  rw [hR, Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun u => ?_
  change ∫⁻ y, ENNReal.ofReal (heatKernel T u) * K₀ u y = _
  exact lintegral_const_mul _ (hK₀r u)

end

end KPZ.SHF.DiskMassProof
