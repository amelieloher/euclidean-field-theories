module

public import KPZ.Proofs.Sec08.MomentKernels.FreeHeat
public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.MomentKernels.FreeHeatLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The free resolvent form

The weighted heat integral represents the positive resolvent in Steps 2 and 3 of the proof of
Lemma 8.4. Its positivity follows from the free heat semigroup law.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- Bilinear form of the Laplace transform of the free heat flow. -/
@[expose] public noncomputable def moments_freeResolventForm {n : ℕ} (lam : ℝ)
    (f g : (Fin n → Plane) → ℝ) : ℝ :=
  ∫ s in Ioi 0, Real.exp (-lam * s) * ∫ x, f x * moments_freeHeatFlow g s x

private theorem moments_freeHeat_pairing_integrable {n : ℕ} {s : ℝ} (hs : 0 < s)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun x => f x * moments_freeHeatFlow g s x) :=
  hf.mul_bdd ((moments_freeHeatFlow_measurable_joint hg).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (moments_freeHeatFlow_bound hC hs))

private theorem moments_freeResolventForm_integrable {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    IntegrableOn (fun s => Real.exp (-lam * s) * ∫ x, f x * moments_freeHeatFlow g s x) (Ioi 0) := by
  let k (p : ℝ × (Fin n → Plane)) := f p.2 * moments_freeHeatFlow g p.1 p.2
  have hm' : AEStronglyMeasurable
      (fun p : ℝ × (Fin n → Plane) => k p) ((volume.restrict (Ioi 0)).prod volume) := by
    exact hf.aestronglyMeasurable.comp_snd.mul
      (moments_freeHeatFlow_measurable_joint hg).aestronglyMeasurable
  have hex : Continuous (fun s : ℝ => Real.exp (-lam * s)) := by fun_prop
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).mul_const (C * ∫ x, ‖f x‖)).mono'
    (hex.aestronglyMeasurable.mul hm'.integral_prod_right')
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖Real.exp (-lam * s) * (∫ x, f x * moments_freeHeatFlow g s x)‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul C)
  exact ae_of_all _ fun x => by
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (moments_freeHeatFlow_bound hC hs x) (norm_nonneg _)

private theorem moments_freeResolventForm_swap_time {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    moments_freeResolventForm lam f g =
      ∫ x, f x * ∫ s in Ioi 0, Real.exp (-lam * s) * moments_freeHeatFlow g s x := by
  let F (p : ℝ × (Fin n → Plane)) :=
    Real.exp (-lam * p.1) * (f p.2 * moments_freeHeatFlow g p.1 p.2)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have he : Continuous (fun s : ℝ => Real.exp (-lam * s)) := by fun_prop
  have hex := integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) (0 : ℝ)
  have hm : AEStronglyMeasurable F (μ.prod volume) :=
    he.aestronglyMeasurable.comp_fst.mul (hf.aestronglyMeasurable.comp_snd.mul
      (moments_freeHeatFlow_measurable_joint hg).aestronglyMeasurable)
  have H : Integrable F (μ.prod volume) := by
    apply ((hex.mul_prod hf.norm).mul_const C).mono' hm
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Fin n → Plane))) |>.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)] with p (hp : p.1 ∈ Ioi (0 : ℝ))
    simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (moments_freeHeatFlow_bound hC hp p.2) (norm_nonneg _)) (Real.exp_pos _).le
  unfold moments_freeResolventForm
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap H]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change Real.exp (-lam * s) * (f x * moments_freeHeatFlow g s x) =
    f x * (Real.exp (-lam * s) * moments_freeHeatFlow g s x)
  ring

public theorem moments_freeResolventForm_apply_shift {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hg : Integrable g) :
    moments_freeResolventForm lam g (moments_freeShift lam f) = ∫ x, g x * f x := by
  have hc := (moments_freeShift_smooth hf lam).continuous
  obtain ⟨C, hC⟩ := (moments_freeShift_support hfc lam).exists_bound_of_continuous hc
  rw [moments_freeResolventForm_swap_time hlam hg hc.measurable hC]
  simp_rw [moments_freeHeatFlow_resolves hlam hf hfc]

public theorem moments_freeResolventForm_symmetric {n : ℕ} {lam : ℝ}
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    moments_freeResolventForm lam f g = moments_freeResolventForm lam g f := by
  unfold moments_freeResolventForm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp_rw [moments_freeHeatFlow_symmetric hs hf hg hC, mul_comm (moments_freeHeatFlow f s _)]

public theorem moments_freeResolventForm_positive {n : ℕ} {lam : ℝ}
    {f : (Fin n → Plane) → ℝ} (hf : Integrable f) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    0 ≤ moments_freeResolventForm lam f f := by
  unfold moments_freeResolventForm
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (moments_freeHeatFlow_positive_form hs hf hfm hC)

private theorem moments_freeResolventForm_sub_left {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f f' g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hf' : Integrable f')
    (hg : Measurable g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (a : ℝ) :
    moments_freeResolventForm lam (fun x => f x - a * f' x) g =
      moments_freeResolventForm lam f g - a * moments_freeResolventForm lam f' g := by
  let L (F : (Fin n → Plane) → ℝ) (s : ℝ) := Real.exp (-lam * s) *
    ∫ x, F x * moments_freeHeatFlow g s x
  have h (s : ℝ) (hs : s ∈ Ioi 0) : L (fun x => f x - a * f' x) s = L f s - a * L f' s := by
    have h₁ := moments_freeHeat_pairing_integrable hs hf hg hC
    have h₂ := moments_freeHeat_pairing_integrable hs hf' hg hC
    simp_rw [L, sub_mul, mul_assoc a]
    rw [integral_sub h₁ (h₂.const_mul a), integral_const_mul]
    ring
  change (∫ s in Ioi 0, L (fun x => f x - a * f' x) s) =
    (∫ s in Ioi 0, L f s) - a * ∫ s in Ioi 0, L f' s
  rw [setIntegral_congr_fun measurableSet_Ioi h,
    integral_sub (moments_freeResolventForm_integrable hlam hf hg hC)
      ((moments_freeResolventForm_integrable hlam hf' hg hC).const_mul a),
    integral_const_mul]

public theorem moments_freeResolventForm_difference {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f g : (Fin n → Plane) → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g)
    {C D : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (hD : ∀ y, ‖g y‖ ≤ D) (a : ℝ) :
    moments_freeResolventForm lam (fun x => f x - a * g x) (fun x => f x - a * g x) =
      moments_freeResolventForm lam f f - 2 * a * moments_freeResolventForm lam g f +
        a ^ 2 * moments_freeResolventForm lam g g := by
  let h (x : Fin n → Plane) := f x - a * g x
  have hm : Measurable h := hfm.sub (measurable_const.mul hgm)
  have hh (x : Fin n → Plane) : ‖h x‖ ≤ C + ‖a‖ * D :=
    (norm_sub_le _ _).trans (by rw [norm_mul]; gcongr <;> first | exact hC x | exact hD x)
  change moments_freeResolventForm lam (fun x => f x - a * g x) h = _
  rw [moments_freeResolventForm_sub_left hlam hf hg hm hh]
  have hF := moments_freeResolventForm_symmetric (lam := lam) hf hm hh
  have hG := moments_freeResolventForm_symmetric (lam := lam) hg hm hh
  rw [hF, hG]
  change moments_freeResolventForm lam (fun x => f x - a * g x) f -
    a * moments_freeResolventForm lam (fun x => f x - a * g x) g = _
  rw [moments_freeResolventForm_sub_left hlam hf hg hfm hC,
    moments_freeResolventForm_sub_left hlam hf hg hgm hD,
    moments_freeResolventForm_symmetric (lam := lam) hf hgm hD]
  ring

private theorem moments_freeHeatFlow_abs_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (f : (Fin n → Plane) → ℝ) (x : Fin n → Plane) :
    |moments_freeHeatFlow f s x| ≤ moments_freeHeatFlow (fun y => |f y|) s x := by
  have h := abs_integral_le_integral_abs (μ := volume) (f := fun y => moments_freeHeatDensity s (y - x) * f y)
  simpa only [moments_freeHeatFlow, abs_mul, abs_of_nonneg (moments_freeHeatDensity_nonneg hs _)]
    using h

private theorem moments_freeResolventForm_abs_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : (Fin n → Plane) → ℝ} (hf : Integrable f) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    moments_freeResolventForm lam f f ≤ moments_freeResolventForm lam (fun x => |f x|) (fun x => |f x|) := by
  have h₁ : Integrable (fun x => |f x|) := hf.abs
  have h₂ : Measurable (fun x => |f x|) := by simpa only [Real.norm_eq_abs] using hfm.norm
  have h₃ (x : Fin n → Plane) : ‖|f x|‖ ≤ C := by simpa only [Real.norm_eq_abs, abs_abs] using hC x
  unfold moments_freeResolventForm
  apply setIntegral_mono_on (moments_freeResolventForm_integrable hlam hf hfm hC)
    (moments_freeResolventForm_integrable hlam h₁ h₂ h₃) measurableSet_Ioi
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply integral_mono (moments_freeHeat_pairing_integrable hs hf hfm hC)
    (moments_freeHeat_pairing_integrable hs h₁ h₂ h₃)
  intro x
  calc
    _ ≤ |f x * moments_freeHeatFlow f s x| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (moments_freeHeatFlow_abs_le hs f x) (abs_nonneg _)

public theorem moments_freeResolventForm_le_kernel {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : (Fin n → Plane) → ℝ} (hf : Integrable f) (hfm : Measurable f)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    ENNReal.ofReal (moments_freeResolventForm lam f f) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal |f x| * freeResolventKernel lam x y * ENNReal.ofReal |f y| := by
  refine (ENNReal.ofReal_le_ofReal (moments_freeResolventForm_abs_le hlam hf hfm hC)).trans_eq ?_
  have h₁ : Integrable (fun x => |f x|) := hf.abs
  have h₂ : Measurable (fun x => |f x|) := by simpa only [Real.norm_eq_abs] using hfm.norm
  have h₃ (x : Fin n → Plane) : ‖|f x|‖ ≤ C := by simpa only [Real.norm_eq_abs, abs_abs] using hC x
  unfold moments_freeResolventForm
  have hpos (s : ℝ) (hs : 0 < s) (x : Fin n → Plane) :
      0 ≤ moments_freeHeatFlow (fun y => |f y|) s x :=
    integral_nonneg fun y => mul_nonneg (moments_freeHeatDensity_nonneg hs _) (abs_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal (moments_freeResolventForm_integrable hlam h₁ h₂ h₃)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact mul_nonneg (Real.exp_pos _).le
          (integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (hpos s hs x))))]
  let p (s : ℝ) (x y : Fin n → Plane) := ENNReal.ofReal
    (Real.exp (-lam * s) * moments_freeHeatDensity s (y - x))
  let r (x : Fin n → Plane) := ENNReal.ofReal |f x|
  have hEq : (∫⁻ s in Ioi 0, ENNReal.ofReal
      (Real.exp (-lam * s) * ∫ x, |f x| * moments_freeHeatFlow (fun y => |f y|) s x)) =
      ∫⁻ s in Ioi 0, ∫⁻ x, ∫⁻ y, r x * p s x y * r y := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change ENNReal.ofReal (Real.exp (-lam * s) * ∫ x, |f x| *
      moments_freeHeatFlow (fun y => |f y|) s x) = _
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal (moments_freeHeat_pairing_integrable hs h₁ h₂ h₃)
        (ae_of_all _ (fun x => mul_nonneg (abs_nonneg _) (hpos s hs x))),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    have hi := (moments_freeHeatDensity_integrable hs x).mul_bdd h₂.aestronglyMeasurable (ae_of_all _ h₃)
    rw [moments_freeHeatFlow, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => mul_nonneg (moments_freeHeatDensity_nonneg hs _) (abs_nonneg _))]
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_congr
    intro y
    simp only [p, r, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (moments_freeHeatDensity_nonneg hs _)]
    ac_rfl
  rw [hEq]
  have h3m : Measurable (fun z : ℝ × ((Fin n → Plane) × (Fin n → Plane)) =>
      r z.2.1 * p z.1 z.2.1 z.2.2 * r z.2.2) :=
    ((h₂.ennreal_ofReal.comp measurable_snd.fst).mul
      (((measurable_const.mul measurable_fst).exp.mul
        (moments_freeHeatDensity_measurable_joint.comp (measurable_fst.prodMk
          (measurable_snd.snd.sub measurable_snd.fst)))).ennreal_ofReal)).mul
      (h₂.ennreal_ofReal.comp measurable_snd.snd)
  let : SFinite ((volume : Measure (Fin n → Plane)).prod (volume : Measure (Fin n → Plane))) :=
    Measure.prod.instSFinite
  calc
    _ = ∫⁻ s in Ioi 0, ∫⁻ z : (Fin n → Plane) × (Fin n → Plane),
        r z.1 * p s z.1 z.2 * r z.2 ∂(volume.prod volume) := by
      apply lintegral_congr
      intro s
      exact (lintegral_prod _ (h3m.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = ∫⁻ z : (Fin n → Plane) × (Fin n → Plane),
        (∫⁻ s in Ioi 0, r z.1 * p s z.1 z.2 * r z.2) ∂(volume.prod volume) :=
      lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict (Ioi 0))
        (ν := (volume : Measure (Fin n → Plane)).prod volume) h3m.aemeasurable
    _ = _ := by
      have hxy : Measurable (fun z : (Fin n → Plane) × (Fin n → Plane) =>
          ∫⁻ s in Ioi 0, r z.1 * p s z.1 z.2 * r z.2) :=
        (h3m.comp measurable_swap).lintegral_prod_right'
      rw [lintegral_prod _ hxy.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      change (∫⁻ s in Ioi 0, r x * p s x y * r y) = r x * freeResolventKernel lam x y * r y
      have hh (s : ℝ) : r x * p s x y * r y = (r x * r y) * p s x y := by ac_rfl
      simp_rw [hh]
      rw [lintegral_const_mul' _ _ (by
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), mul_right_comm]
      rfl

end KPZ
