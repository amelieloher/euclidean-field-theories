module

public import KPZ.Defs.Sec08
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.PairLaw
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Sec08.RemovalRatio.BridgeBounds
import KPZ.Proofs.Sec08.RemovalRatio.RelativeBridge
import KPZ.Proofs.Common.Bridge

/-!
# An initial segment of the relative bridge

The first segment carries the kernel of the relative motion times the bounded
density ratio in Step 2 of the proof of Lemma 8.5.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace KPZ.Removal

/-- The nonnegative exponential of the potential accumulated over a bridge segment. -/
@[expose] public noncomputable def interaction (w : Plane → ℝ) (s t : ℝ) (X : Path) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∫ u in s..t, w (X u)))

public theorem measurable_interaction {w : Plane → ℝ} (hw : Measurable w) (s t : ℝ) :
    Measurable (interaction w s t) := by
  have he : Measurable (fun p : Path × ℝ => w (p.1 p.2)) :=
    hw.comp (continuous_eval : Continuous fun p : Path × ℝ => p.1 p.2).measurable
  exact (Foundations.FeynmanKac.measurable_intervalIntegral he measurable_const
    measurable_const).exp.ennreal_ofReal

private theorem lintegral_one_particle {x y : Plane} {t : ℝ}
    {F : Path → ℝ≥0∞} :
    (∫⁻ p : Fin 1 → Path, F (p 0) ∂Measure.pi (fun _ => bridge 0 t x y)) =
      ∫⁻ X, F X ∂bridge 0 t x y := by
  have h := (measurePreserving_funUnique (α := Fin 1) (bridge 0 t x y)).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) Path).measurableEmbedding F
  exact h

/-- A relative kernel is the free density of the drifted motion times the
relative bridge interaction on the doubled time interval. -/
public theorem ratio_relativeKernel_eq (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (α x y : Plane) (r : ℝ) :
    relativeKernel η d v l α r x y =
      ENNReal.ofReal (heatKernel (2 * r) (y - x - r • α)) *
      ∫⁻ X, interaction (fun z => periodize l (pairPotential η d v) z / 2) 0 (2 * r) X
        ∂bridge 0 (2 * r) x y := by
  have hscale : (2 * r : ℝ) • ((1 / 2 : ℝ) • α) = r • α := by
    rw [smul_smul]
    ring_nf
  rw [relativeKernel, feynmanKacKernel, Fin.prod_univ_one, hscale]
  congr 1
  exact lintegral_one_particle (t := 2 * r)
    (F := interaction (fun z => periodize l (pairPotential η d v) z / 2) 0 (2 * r))

private theorem joinDensity_le {r h : ℝ} (hr : 0 < r) (hh : 3 * r ≤ h)
    (x y u : Plane) :
    Foundations.FeynmanKac.joinDensity 0 (2 * r) (2 * h) x y u ≤
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal
        (heatKernel (2 * r) (u - x - r • (h⁻¹ • (y - x)))) := by
  have hh0 : 0 < h := by linarith
  let α : Plane := h⁻¹ • (y - x)
  let δ : Fin 1 → Plane := fun _ => (1 / 2 : ℝ) • α
  have hα : h • α = y - x := by dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  have hscale (s : ℝ) : (2 * s : ℝ) • ((1 / 2 : ℝ) • α) = s • α := by
    rw [smul_smul]
    ring_nf
  have htime : 2 * h - 2 * r = 2 * (h - r) := by ring
  have hj := Foundations.FeynmanKac.drift_joinDensity
    (by positivity : 0 < 2 * r) (by linarith : 2 * r < 2 * h) δ
    (fun _ => x) (fun _ => y) (fun _ => u)
  simp only [Foundations.FeynmanKac.joinDensityPi, Fin.prod_univ_one,
    δ, htime, hscale, hα, sub_self] at hj
  let c := ENNReal.ofReal (heatKernel (2 * h) (0 : Plane))
  have hc : c ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    unfold heatKernel
    positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right hc hct).1
  change ENNReal.ofReal (heatKernel (2 * h) (0 : Plane)) * _ ≤ _
  rw [hj, ← mul_assoc]
  have hd := ratio_bridge_density_le hr hh (y - u - (h - r) • α)
  have hc' : 0 < heatKernel (2 * h) (0 : Plane) := ENNReal.ofReal_ne_zero_iff.1 hc
  have hle : ENNReal.ofReal (heatKernel (2 * (h - r)) (y - u - (h - r) • α)) ≤
      c * ENNReal.ofReal (3 / 2) := by
    rw [← ENNReal.ofReal_mul hc'.le]
    exact ENNReal.ofReal_le_ofReal (by linarith only [(div_le_iff₀ hc').1 hd])
  exact (mul_le_mul_right hle _).trans_eq (mul_comm _ _)

/-- Test the initial segment of the pair of independent bridges against a
nonnegative function of the new difference. -/
public theorem ratio_relative_initial_segment (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (hw : Measurable (periodize l (pairPotential η d v))) {r h : ℝ}
    (hr : 0 < r) (hh : 3 * r ≤ h) (x x' y y' : Plane)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Path × Path, interaction (periodize l (pairPotential η d v)) 0 r (p.1 - p.2) *
      F (p.1 r - p.2 r) ∂((bridge 0 h x y).prod (bridge 0 h x' y'))) ≤
      ENNReal.ofReal (3 / 2) *
        ∫⁻ u, relativeKernel η d v l (h⁻¹ • ((y - y') - (x - x'))) r (x - x') u * F u := by
  let z := x - x'
  let a := y - y'
  let w := periodize l (pairPotential η d v)
  let w' (u : Plane) := w u / 2
  let α := h⁻¹ • (a - z)
  have hhr : 2 * r < 2 * h := by linarith
  have h2r : 0 < 2 * r := by positivity
  let G (X : Path) := interaction w' 0 (2 * r) X * F (X (2 * r))
  have hG : Measurable G := (measurable_interaction (hw.div_const 2) 0 (2 * r)).mul
    (hF.comp (ContinuousMap.measurable_eval _))
  have heq : (∫⁻ p : Path × Path, interaction w 0 r (p.1 - p.2) *
      F (p.1 r - p.2 r) ∂((bridge 0 h x y).prod (bridge 0 h x' y'))) =
      ∫⁻ X, G X ∂bridge 0 (2 * h) z a := by
    let D (p : Path × Path) := p.1 - p.2
    let S (X : Path) := X.comp ⟨fun t : ℝ => 2 * t, by fun_prop⟩
    let H (X : Path) := interaction w 0 r X * F (X r)
    have hD : Measurable D := ContinuousMap.measurable_iff_eval.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
        ((ContinuousMap.measurable_eval u).comp measurable_snd)
    have hS : Measurable S := ContinuousMap.measurable_iff_eval.2 fun u =>
      ContinuousMap.measurable_eval (2 * u)
    have hH : Measurable H := (measurable_interaction hw 0 r).mul
      (hF.comp (ContinuousMap.measurable_eval _))
    change (∫⁻ p, H (D p) ∂_) = _
    rw [← lintegral_map hH hD, ratio_relative_bridge (by linarith : 0 < h),
      lintegral_map hH hS]
    refine lintegral_congr fun X => ?_
    have ht := intervalIntegral.integral_comp_mul_left (fun u => w (X u))
      (a := 0) (b := r) (by norm_num : (2 : ℝ) ≠ 0)
    simp only [interaction, H, S, G, w', ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_div, mul_zero] at *
    rw [ht, smul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ℝ)⁻¹)]
  rw [heq]
  have hclamp (X : Path) : G (Path.clamp 0 (2 * r) X) = G X := by
    have hu : Set.uIcc (0 : ℝ) (2 * r) = Set.Icc 0 (2 * r) :=
      Set.uIcc_of_le h2r.le
    have hi : ∫ t in (0 : ℝ)..(2 * r), w' (Path.clamp 0 (2 * r) X t) =
        ∫ t in (0 : ℝ)..(2 * r), w' (X t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [hu] at ht
      exact congrArg w' (Foundations.FeynmanKac.clamp_apply_of_mem X ht.1 ht.2)
    simp only [G, interaction, hi, Foundations.FeynmanKac.clamp_apply_of_mem X h2r.le le_rfl]
  have hsplit := Foundations.bridgeSplit 0 (2 * r) (2 * h) h2r hhr z a G 1 hG measurable_const
  simp only [Pi.one_apply, mul_one, lintegral_one, measure_univ, hclamp] at hsplit
  rw [hsplit]
  have hpoint (u : Plane) : (∫⁻ X, G X ∂bridge 0 (2 * r) z u) =
      (∫⁻ X, interaction w' 0 (2 * r) X ∂bridge 0 (2 * r) z u) * F u := by
    rw [← lintegral_mul_const _ (measurable_interaction (hw.div_const 2) 0 (2 * r))]
    apply lintegral_congr_ae
    filter_upwards [KPZ.bridge_ae_right_at_zero h2r z u] with X hX
    simp only [G, hX, w', w]
  simp_rw [hpoint]
  have hk : Measurable (fun u => relativeKernel η d v l α r z u * F u) := by
    have hV : Measurable (fun q : Fin 1 → Plane => w' (q 0)) :=
      (hw.div_const 2).comp (measurable_pi_apply 0)
    let e (u : Plane) : (ℝ × (Fin 1 → Plane)) × ((Fin 1 → Plane) × (Fin 1 → Plane)) :=
      ((2 * r, fun _ => (1 / 2 : ℝ) • α), (fun _ => z, fun _ => u))
    have he : Measurable e := measurable_const.prodMk
      (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))
    have h := (Foundations.feynmanKacMeasurability 1 _ hV).comp he
    have hm : Measurable (relativeKernel η d v l α r z) := by
      change Measurable (fun u => relativeKernel η d v l α r z u)
      simpa only [e, w', w, Function.comp_def, relativeKernel] using h
    exact hm.mul hF
  rw [← lintegral_const_mul _ hk]
  apply lintegral_mono
  intro u
  change Foundations.FeynmanKac.joinDensity 0 (2 * r) (2 * h) z a u *
      ((∫⁻ X, interaction w' 0 (2 * r) X ∂bridge 0 (2 * r) z u) * F u) ≤
    ENNReal.ofReal (3 / 2) * (relativeKernel η d v l α r z u * F u)
  rw [ratio_relativeKernel_eq η d v l α z u r, mul_assoc, ← mul_assoc (ENNReal.ofReal (3 / 2))]
  exact mul_le_mul_left (joinDensity_le hr hh z a u) _

end KPZ.Removal
