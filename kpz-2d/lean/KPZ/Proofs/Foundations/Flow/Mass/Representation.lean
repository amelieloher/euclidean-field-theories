module

public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Mass.Bridge
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.Basic.Versions
import KPZ.Proofs.Foundations.Flow.Basic.Kernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Unnormalised and normalised flow masses

The bridge density at the end of the active interval and the Feynman–Kac
formula (Section 8.2) give the common unnormalised mass. Dividing
by the free heat average yields the path representation of the maximiser.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.FlowMassProof

open FlowProof HeightHeat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {ξ : NoiseSpace l → Ω → ℝ} {s t b : ℝ}

private theorem planar_section
    (hk : Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2)) (ω : Ω) :
    Measurable (fun p : Plane × Plane => transitionKernel η d v ξ (Icc s t) s t p.1 p.2 ω) :=
  Measurable.of_uncurry_right
    (f := fun p : Plane × Plane => fun w => transitionKernel η d v ξ (Icc s t) s t p.1 p.2 w) hk

private theorem ae_planar_flow_exp (h : FlowBasic.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hst : s < t) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      ∀ᵐ z ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (flow η d v ξ s t h ω z)) =
        ∫⁻ x, transitionKernel η d v ξ (Icc s t) s t x z ω *
          ENNReal.ofReal (Real.exp (h x)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨K, hKm, hpt, hreg⟩ :=
    (h η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.2.2.2 hst
  have hplan := measurable_planar (η := η) hd hv hl hξ.measurable_uncurry s t
  have hsec :=
    ae_section (μ := volume.prod (volume.restrict (cell l)))
      (F := fun p => torusKernel η d v ξ s t (p.1.2, p.1.1) p.2)
      (G := fun p => ENNReal.ofReal (K p.2 (p.1.2, p.1.1)))
      ((measurable_torus hplan).comp
        (f := fun p : (Plane × Plane) × Ω => ((p.1.2, p.1.1), p.2))
        ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
      (hKm.comp (f := fun p : (Plane × Plane) × Ω => (p.2, (p.1.2, p.1.1)))
        (measurable_snd.prodMk (measurable_swap.comp measurable_fst))).ennreal_ofReal
      (fun q => hpt (q.2, q.1))
  refine (hsec.and hreg).mono ?_
  rintro ω ⟨hω, hK⟩ g hg
  have hsliceEq := Measure.ae_ae_of_ae_prod
    (p := fun q => torusKernel η d v ξ s t (q.2, q.1) ω =
      ENNReal.ofReal (K ω (q.2, q.1))) hω
  refine hsliceEq.mono ?_
  intro z hz
  rw [hK.2.2 g hg z]
  change ENNReal.ofReal (kernelMass l (K ω) g z) = _
  rw [mass_lintegral hl hlt hK.1 hK.2.1]
  have hslice : Measurable (fun x => transitionKernel η d v ξ (Icc s t) s t x z ω) :=
    Measurable.of_uncurry_right
      (f := fun x z => transitionKernel η d v ξ (Icc s t) s t x z ω) (planar_section hplan ω)
  have hper (x : Plane) (a : lattice l) :
      ENNReal.ofReal (Real.exp (g (x + (a : Plane)))) = ENNReal.ofReal (Real.exp (g x)) := by
    rw [hg a a.2 x]
  have hperiod := lintegral_periodic hl hslice g.continuous.measurable.exp.ennreal_ofReal hper
  refine Eq.trans ?_ hperiod.symm
  exact lintegral_congr_ae (hz.mono fun x hx =>
    congrArg (fun u : ℝ≥0∞ => u * ENNReal.ofReal (Real.exp (g x))) hx.symm)

private theorem average_lintegral (hb : 0 < b) (g : Height)
    {C : ℝ} (hg : ∀ x, g x ≤ C) (y : Plane) :
    (∫⁻ z, ENNReal.ofReal (heatKernel b (y - z)) * ENNReal.ofReal (Real.exp (g z))) =
      ENNReal.ofReal (Real.exp (smoothedHeight b g y)) := by
  rw [smoothedHeight, Real.exp_log (average_pos hb g.continuous.measurable hg y),
    ofReal_integral_eq_lintegral_ofReal (average_integrable hb g.continuous.measurable hg y)
      (ae_of_all _ fun z => mul_nonneg (kernel_pos hb (y - z)).le (Real.exp_pos _).le)]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul (kernel_pos hb (y - z)).le).symm

private theorem lintegral_maximiser (hb : 0 < b) (g : Height) (y : Plane)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂maximiser b g y) = ENNReal.ofReal (Real.exp (-smoothedHeight b g y)) *
      ∫⁻ z, ENNReal.ofReal (heatKernel b (y - z)) * ENNReal.ofReal (Real.exp (g z)) * f z := by
  rw [maximiser, lintegral_withDensity_eq_lintegral_mul _ (by unfold heatKernel; fun_prop) hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, sub_eq_add_neg (g z), Real.exp_add, ENNReal.ofReal_mul (kernel_pos hb _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

private theorem lintegral_swap_cut {ω : Ω} (hk : Measurable (fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc s t) s t p.1 p.2 ω))
    (hst : s < t) (hb : 0 < b) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) (g : Height) (y : Plane)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (heatKernel (t + b - s) (y - x)) *
      (∫⁻ X, f (X t) * ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)
        ∂bridge s (t + b) x y) * ENNReal.ofReal (Real.exp (g x))) =
      ∫⁻ z, ENNReal.ofReal (heatKernel b (y - z)) *
        (∫⁻ x, transitionKernel η d v ξ (Icc s t) s t x z ω *
          ENNReal.ofReal (Real.exp (g x))) * f z := by
  simp_rw [bridge_cut_mass hd hv hl hm hst hb ω _ y hf, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hme : Measurable (fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc s t) s t p.1 p.2 ω *
        ENNReal.ofReal (heatKernel b (y - p.2)) * f p.2 * ENNReal.ofReal (Real.exp (g p.1))) :=
    ((hk.mul (by unfold heatKernel; fun_prop)).mul (hf.comp measurable_snd)).mul
      (g.continuous.measurable.comp measurable_fst).exp.ennreal_ofReal
  rw [lintegral_lintegral_swap hme.aemeasurable]
  apply lintegral_congr
  intro z
  have hgk : Measurable (fun x => transitionKernel η d v ξ (Icc s t) s t x z ω *
      ENNReal.ofReal (Real.exp (g x))) :=
    (hk.comp (measurable_id.prodMk measurable_const)).mul g.continuous.measurable.exp.ennreal_ofReal
  rw [mul_comm (ENNReal.ofReal (heatKernel b (y - z))), mul_assoc,
    ← lintegral_mul_const _ hgk]
  exact lintegral_congr fun x => by ac_rfl

public theorem ae_smoothed_flow_exp (h : FlowBasic.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hst : s < t) (hb : 0 < b) (y : Plane) :
    ∀ᵐ ω ∂P, ∀ g : Height, IsPeriodic l g →
      (∫⁻ x, transitionKernel η d v ξ (Icc s t) s (t + b) x y ω *
        ENNReal.ofReal (Real.exp (g x))) =
        ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ s t g ω) y)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hplan := measurable_planar (η := η) hd hv hl hm s t
  have hsub : Icc s t ∩ Icc s (t + b) = Icc s t :=
    inter_eq_left.mpr (Icc_subset_Icc le_rfl (by linarith))
  filter_upwards [ae_planar_flow_exp (η := η) h hd hv hdl hlt hξ hst,
    (h η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.1] with ω he hp g hg
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := flow η d v ξ s t g ω)
    (hp g hg).1
  have hk := planar_section hplan ω
  have hcut := lintegral_swap_cut hk
    hst hb hd hv hl hm g y (hf := measurable_const (a := (1 : ℝ≥0∞))) (ω := ω)
  simp only [one_mul, mul_one] at hcut
  have hkernel (x : Plane) : transitionKernel η d v ξ (Icc s t) s (t + b) x y ω =
      ENNReal.ofReal (heatKernel (t + b - s) (y - x)) *
        ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t) X ω) ∂bridge s (t + b) x y := by
    rw [transitionKernel, hsub]
  simp_rw [hkernel]
  have hav := average_lintegral hb (flow η d v ξ s t g ω)
    (fun z => (le_abs_self _).trans (hC z)) y
  rw [hcut, ← hav]
  apply lintegral_congr_ae
  filter_upwards [he g hg] with z hz
  rw [hz]

end KPZ.Foundations.FlowMassProof

namespace KPZ.Foundations

open FlowMassProof HeightHeat FlowProof

public theorem flowMass_of (h : FlowBasic.Stmt) : FlowMass.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t b hst hb y
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hplan := measurable_planar (η := η) hd hv hl hm s t
  filter_upwards [ae_planar_flow_exp (η := η) h hd hv hdl hlt hξ hst] with ω he g hg f hf
  let F := smoothedHeight b (flow η d v ξ s t g ω) y
  let F₀ := smoothedHeight (t - s + b) g y
  rw [lintegral_maximiser hb (flow η d v ξ s t g ω) y hf, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, show smoothedHeight b (flow η d v ξ s t g ω) y - F₀ + -F = -F₀ by
      dsimp only [F]; ring]
  let J (x : Plane) := ∫⁻ X, f (X t) * ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)
    ∂bridge s (t + b) x y
  have hw := (Measurability.measurable_weight_path η hd hv hl hm measurableSet_Icc
    (Metric.isBounded_Icc s t) ω).ennreal_ofReal
  have hJ : Measurable J := by
    have H := Measurability.measurable_lintegral_bridge (Ω := Unit) s (t + b)
      (f := fun q => f (q.2 t) * ENNReal.ofReal (weight η d v ξ (Icc s t) q.2 ω))
      (((hf.comp (ContinuousMap.measurable_eval t)).mul hw).comp measurable_snd)
    exact H.comp (f := fun x : Plane => ((x, y), ()))
      ((measurable_id.prodMk (measurable_const (a := y))).prodMk
        (measurable_const (a := ())))
  have hk := planar_section hplan ω
  have hsplit := lintegral_swap_cut hk
    hst hb hd hv hl hm g y hf (ω := ω)
  have heq : (∫⁻ z, ENNReal.ofReal (heatKernel b (y - z)) *
      ENNReal.ofReal (Real.exp (flow η d v ξ s t g ω z)) * f z) =
      ∫⁻ x, ENNReal.ofReal (heatKernel (t - s + b) (y - x)) *
        ENNReal.ofReal (Real.exp (g x)) * J x := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (heatKernel b (y - z)) *
          (∫⁻ x, transitionKernel η d v ξ (Icc s t) s t x z ω *
            ENNReal.ofReal (Real.exp (g x))) * f z := by
        apply lintegral_congr_ae
        filter_upwards [he g hg] with z hz
        rw [hz]
      _ = _ := by
        rw [← hsplit]
        apply lintegral_congr
        intro x
        rw [show t - s + b = t + b - s by ring]
        exact mul_right_comm _ _ _
  rw [heq, lintegral_maximiser (show 0 < t - s + b by linarith) g y hJ]

end KPZ.Foundations
