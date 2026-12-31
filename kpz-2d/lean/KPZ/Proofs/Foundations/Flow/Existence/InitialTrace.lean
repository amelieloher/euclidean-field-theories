module

public import KPZ.Proofs.Foundations.Flow.Existence.InitialHeat
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Existence.InitialNoise
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The initial trace along a deterministic sequence

In the bridge formula from Section 8.2, recenter the start
point around the fixed endpoint. The heat law and the centred bridge law
then do not depend on that endpoint. Integrating the uniform weight-error
bound gives convergence of the initial trace along a summable time sequence.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Foundations.FlowExistence

open HeightHeat

private noncomputable def heatLaw (τ : ℝ) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (heatKernel τ x)

private theorem measurable_heatKernel (τ : ℝ) : Measurable (heatKernel τ) := by
  unfold heatKernel
  fun_prop

private theorem heatLaw_prob {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (heatLaw τ) := by
  constructor
  rw [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (heatKernel τ) volume := by
    refine (kernel_integrable hτ (0 : Plane)).congr (Eventually.of_forall fun x => ?_)
    change heatKernel τ (0 - x) = heatKernel τ x
    simp only [heatKernel, zero_sub, norm_neg]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (kernel_pos hτ x).le)]
  have H := kernel_mass hτ (0 : Plane)
  simp only [zero_sub, heatKernel, norm_neg] at H
  simp only [heatKernel, H, ENNReal.ofReal_one]

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}

private noncomputable def mixedWeight (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (s t : ℝ) (x : Plane) (p : Plane × C(unitInterval, Plane)) (ω : Ω) : ℝ :=
  weight η d v ξ (Icc s t) (bridgePath s t (x + p.1) x p.2) ω

private theorem measurable_mixedWeight (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (x : Plane) :
    Measurable (Function.uncurry (mixedWeight η d v ξ s t x)) := by
  let E := Plane × C(unitInterval, Plane)
  let J (p : E) := ((x + p.1, x), p.2)
  have hz : Measurable (fun p : E => x + p.1) := measurable_fst.const_add x
  have hJ : Measurable J := (hz.prodMk measurable_const).prodMk measurable_snd
  have hX : Measurable (fun p : E => bridgePath s t (x + p.1) x p.2) := by
    change Measurable ((fun p : (Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s t p.1.1 p.1.2 p.2) ∘ J)
    exact (Measurability.measurable_bridgePath s t).comp hJ
  have hw : Measurable (fun p : Path × Ω => weight η d v ξ (Icc s t) p.1 p.2) :=
    Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry
      measurableSet_Icc (Metric.isBounded_Icc s t)
  let j (p : E × Ω) := (bridgePath s t (x + p.1.1) x p.1.2, p.2)
  have hj : Measurable j := (hX.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : Path × Ω => weight η d v ξ (Icc s t) p.1 p.2) ∘ j)
  exact hw.comp hj

private theorem evolve_mass_mixed (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (hst : s < t) (h : Height) (ω : Ω) (x : Plane) :
    evolve η d v ξ s t h ω x =
      Real.log (∫⁻ p, ENNReal.ofReal (mixedWeight η d v ξ s t x p ω * Real.exp (h (x + p.1)))
        ∂((heatLaw (t - s)).prod stdBridge)).toReal := by
  let E := Plane × C(unitInterval, Plane)
  let w (p : E) := mixedWeight η d v ξ s t x p ω
  let f (z : Plane) := Real.exp (h (x + z))
  let μ := heatLaw (t - s)
  let : IsProbabilityMeasure μ := heatLaw_prob (sub_pos.mpr hst)
  have hw : Measurable w := by
    exact Measurable.of_uncurry_right
      (f := fun (p : Plane × C(unitInterval, Plane)) (ω : Ω) => mixedWeight η d v ξ s t x p ω)
      (measurable_mixedWeight hd hv hl hξ x)
  have ha : Measurable (fun z : Plane => x + z) := measurable_id.const_add x
  have hf : Measurable f := (h.continuous.measurable.comp ha).exp
  have hF : Measurable (fun p : E => ENNReal.ofReal (w p * f p.1)) :=
    (hw.mul (hf.comp measurable_fst)).ennreal_ofReal
  have hpath : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)) :=
    (Measurability.measurable_weight_path η hd hv hl hξ.measurable_uncurry measurableSet_Icc
      (Metric.isBounded_Icc s t) ω).ennreal_ofReal
  unfold evolve
  rw [ite_eq_left hst]
  congr 2
  change _ = ∫⁻ p, ENNReal.ofReal (w p * f p.1) ∂(μ.prod stdBridge)
  rw [lintegral_prod _ hF.aemeasurable]
  have hm : Measurable (fun z => ∫⁻ b, ENNReal.ofReal (w (z, b) * f z) ∂stdBridge) :=
    hF.lintegral_prod_right'
  have hDensity := lintegral_withDensity_eq_lintegral_mul (volume : Measure Plane)
    (measurable_heatKernel (t - s)).ennreal_ofReal hm
  change _ = ∫⁻ z, (∫⁻ b, ENNReal.ofReal (w (z, b) * f z) ∂stdBridge)
    ∂(volume.withDensity fun z => ENNReal.ofReal (heatKernel (t - s) z))
  rw [hDensity]
  let J (y : Plane) := transitionKernel η d v ξ (Icc s t) s t y x ω * ENNReal.ofReal (Real.exp (h y))
  change (∫⁻ y : Plane, J y) = _
  rw [← lintegral_add_right_eq_self J x]
  apply lintegral_congr
  intro z
  have hpair : Measurable (fun b : C(unitInterval, Plane) => ((z + x, x), b)) :=
    measurable_const.prodMk measurable_id
  have hX : Measurable (fun b : C(unitInterval, Plane) => bridgePath s t (z + x) x b) := by
    change Measurable ((fun p : (Plane × Plane) × C(unitInterval, Plane) =>
      bridgePath s t p.1.1 p.1.2 p.2) ∘ fun b => ((z + x, x), b))
    exact (Measurability.measurable_bridgePath s t).comp hpair
  simp only [J, transitionKernel, inter_self, bridge, lintegral_map' hpath.aemeasurable hX.aemeasurable]
  have hshift : heatKernel (t - s) (x - (z + x)) = heatKernel (t - s) z := by
    rw [add_comm z x, sub_add_cancel_left]
    simp only [heatKernel, norm_neg]
  rw [hshift, mul_assoc]
  congr 1
  have hzb : Measurable (fun b : C(unitInterval, Plane) => (z, b)) :=
    measurable_const.prodMk measurable_id
  have hwm : Measurable (fun b : C(unitInterval, Plane) => ENNReal.ofReal (w (z, b))) := by
    have H : Measurable (w ∘ fun b : C(unitInterval, Plane) => (z, b)) := hw.comp hzb
    exact H.ennreal_ofReal
  rw [add_comm z x]
  change ((∫⁻ b, ENNReal.ofReal (w (z, b)) ∂stdBridge) * ENNReal.ofReal (f z)) =
    ∫⁻ b, ENNReal.ofReal (w (z, b) * f z) ∂stdBridge
  rw [← lintegral_mul_const _ hwm]
  apply lintegral_congr
  intro b
  exact (ENNReal.ofReal_mul (show 0 ≤ w (z, b) from Real.exp_nonneg _)).symm

private theorem mean_mixed_unweighted {τ : ℝ} (hτ : 0 < τ) (h : Height) (x : Plane) :
    ∫ p : Plane × C(unitInterval, Plane), Real.exp (h (x + p.1)) ∂((heatLaw τ).prod stdBridge) =
      heatAverage τ (fun y => Real.exp (h y)) x := by
  let : IsProbabilityMeasure (heatLaw τ) := heatLaw_prob hτ
  rw [integral_fun_fst (f := fun z : Plane => Real.exp (h (x + z))), probReal_univ, one_smul,
    heatLaw, integral_withDensity_eq_integral_toReal_smul (measurable_heatKernel τ).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (kernel_pos hτ _).le, smul_eq_mul]
  let J (y : Plane) := heatKernel τ (x - y) * Real.exp (h y)
  change _ = ∫ y, J y
  rw [← integral_add_right_eq_self J x]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change heatKernel τ y * Real.exp (h (x + y)) =
      heatKernel τ (x - (y + x)) * Real.exp (h (y + x))
    rw [add_comm y x, sub_add_cancel_left]
    simp only [heatKernel, norm_neg]

private theorem mixed_error_estimate (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (hst : s < t) (h : Height) (ω : Ω) (x : Plane)
    {B : ℝ} (hB : ∀ y, |h y| ≤ B) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (herror : (∫⁻ p, ENNReal.ofReal |mixedWeight η d v ξ s t x p ω - 1|
      ∂((heatLaw (t - s)).prod stdBridge)) ≤ R) :
    ‖Real.exp (evolve η d v ξ s t h ω x) - heatAverage (t - s) (fun y => Real.exp (h y)) x‖ ≤
      Real.exp B * R.toReal := by
  let μ := (heatLaw (t - s)).prod stdBridge
  let : IsProbabilityMeasure (heatLaw (t - s)) := heatLaw_prob (sub_pos.mpr hst)
  let w (p : Plane × C(unitInterval, Plane)) := mixedWeight η d v ξ s t x p ω
  let f (p : Plane × C(unitInterval, Plane)) := Real.exp (h (x + p.1))
  have hwm : Measurable w := by
    exact Measurable.of_uncurry_right
      (f := fun (p : Plane × C(unitInterval, Plane)) (ω : Ω) => mixedWeight η d v ξ s t x p ω)
      (measurable_mixedWeight hd hv hl hξ x)
  have ha : Measurable (fun p : Plane × C(unitInterval, Plane) => x + p.1) :=
    measurable_fst.const_add x
  have hfm : Measurable f := (h.continuous.measurable.comp ha).exp
  have hfB (p) : ‖f p‖ ≤ Real.exp B :=
    (Real.norm_of_nonneg (Real.exp_nonneg _)).trans_le
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  have hfI : Integrable f μ :=
    Integrable.of_bound hfm.aestronglyMeasurable (Real.exp B) (Eventually.of_forall hfB)
  have hwI : Integrable (fun p => w p - 1) μ := by
    refine ⟨(hwm.sub_const 1).aestronglyMeasurable, ?_⟩
    simp_rw [hasFiniteIntegral_iff_norm, Real.norm_eq_abs]
    exact herror.trans_lt (lt_top_iff_ne_top.mpr hR)
  have hdiff : Integrable (fun p => (w p - 1) * f p) μ := by
    refine (hwI.norm.const_mul (Real.exp B)).mono' ((hwm.sub_const 1).mul hfm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      change ‖(w p - 1) * f p‖ ≤ Real.exp B * ‖w p - 1‖
      rw [norm_mul, mul_comm (Real.exp B)]
      exact mul_le_mul_of_nonneg_left (hfB p) (norm_nonneg _)
  have hG : Integrable (fun p => w p * f p) μ := by
    convert hdiff.add hfI using 1
    funext p
    change w p * f p = (w p - 1) * f p + f p
    ring
  have hpos (p) : 0 < w p * f p := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hP : 0 < ∫ p, w p * f p ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun p => (hpos p).le) hG).2
    rw [show Function.support (fun p => w p * f p) = univ from
      eq_univ_of_forall (fun p => (hpos p).ne'), measure_univ]
    exact zero_lt_one
  rw [evolve_mass_mixed hd hv hl hξ hst h ω x]
  change ‖Real.exp (Real.log (∫⁻ p, ENNReal.ofReal (w p * f p) ∂μ).toReal) -
      heatAverage (t - s) (fun y => Real.exp (h y)) x‖ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall fun p => (hpos p).le),
    ENNReal.toReal_ofReal hP.le, Real.exp_log hP, ← mean_mixed_unweighted (sub_pos.mpr hst), ← integral_sub hG hfI]
  have hwB : (∫ p, ‖w p - 1‖ ∂μ) ≤ R.toReal := by
    have H := ENNReal.toReal_mono hR herror
    simp_rw [Real.norm_eq_abs] at *
    change (∫⁻ p, ENNReal.ofReal |w p - 1| ∂μ).toReal ≤ R.toReal at H
    change (∫ p, |w p - 1| ∂μ) ≤ R.toReal
    have HI : Integrable (fun p => |w p - 1|) μ := by
      simpa only [Real.norm_eq_abs] using hwI.norm
    rw [← ofReal_integral_eq_lintegral_ofReal HI (Eventually.of_forall fun _ => abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at H
    exact H
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun p => w p * f p - f p) μ := hG.sub hfI
  refine (integral_mono hi.norm (hwI.norm.const_mul (Real.exp B)) ?_).trans ?_
  · intro p
    change ‖w p * f p - f p‖ ≤ Real.exp B * ‖w p - 1‖
    rw [show w p * f p - f p = (w p - 1) * f p by ring, norm_mul, mul_comm (Real.exp B)]
    exact mul_le_mul_of_nonneg_left (hfB p) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hwB (Real.exp_nonneg _)

variable [IsProbabilityMeasure P]

private theorem exists_mixed_error_envelope (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ C ≥ 0, ∀ s t : ℝ, s < t → t - s ≤ 1 → ∃ R : Ω → ℝ≥0∞, Measurable R ∧
      (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal (C * Real.sqrt (t - s)) ∧
      ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h → ∀ B : ℝ, (∀ x, |h x| ≤ B) → ∀ x,
        ‖Real.exp (flow η d v ξ s t h ω x) - heatAverage (t - s) (fun y => Real.exp (h y)) x‖ ≤
          Real.exp B * (R ω).toReal := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hlr := ENNReal.toReal_pos hl.ne' hlt.ne
  let R₀ := max 1 ‖Primitive.plane.symm.toContinuousLinearMap‖ * l.toReal
  have hR₀ : 0 < R₀ := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hlr
  let L := 2 * R₀
  let o : Fin 2 → ℝ := fun _ => R₀
  let x (n : ℕ) := torusRep l (denseSeq Plane n)
  let z (n : ℕ) := Primitive.plane.symm (x n) + o
  have hz (n : ℕ) : z n ∈ Icc 0 (fun _ => L) := by
    have H (i : Fin 2) : |Primitive.plane.symm (x n) i| ≤ R₀ :=
      (norm_le_pi_norm (Primitive.plane.symm (x n)) i).trans
        ((Primitive.plane.symm.toContinuousLinearMap.le_opNorm (x n)).trans
          (mul_le_mul (le_max_right _ _) (Tools.norm_torusRep_le hl hlt _) (norm_nonneg _) (by positivity)))
    constructor <;> intro i
    · change 0 ≤ Primitive.plane.symm (x n) i + R₀
      linarith only [(abs_le.mp (H i)).1]
    · change Primitive.plane.symm (x n) i + R₀ ≤ 2 * R₀
      linarith only [(abs_le.mp (H i)).2]
  have hxz (n : ℕ) : Primitive.plane (z n - o) = x n := by
    simp only [z, add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨C, hC⟩ := exists_lintegral_sup_weight_error (l := l) η hd hv hl (L := L) (by dsimp [L]; positivity)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro s t hst hshort
  let μ := (heatLaw (t - s)).prod stdBridge
  let : IsProbabilityMeasure (heatLaw (t - s)) := heatLaw_prob (sub_pos.mpr hst)
  let E := Plane × C(unitInterval, Plane)
  let F (p : E × Ω) := ⨆ n, ENNReal.ofReal |mixedWeight η d v ξ s t (x n) p.1 p.2 - 1|
  let R (ω : Ω) := ∫⁻ p, F (p, ω) ∂μ
  have hFm : Measurable F := Measurable.iSup fun n =>
    (continuous_abs.measurable.comp
      ((measurable_mixedWeight (η := η) (s := s) (t := t) hd hv hl hξ.toIsWhiteNoise (x n)).sub_const 1)).ennreal_ofReal
  have hm : Measurable R := hFm.lintegral_prod_left'
  have hR : (∫⁻ ω, R ω ∂P) ≤ ENNReal.ofReal (max C 0 * Real.sqrt (t - s)) := by
    rw [← lintegral_prod_symm _ hFm.aemeasurable, lintegral_prod _ hFm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : E, ENNReal.ofReal (C * Real.sqrt (t - s)) ∂μ := by
        apply lintegral_mono
        intro p
        simpa only [F, mixedWeight, hxz, add_comm p.1] using hC P ξ hξ hst hshort p.1 p.2 o z hz
      _ ≤ _ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨R, hm, hR, ?_⟩
  have hb := h3 η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le
  filter_upwards [ae_lt_top hm (hR.trans_lt ENNReal.ofReal_lt_top).ne,
    ae_all_iff.2 (fun n => hb.2.2.2.1 (x n)), hb.2.2.1] with ω hRfin hEq hper h hh B hB y
  let g (y : Plane) := heatAverage (t - s) (fun x => Real.exp (h x)) y
  have hg : Continuous g := (heatAverage_contDiff (sub_pos.mpr hst) h.continuous.measurable.exp
    (B := Real.exp B) (fun y => by rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB y)))).continuous
  have hp := heatAverage_periodic (t - s) (g := fun y => Real.exp (h y))
    (fun a ha y => congrArg Real.exp (hh a ha y))
  have hflow := (hper h hh).1
  have hcl : IsClosed {y : Plane | ‖Real.exp (flow η d v ξ s t h ω y) - g y‖ ≤ Real.exp B * (R ω).toReal} :=
    isClosed_le (((Real.continuous_exp.comp (flow η d v ξ s t h ω).continuous).sub hg).norm) continuous_const
  refine (denseRange_denseSeq Plane).induction_on y hcl fun n => ?_
  have hrep := hflow _ (WeightAux.torusRep_sub_mem l (denseSeq Plane n)) (denseSeq Plane n)
  have hrep' := hp _ (WeightAux.torusRep_sub_mem l (denseSeq Plane n)) (denseSeq Plane n)
  rw [add_sub_cancel] at hrep hrep'
  change ‖Real.exp (flow η d v ξ s t h ω (denseSeq Plane n)) - g (denseSeq Plane n)‖ ≤ _
  change ‖Real.exp (flow η d v ξ s t h ω (denseSeq Plane n)) -
    heatAverage (t - s) (fun y => Real.exp (h y)) (denseSeq Plane n)‖ ≤ _
  rw [← hrep, ← hrep', hEq n h hh]
  exact mixed_error_estimate hd hv hl hξ.toIsWhiteNoise hst h ω (x n) hB hRfin.ne
    (lintegral_mono fun p => le_iSup (fun n => ENNReal.ofReal |mixedWeight η d v ξ s t (x n) p ω - 1|) n)

private theorem norm_sub_lt_of_exp_sub_lt {B ε a b : ℝ} (hε : 0 < ε) (hb : -B ≤ b)
    (he : ‖Real.exp a - Real.exp b‖ <
      Real.exp (-B) * min (Real.exp ε - 1) (1 - Real.exp (-ε))) : ‖a - b‖ < ε := by
  rw [Real.norm_eq_abs, abs_lt]
  rw [Real.norm_eq_abs, abs_lt] at he
  constructor
  · have H : Real.exp b * (1 - Real.exp (-ε)) ≤ Real.exp b - Real.exp (b - ε) := by
      rw [Real.exp_sub]
      have h := Real.exp_neg ε
      rw [h, div_eq_mul_inv]
      ring_nf
      exact le_rfl
    have H₀ : 0 ≤ 1 - Real.exp (-ε) := by
      rw [sub_nonneg, ← Real.exp_zero, Real.exp_le_exp]
      linarith
    have H₁ := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) H₀)
    have H₂ := mul_le_mul_of_nonneg_left (min_le_right (Real.exp ε - 1) (1 - Real.exp (-ε))) (Real.exp_nonneg (-B))
    have hlt : Real.exp (b - ε) < Real.exp a := by linarith only [he.1, H, H₁, H₂]
    have := Real.exp_lt_exp.mp hlt
    linarith only [this]
  · have H : Real.exp b * (Real.exp ε - 1) ≤ Real.exp (b + ε) - Real.exp b := by
      rw [Real.exp_add]
      ring_nf
      exact le_rfl
    have H₀ : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
    have H₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) H₀
    have H₂ := mul_le_mul_of_nonneg_left (min_le_left (Real.exp ε - 1) (1 - Real.exp (-ε))) (Real.exp_nonneg (-B))
    have hlt : Real.exp a < Real.exp (b + ε) := by linarith only [he.2, H, H₁, H₂]
    have := Real.exp_lt_exp.mp hlt
    linarith only [this]

/-- At the times with durations (4^{-n}), every almost surely periodic initial height
has its initial trace almost surely in the uniform norm. -/
public theorem ae_uniform_initial_trace (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (s : ℝ) (h : Ω → Height)
    (hh : ∀ᵐ ω ∂P, IsPeriodic l (h ω)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Plane,
      ‖flow η d v ξ s (s + (1 / 4 : ℝ) ^ n) (h ω) ω x - h ω x‖ < ε := by
  let τ (n : ℕ) := (1 / 4 : ℝ) ^ n
  let t (n : ℕ) := s + τ n
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have ht (n : ℕ) : s < t n := lt_add_of_pos_right _ (hτ n)
  have hdiff (n : ℕ) : t n - s = τ n := by dsimp [t]; ring
  have ht₁ (n : ℕ) : t n - s ≤ 1 := by rw [hdiff]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hltau : Tendsto τ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨C, hC, hR⟩ := exists_mixed_error_envelope (η := η) h3 hd hv hdl hlt hξ
  choose R hRm hRint hRbound using fun n => hR s (t n) (ht n) (ht₁ n)
  have htotal : (∫⁻ ω, ∑' n, R n ω ∂P) < ⊤ := by
    rw [lintegral_tsum fun n => (hRm n).aemeasurable]
    refine (ENNReal.tsum_le_tsum hRint).trans_lt ?_
    have hs (n : ℕ) : Real.sqrt (t n - s) = (1 / 2 : ℝ) ^ n := by
      rw [hdiff]
      change Real.sqrt ((1 / 4 : ℝ) ^ n) = _
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul,
        Real.sqrt_sq (by positivity)]
    simp_rw [hs, ENNReal.ofReal_mul hC, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr (by norm_num))
  filter_upwards [ae_lt_top (Measurable.tsum hRm) htotal.ne, ae_all_iff.2 hRbound, hh] with ω hfin hest hp ε hε
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hp
  let f (x : Plane) := Real.exp (h ω x)
  have hf : Continuous f := Real.continuous_exp.comp (h ω).continuous
  have hfB (x) : |f x| ≤ Real.exp B := by rw [Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB x))
  obtain ⟨V, hVc, hV0, hV⟩ := exists_heat_extension hf hfB
  have hVt : Tendsto (V ∘ τ) atTop (𝓝 (V 0)) := (hVc.continuousAt.tendsto).comp hltau
  let K := Metric.closedBall (0 : Plane) l.toReal
  have hc := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hVt) K (isCompact_closedBall _ _)
  let e := Real.exp (-B) * min (Real.exp ε - 1) (1 - Real.exp (-ε))
  have he₀ : 0 < e := by
    exact mul_pos (Real.exp_pos _) (lt_min (sub_pos.mpr (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hε))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))))
  have hRlim : Tendsto (fun n => Real.exp B * (R n ω).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne)).const_mul (Real.exp B)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc (e / 2) (by positivity),
    hRlim.eventually_lt_const (show 0 < e / 2 by positivity)] with n hVn hRn x
  have hheat : ‖heatAverage (τ n) f x - f x‖ < e / 2 := by
    have hfx : IsPeriodic l f := fun a ha x => congrArg Real.exp (hp a ha x)
    have hHx := heatAverage_periodic (τ n) hfx
    have hx : torusRep l x ∈ K := by
      change dist (torusRep l x) 0 ≤ _
      rw [dist_zero_right]
      exact Tools.norm_torusRep_le hl hlt x
    have H := hVn _ hx
    rw [dist_comm, dist_eq_norm, Function.comp_apply, congrFun (hV (τ n) (hτ n)), congrFun hV0] at H
    have he₁ := hHx _ (WeightAux.torusRep_sub_mem l x) x
    have he₂ := hfx _ (WeightAux.torusRep_sub_mem l x) x
    rw [add_sub_cancel] at he₁ he₂
    rwa [he₁, he₂] at H
  have hF := hest n (h ω) hp B hB x
  change ‖Real.exp (flow η d v ξ s (t n) (h ω) ω x) - heatAverage (t n - s) f x‖ ≤ _ at hF
  rw [hdiff] at hF
  apply norm_sub_lt_of_exp_sub_lt hε (b := h ω x) ((abs_le.mp (hB x)).1)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (Real.exp (flow η d v ξ s (t n) (h ω) ω x)) (heatAverage (τ n) f x) (f x)
  change ‖Real.exp (flow η d v ξ s (t n) (h ω) ω x) - f x‖ < e
  exact htri.trans_lt (by linarith only [hF, hRn, hheat])

end KPZ.Foundations.FlowExistence
