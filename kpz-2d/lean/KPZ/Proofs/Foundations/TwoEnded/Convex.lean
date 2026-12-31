module

public import KPZ.Statements.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Forms
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.MeanInequalities
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# Convexity and the continuous two-ended height

The outer heat kernels become exponential tilts after multiplication by the endpoint
quadratic. Hölder gives convexity of the finite domain and of the logarithm on that domain.
Source: Section 8.3.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace
open TopologicalSpace

noncomputable section

private abbrev Endpoints := Plane × Plane

private theorem quadratic_convex {T : ℝ} (hT : 2 ≤ T) :
    ConvexOn ℝ univ fun z : Endpoints =>
      Real.log (heatKernel T (z.2 - z.1)) + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2 := by
  have hpos : 0 < T := by linarith
  have hc : 0 ≤ 1 / 4 - 1 / (2 * T) := by
    have hh : 1 / (2 * T) ≤ (1 : ℝ) / 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    linarith
  let L : Endpoints →ₗ[ℝ] Plane := LinearMap.fst ℝ Plane Plane + LinearMap.snd ℝ Plane Plane
  let M : Endpoints →ₗ[ℝ] Plane := LinearMap.snd ℝ Plane Plane - LinearMap.fst ℝ Plane Plane
  have hs : ConvexOn ℝ univ (fun z : Plane => ‖z‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (convexOn_univ_norm.2
      (mem_univ x) (mem_univ y) ha hb hab) 2).trans
      ((convexOn_pow (𝕜 := ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
  have hL : ConvexOn ℝ univ (fun z => ‖L z‖ ^ 2) := by
    simpa only [preimage_univ, Function.comp_def] using hs.comp_linearMap L
  have hM : ConvexOn ℝ univ (fun z => ‖M z‖ ^ 2) := by
    simpa only [preimage_univ, Function.comp_def] using hs.comp_linearMap M
  refine (((hL.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add (hM.smul hc)).add_const
    (Real.log (2 * Real.pi * T)⁻¹)).congr ?_
  intro z _
  change (1 / 4) * ‖z.1 + z.2‖ ^ 2 + (1 / 4 - 1 / (2 * T)) * ‖z.2 - z.1‖ ^ 2 +
      Real.log (2 * Real.pi * T)⁻¹ =
        Real.log (heatKernel T (z.2 - z.1)) + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2
  rw [KPZ.log_heatKernel_inv hpos, norm_add_sq_real, norm_sub_sq_real, real_inner_comm z.2 z.1]
  ring

private theorem dense_convex_eq_univ {A : Set Endpoints} (hA : Convex ℝ A)
    (hd : Dense A) : A = univ := by
  have hspan : affineSpan ℝ A = ⊤ := by
    apply top_le_iff.mp
    intro z _
    exact closure_minimal (subset_affineSpan ℝ A)
      (affineSpan ℝ A).closed_of_finiteDimensional (hd z)
  have hi := hA.interior_closure_eq_interior_of_nonempty_interior
    (hA.interior_nonempty_iff_affineSpan_eq_top.mpr hspan)
  rw [hd.closure_eq, interior_univ] at hi
  exact eq_univ_of_univ_subset (hi ▸ interior_subset)

private def tilt (z u : Endpoints) : ℝ := ⟪z.1, u.1⟫_ℝ + ⟪z.2, u.2⟫_ℝ

private theorem measurable_tilt (z : Endpoints) :
    Measurable (fun u => ENNReal.ofReal (Real.exp (tilt z u))) := by
  unfold tilt
  fun_prop

private theorem tilt_combo (x y u : Endpoints) (a b : ℝ) :
    tilt (a • x + b • y) u = a * tilt x u + b * tilt y u := by
  change ⟪a • x.1 + b • y.1, u.1⟫_ℝ + ⟪a • x.2 + b • y.2, u.2⟫_ℝ = _
  simp only [tilt, inner_add_left, real_inner_smul_left]
  ring

private def tiltedMass (μ : Measure Endpoints) (z : Endpoints) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (tilt z u)) ∂μ

private theorem tiltedMass_combo (μ : Measure Endpoints) (x y : Endpoints) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tiltedMass μ (a • x + b • y) ≤ tiltedMass μ x ^ a * tiltedMass μ y ^ b := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (measurable_tilt x).aemeasurable
    (measurable_tilt y).aemeasurable ha hb hab
  refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) h
  rw [tilt_combo, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_comm a, mul_comm b, Real.exp_mul, Real.exp_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]

private theorem log_tiltedMass_convex {μ : Measure Endpoints}
    (hp : ∀ z, 0 < tiltedMass μ z) (hf : ∀ z, tiltedMass μ z < ⊤) :
    ConvexOn ℝ univ fun z => Real.log (tiltedMass μ z).toReal := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hpos z := ENNReal.toReal_pos (hp z).ne' (hf z).ne
  have hpow (z : Endpoints) (p : ℝ) (hp : 0 ≤ p) : tiltedMass μ z ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp (hf z).ne
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top (hpow x a ha) (hpow y b hb)).ne
    (tiltedMass_combo μ x y ha hb hab)
  have hl := Real.log_le_log (hpos _) h
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne' (Real.rpow_pos_of_pos (hpos y) b).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos y)] at hl

private theorem heat_tilt (x u : Plane) :
    heatKernel 1 (u - x) * Real.exp (‖x‖ ^ 2 / 2) =
      heatKernel 1 u * Real.exp ⟪x, u⟫_ℝ := by
  unfold heatKernel
  simp only [mul_assoc, ← Real.exp_add, norm_sub_sq_real, real_inner_comm u x]
  congr 2
  ring

private theorem tilted_representation {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ} (ω : Ω)
    (hK : Measurable (fun u : Endpoints => transitionKernel η d v ξ
      (Icc (s + 1) (t - 1)) (s + 1) (t - 1) u.1 u.2 ω))
    (hform : ∀ x y, ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      twoEndedMass η d v ξ s t x y ω =
        ∫⁻ u, ∫⁻ w, ENNReal.ofReal (heatKernel 1 (u - x)) *
          transitionKernel η d v ξ (Icc (s + 1) (t - 1)) (s + 1) (t - 1) u w ω *
          ENNReal.ofReal (heatKernel 1 (y - w))) :
    ∃ μ : Measure Endpoints, ∀ z : Endpoints, tiltedMass μ z =
      (ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
        twoEndedMass η d v ξ s t z.1 z.2 ω) *
        ENNReal.ofReal (Real.exp ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2)) := by
  let K (u : Endpoints) := transitionKernel η d v ξ (Icc (s + 1) (t - 1))
    (s + 1) (t - 1) u.1 u.2 ω
  let H (u : Plane) := ENNReal.ofReal (heatKernel 1 u)
  have hH : Measurable H := by unfold H heatKernel; fun_prop
  let g (u : Endpoints) := H u.1 * K u * H u.2
  have hg : Measurable g := (((hH.comp measurable_fst).mul hK).mul (hH.comp measurable_snd))
  refine ⟨(volume.prod volume).withDensity g, fun z => ?_⟩
  let F (u : Endpoints) := H (u.1 - z.1) * K u * H (z.2 - u.2)
  have hF : Measurable F := (((hH.comp (measurable_fst.sub_const _)).mul hK).mul
    (hH.comp (measurable_snd.const_sub _)))
  rw [tiltedMass, lintegral_withDensity_eq_lintegral_mul _ hg (measurable_tilt z),
    hform, ← lintegral_prod _ hF.aemeasurable,
    ← lintegral_mul_const _ hF]
  refine lintegral_congr fun u => ?_
  have hsym : H (z.2 - u.2) = H (u.2 - z.2) := by
    unfold H heatKernel
    rw [norm_sub_rev]
  have htilt (x w : Plane) :
      H (w - x) * ENNReal.ofReal (Real.exp (‖x‖ ^ 2 / 2)) =
        H w * ENNReal.ofReal (Real.exp ⟪x, w⟫_ℝ) := by
    unfold H
    rw [← ENNReal.ofReal_mul (KPZ.Foundations.HeightHeat.kernel_pos one_pos _).le,
      ← ENNReal.ofReal_mul (KPZ.Foundations.HeightHeat.kernel_pos one_pos _).le, heat_tilt]
  dsimp only [Pi.mul_apply, g, F]
  rw [hsym, tilt, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    add_div, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    _ = (H u.1 * ENNReal.ofReal (Real.exp ⟪z.1, u.1⟫_ℝ)) * K u *
        (H u.2 * ENNReal.ofReal (Real.exp ⟪z.2, u.2⟫_ℝ)) := by ac_rfl
    _ = _ := by rw [← htilt, ← htilt]; ac_rfl

private theorem zero_middle {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (ξ : NoiseSpace l → Ω → ℝ) (s : ℝ) (x y : Plane) (ω : Ω) :
    twoEndedMass η d v ξ s (s + 2) x y ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
  have hI : Icc (s + 1) (s + 2 - 1) ∩ Icc s (s + 2) = {s + 1} := by
    rw [show s + 2 - 1 = s + 1 by ring, Icc_self, inter_eq_left]
    exact singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
  have hz (X : Path) : pathProfile η d v l {s + 1} X = 0 := by
    have h := Profile.inner_profile η hd hv hl (measurableSet_singleton (s + 1))
      (by simp) (measurableSet_singleton (s + 1)) (by simp) X X
    rw [inter_self] at h
    simpa using h
  rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  simp only [hI, weight, hz, measure_singleton, ENNReal.toReal_zero, mul_zero,
    zero_div, sub_zero, lintegral_const, measure_univ, mul_one]

/-- The two-ended height is a measurable continuous version, with the endpoint convexity
from the free unit of heat flow at each end. -/
public theorem twoEndedConvex : TwoEndedConvex.Stmt := by
  classical
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst
  have hs : s < t := by linarith
  let I := Icc (s + 1) (t - 1)
  let M (z : Endpoints) := twoEndedMass η d v ξ s t z.1 z.2
  have hm (z : Endpoints) : Measurable (M z) :=
    ((measurability η d v l hd hv hdl Ω P ξ hξ s t hs).2 I measurableSet_Icc).2.2
      (Measure.dirac z) inferInstance |>.1
  have hmean (z : Endpoints) := massMeanOne η d v l hd hv hdl Ω P ξ hξ
    I measurableSet_Icc s t hs (Measure.dirac z) inferInstance
  have hpos (z : Endpoints) (ω : Ω) : 0 < M z ω := hmean z |>.1 ω
  have hae (z : Endpoints) : ∀ᵐ ω ∂P, M z ω ≠ ⊤ :=
    (ae_lt_top (hm z) ((hmean z).2.trans_ne ENNReal.one_ne_top)).mono fun _ h => h.ne
  let Good := {ω | ∀ z, M z ω ≠ ⊤}
  have hgood : MeasurableSet Good ∧ ∀ᵐ ω ∂P, ω ∈ Good := by
    rcases hst.eq_or_lt with rfl | h
    · have he : Good = univ := by
        apply eq_univ_of_forall
        intro ω z
        rw [show M z ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) from
          zero_middle η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl) ξ s z.1 z.2 ω]
        exact ENNReal.ofReal_ne_top
      rw [he]
      exact ⟨MeasurableSet.univ, ae_of_all _ fun _ => mem_univ _⟩
    · have hfinite (ω : Ω) : Convex ℝ {z | M z ω ≠ ⊤} := by
        have hK := (((measurability η d v l hd hv hdl Ω P ξ hξ (s + 1) (t - 1)
          (by linarith)).2 I measurableSet_Icc).2.1).comp
          (measurable_id.prodMk (measurable_const (a := ω)))
        obtain ⟨μ, hμ⟩ := tilted_representation η ω hK
          (fun x y => twoEndedForms η d v l hd hv hdl Ω P ξ hξ s t h x y ω)
        have hiff (z : Endpoints) : M z ω ≠ ⊤ ↔ tiltedMass μ z < ⊤ := by
          rw [hμ, ENNReal.mul_lt_top_iff, ENNReal.mul_lt_top_iff]
          have hheat := KPZ.Foundations.HeightHeat.kernel_pos (show 0 < t - s by linarith) (z.2 -
            z.1)
          have hmpos : 0 < twoEndedMass η d v ξ s t z.1 z.2 ω := hpos z ω
          simp [not_le.mpr hheat, hmpos.ne', not_le.mpr (Real.exp_pos _),
            lt_top_iff_ne_top, M]
        refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => (hiff _).2 ?_
        exact (tiltedMass_combo μ x y ha.le hb.le hab).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha.le ((hiff _).1 hx).ne)
            (ENNReal.rpow_lt_top_of_nonneg hb.le ((hiff _).1 hy).ne))
      let D := denseSeq Endpoints
      have he : Good = ⋂ n, {ω | M (D n) ω ≠ ⊤} := by
        ext ω
        simp only [Good, mem_ofPred_eq, mem_iInter]
        refine ⟨fun h n => h (D n), fun h z => ?_⟩
        have hD : Dense {z | M z ω ≠ ⊤} :=
          (denseRange_denseSeq Endpoints).mono (range_subset_iff.mpr h)
        have hu := dense_convex_eq_univ (hfinite ω) hD
        exact show z ∈ {z | M z ω ≠ ⊤} from hu ▸ mem_univ z
      rw [he]
      refine ⟨MeasurableSet.iInter fun n => ((hm (D n)) (measurableSet_singleton ⊤)).compl, ?_⟩
      simpa only [mem_iInter, mem_ofPred_eq] using ae_all_iff.2 (fun n => hae (D n))
  have hmem (ω : Ω) : (∀ x y, twoEndedMass η d v ξ s t x y ω ≠ ⊤) ↔ ω ∈ Good :=
    ⟨fun h z => h z.1 z.2, fun h x y => h (x, y)⟩
  have hh (ω : Ω) (z : Endpoints) : twoEndedHeight η d v ξ s t z.1 z.2 ω =
      if ω ∈ Good then Real.log (M z ω).toReal else 0 := by
    unfold twoEndedHeight
    rw [hmem]
  have hquad := quadratic_convex (show 2 ≤ t - s by linarith)
  have hconv (ω : Ω) : ConvexOn ℝ univ fun z : Endpoints =>
      twoEndedHeight η d v ξ s t z.1 z.2 ω + Real.log (heatKernel (t - s) (z.2 - z.1)) +
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2 := by
    by_cases hω : ω ∈ Good
    · rcases hst.eq_or_lt with ht | h
      · have he (z : Endpoints) : twoEndedHeight η d v ξ s t z.1 z.2 ω = ξ 0 ω := by
          rw [hh, ite_eq_left hω, show M z ω = ENNReal.ofReal (Real.exp (ξ 0 ω)) from
            by
              dsimp only [M]
              rw [← ht]
              exact zero_middle η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl) ξ s z.1 z.2 ω,
            ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
        refine (hquad.add_const (ξ 0 ω)).congr fun z _ => ?_
        rw [he, Pi.add_apply]
        ring
      · have hK := (((measurability η d v l hd hv hdl Ω P ξ hξ (s + 1) (t - 1)
          (by linarith)).2 I measurableSet_Icc).2.1).comp
          (measurable_id.prodMk (measurable_const (a := ω)))
        obtain ⟨μ, hμ⟩ := tilted_representation η ω hK
          (fun x y => twoEndedForms η d v l hd hv hdl Ω P ξ hξ s t h x y ω)
        have hp (z : Endpoints) : 0 < tiltedMass μ z := by
          rw [hμ]
          exact ENNReal.mul_pos
            (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (KPZ.Foundations.HeightHeat.kernel_pos (by
              linarith) _)).ne'
              (hpos z ω).ne').ne' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' 
        have hf (z : Endpoints) : tiltedMass μ z < ⊤ := by
          rw [hμ]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hω z)))
            ENNReal.ofReal_lt_top
        refine (log_tiltedMass_convex hp hf).congr fun z _ => ?_
        have hheat := KPZ.Foundations.HeightHeat.kernel_pos (show 0 < t - s by linarith) (z.2 - z.1)
        have hM := ENNReal.toReal_pos (hpos z ω).ne' (hω z)
        dsimp only
        rw [hμ, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hheat.le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.log_mul (mul_pos hheat hM).ne' (Real.exp_pos _).ne',
          Real.log_mul hheat.ne' hM.ne', Real.log_exp, hh, ite_eq_left hω]
        ring
    · exact hquad.congr fun z _ => by rw [hh, ite_eq_right hω, zero_add]
  refine ⟨?_, ?_, hconv, ?_⟩
  · filter_upwards [hgood.2] with ω hω
    intro x y
    rw [hh ω (x, y), ite_eq_left hω, Real.exp_log (ENNReal.toReal_pos (hpos (x, y) ω).ne' (hω (x, y))),
      ENNReal.ofReal_toReal (hω (x, y))]
  · intro x y
    rw [show twoEndedHeight η d v ξ s t x y = _ from funext (fun ω => hh ω (x, y))]
    exact ((hm (x, y)).ennreal_toReal.log).ite hgood.1 measurable_const
  · intro ω
    have hc : Continuous (fun z : Endpoints => Real.log (heatKernel (t - s) (z.2 - z.1)) +
        (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) := by
      simp only [KPZ.log_heatKernel_inv (show 0 < t - s by linarith)]
      fun_prop
    have hhcont := (hconv ω).continuousOn_interior
    rw [interior_univ, continuousOn_univ] at hhcont
    refine (hhcont.sub hc).congr fun z => ?_
    simp only [Pi.sub_apply]
    ring

end

end KPZ.Foundations
