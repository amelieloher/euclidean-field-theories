module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Regional
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The reciprocal bound from the opposite-sign kernel

Keep the zero lift. Cauchy–Schwarz bounds the reciprocal of the bridge average
of the positive exponential by the bridge average with the opposite sign.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.KernelProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}

private theorem bridge_cs {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]
    {G : B → ℝ} (hG : Measurable G) (c : ℝ) :
    ENNReal.ofReal (Real.exp (-c)) ^ 2 ≤
      (∫⁻ b, ENNReal.ofReal (Real.exp (G b - c)) ∂μ) *
      (∫⁻ b, ENNReal.ofReal (Real.exp (-G b - c)) ∂μ) := by
  let f (b : B) := ENNReal.ofReal (Real.exp ((G b - c) / 2))
  let g (b : B) := ENNReal.ofReal (Real.exp ((-G b - c) / 2))
  have hf : Measurable f := ((hG.sub_const c).div_const 2).exp.ennreal_ofReal
  have hg : Measurable g := ((hG.neg.sub_const c).div_const 2).exp.ennreal_ofReal
  have hfg (b : B) : (f * g) b = ENNReal.ofReal (Real.exp (-c)) := by
    change f b * g b = _
    dsimp only [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hsq (r : ℝ) :
      ENNReal.ofReal (Real.exp (r / 2)) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp r) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [hfg, lintegral_const, measure_univ, mul_one, f, g, hsq] at h
  have hm := ENNReal.mul_rpow_of_nonneg
    (∫⁻ b, ENNReal.ofReal (Real.exp (G b - c)) ∂μ)
    (∫⁻ b, ENNReal.ofReal (Real.exp (-G b - c)) ∂μ) (by positivity : 0 ≤ (1 : ℝ) / 2)
  rw [← hm] at h
  have hsq' := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show 1 / (2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hsq'
  exact hsq'

/-- The two sign choices control the product of the kernels from below. -/
theorem torusKernel_mul_neg_ge (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (x y : Plane) (ω : Ω) :
    (ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        ENNReal.ofReal (Real.exp (- (pairPotential η d v 0 * (volume (Icc s t)).toReal / 2)))) ^ 2 ≤
      torusKernel η d v ξ s t (x, y) ω *
        torusKernel η d v (fun h ω => -ξ h ω) s t (x, y) ω := by
  let ξneg (h : NoiseSpace l) (ω : Ω) := -ξ h ω
  have hξneg : Measurable (Function.uncurry ξneg) := hξ.neg
  have hm : volume (Icc s t) < ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let G (X : Path) := ξ (pathProfile η d v l (Icc s t) X) ω
  have hG : Measurable G :=
    hξ.comp ((Profile.continuous_profile η hd hv hl measurableSet_Icc hm).measurable.prodMk
      measurable_const)
  let c := pairPotential η d v 0 * (volume (Icc s t)).toReal / 2
  have hcs := bridge_cs (bridge s t x y) hG c
  let a := ENNReal.ofReal (heatKernel (t - s) (y - x))
  let β : lattice l := ⟨0, WeightAux.zero_mem_lattice l⟩
  have hz : (β : Plane) = 0 := rfl
  have hterm (ζ : NoiseSpace l → Ω → ℝ) :
      transitionKernel η d v ζ (Icc s t) s t x y ω ≤
        torusKernel η d v ζ s t (x, y) ω := by
    unfold torusKernel
    simpa only [hz, add_zero] using
      ENNReal.le_tsum β (f := fun b : lattice l =>
        transitionKernel η d v ζ (Icc s t) s t (x + b) y ω)
  refine le_trans ?_ (mul_le_mul' (hterm ξ) (hterm ξneg))
  simp only [transitionKernel, inter_self, weight]
  change (a * ENNReal.ofReal (Real.exp (-c))) ^ 2 ≤
    (a * (∫⁻ b, ENNReal.ofReal (Real.exp (G b - c)) ∂bridge s t x y)) *
      (a * (∫⁻ b, ENNReal.ofReal (Real.exp (-G b - c)) ∂bridge s t x y))
  rw [mul_pow, mul_mul_mul_comm, ← pow_two]
  exact mul_le_mul' le_rfl hcs

end KPZ.Foundations.KernelProof
