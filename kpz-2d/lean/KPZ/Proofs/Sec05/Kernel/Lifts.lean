module

public import KPZ.Statements.Sec05.Kernel
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Grid.Heat
import KPZ.Proofs.Sec08.RemovalRatio.Profile
import Mathlib.Data.Fin.Tuple.Basic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.FiniteProducts

/-!
# Lifts of the kernel

The Feynman–Kac representation makes the ratio positive for a nonnegative potential
(Step 1 of the proof of Proposition 5.6). The factors are invariant under lifts and the Gaussian
weights sum to the free torus heat kernel (Step 3 of the proof of Proposition 5.6).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Kernel

/-- The nonnegative potential yields a kernel ratio at least one as in Step 1. -/
public theorem one_le_kernelRatio {n : ℕ} (V : (Fin n → Plane) → ℝ)
    (hV : Continuous V) (hn : ∀ y, 0 ≤ V y) {t : ℝ} (ht : 0 < t)
    (Z X : Fin n → Plane) {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : feynmanKacKernel V 0 t Z X =
      ENNReal.ofReal ((∏ i, heatKernel t (X i - Z i)) * κ)) :
    1 ≤ κ := by
  let G := ∏ i, heatKernel t (X i - Z i)
  have hG : 0 < G := Finset.prod_pos fun i _ => KPZ.Foundations.HeightHeat.kernel_pos ht _
  let : IsProbabilityMeasure KPZ.stdBridge := Foundations.stdBridge.isProbabilityMeasure
  have hf := Foundations.FeynmanKac.feynmanKacKernel_eq hV.measurable
    (0 : Fin n → Plane) t Z X
  have he : (∏ i, ENNReal.ofReal (heatKernel t (X i - Z i - t • (0 : Fin n → Plane) i))) =
      ENNReal.ofReal G := by
    simp only [Pi.zero_apply, smul_zero, sub_zero, G]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (KPZ.Foundations.HeightHeat.kernel_pos ht (X
      i - Z i)).le).symm
  rw [hκ, he] at hf
  have hL : 1 ≤ ∫⁻ b, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t,
      V fun i => bridgePath 0 t (Z i) (X i) (b i) r))
      ∂Measure.pi (fun _ : Fin n => KPZ.stdBridge) := by
    rw [← show (∫⁻ _b, (1 : ℝ≥0∞) ∂Measure.pi (fun _ : Fin n => KPZ.stdBridge)) = 1 by
      rw [lintegral_one, measure_univ]]
    apply lintegral_mono
    intro b
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hpath : Continuous (fun r : ℝ => V (fun i => bridgePath 0 t (Z i) (X i) (b i) r)) :=
      hV.comp (continuous_pi fun i => (bridgePath 0 t (Z i) (X i) (b i)).continuous)
    have hi := hpath.intervalIntegrable (μ := volume) (0 : ℝ) t
    have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 t := intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on ht.le hzero hi
      (fun r _ => hn (fun i => bridgePath 0 t (Z i) (X i) (b i) r))
    simpa only [intervalIntegral.integral_zero] using hmono
  have hle : ENNReal.ofReal G ≤ ENNReal.ofReal (G * κ) := by
    rw [hf]
    exact le_mul_of_one_le_right' hL
  have hκG := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hG.le hκ₀)).1 hle
  have hmul : G * 1 ≤ G * κ := by simpa only [mul_one] using hκG
  exact (mul_le_mul_iff_right₀ hG).mp hmul

private theorem torusHeat_eq_tsum {l : ℝ≥0∞} (hl : 0 < l.toReal) {n : ℕ}
    {t : ℝ} (ht : 0 < t) (Y : Fin n → Plane) :
    ENNReal.ofReal (torusHeat l t Y) =
      ∑' β : Fin n → lattice l, ENNReal.ofReal (∏ i, heatKernel t (Y i + (β i : Plane))) := by
  have hperiod (i : Fin n) : 0 ≤ periodize l (heatKernel t) (Y i) :=
    tsum_nonneg fun β => (KPZ.Foundations.HeightHeat.kernel_pos ht (Y i - β)).le
  rw [torusHeat, ENNReal.ofReal_prod_of_nonneg fun i _ => hperiod i]
  simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (KPZ.Foundations.HeightHeat.kernel_pos ht _).le]
  rw [KPZ.tsum_prod_fin (fun i (β : lattice l) => ENNReal.ofReal (heatKernel t (Y i + (β :
    Plane))))]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold periodize
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (KPZ.Foundations.HeightHeat.kernel_pos ht _).le)
    (grid_summable_heat hl ht (Y i))]
  let e : lattice l ≃ lattice l :=
    ⟨fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩,
      fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩,
      fun β => Subtype.ext (neg_neg β.1), fun β => Subtype.ext (neg_neg β.1)⟩
  rw [← e.tsum_eq]
  exact tsum_congr fun β => by simp only [e, Equiv.coe_fn_mk, sub_neg_eq_add]

/-- Passing an estimate through the sum over lifts, with a factor invariant under all lifts. -/
public theorem attractedKernel_le_of_lifts (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l.toReal) {n : ℕ} {t : ℝ} (ht : 0 < t) (Z X : Fin n → Plane)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ β : Fin n → lattice l,
      feynmanKacKernel (pairSumPotential η d v l) 0 t Z (fun i => X i + (β i : Plane)) ≤
        ENNReal.ofReal (A * ∏ i, heatKernel t (X i - Z i + (β i : Plane)))) :
    attractedKernel η d v l t Z X ≤ ENNReal.ofReal (A * torusHeat l t (X - Z)) := by
  unfold attractedKernel
  simp_rw [ENNReal.ofReal_mul hA] at h ⊢
  rw [torusHeat_eq_tsum hl ht, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

public theorem torusNorm_pair_lift {l : ℝ≥0∞} {n : ℕ} (X : Fin n → Plane)
    (β : Fin n → lattice l) (i j : Fin n) :
    torusNorm l ((X i + (β i : Plane)) - (X j + (β j : Plane))) =
      torusNorm l (X i - X j) := by
  obtain ⟨k, hk⟩ := (β i).property
  obtain ⟨m, hm⟩ := (β j).property
  have hβ : (β i : Plane) - (β j : Plane) ∈ lattice l := by
    refine ⟨k - m, ?_⟩
    rw [← hk, ← hm]
    ext e
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Pi.sub_apply, Int.cast_sub, mul_sub]
  rw [show (X i + (β i : Plane)) - (X j + (β j : Plane)) =
      (X i - X j) + ((β i : Plane) - (β j : Plane)) by abel]
  exact Removal.ratio_torusNorm_add_period l _ ⟨_, hβ⟩

end KPZ.Kernel
