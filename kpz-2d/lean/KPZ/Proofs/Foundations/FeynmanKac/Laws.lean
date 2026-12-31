module

public import KPZ.Statements.Foundations.Analysis
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.FeynmanKac.Pathwise
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Gaussian bound and semigroup law of the Feynman–Kac kernels

See Steps 2 to 5 of the proof of Lemma 8.4.

The bound uses `∫_0^t V ≤ Kt` along each path and that the bridges are probability measures.  The
semigroup law splits `∫_0^{s+t} = ∫_0^s + ∫_s^{s+t}`, applies the `n`-fold `BridgeSplit` at time
`s` (`piSplit`), cancels the drift from the joining density (`drift_joinDensity`) and shifts the
second piece to time `0` (`lintegral_exp_shift`).
-/

open MeasureTheory KPZ KPZ.Foundations.FeynmanKac
open scoped ENNReal unitInterval

namespace KPZ.Foundations

private theorem integral_le_of_abs_le {n : ℕ} {V : (Fin n → Plane) → ℝ} {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) (X : Fin n → Path) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, V fun i => X i r) ≤ K * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun r => V fun i => X i r) (C := K) (fun r _ => by simpa using hK _)
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - 0), sub_zero] at h
  exact (le_abs_self _).trans (by simpa using h)

private theorem exp_integral_split {n : ℕ} {V : (Fin n → Plane) → ℝ} (hV : Measurable V) {K : ℝ}
    (hK : ∀ x, |V x| ≤ K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : Fin n → Path) :
    ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..(s + t), V fun i => X i r)) =
      ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..s,
        V fun i => Path.clamp 0 s (X i) r)) *
      ENNReal.ofReal (Real.exp (∫ r in s..(s + t), V fun i => Path.clamp s (s + t) (X i) r)) := by
  have hg : Measurable fun r : ℝ => V fun i => X i r :=
    (measurable_potential_path hV).comp (measurable_const.prodMk measurable_id)
  have hi := intervalIntegrable_of_bound hg (K := K) (fun r => hK _)
  have h1 : (∫ r in (0 : ℝ)..s, V fun i => Path.clamp 0 s (X i) r) =
      ∫ r in (0 : ℝ)..s, V fun i => X i r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hs] at hr
    simp only [clamp_apply_of_mem _ hr.1 hr.2]
  have h2 : (∫ r in s..(s + t), V fun i => Path.clamp s (s + t) (X i) r) =
      ∫ r in s..(s + t), V fun i => X i r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by linarith)] at hr
    simp only [clamp_apply_of_mem _ hr.1 hr.2]
  rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s + t)),
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Feynman–Kac kernels: Gaussian bound and semigroup law.** -/
public theorem feynmanKacKernelLaws : FeynmanKacKernelLaws.Stmt := by
  intro n V hV K hK α s t hs ht x y
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    unfold feynmanKacKernel
    gcongr
    calc _ ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (K * t))
          ∂Measure.pi fun i => bridge 0 t (x i) (y i) := by
          refine lintegral_mono fun X => ?_
          gcongr
          exact integral_le_of_abs_le hK X ht.le
      _ = _ := by simp
  · have hst : s < s + t := lt_add_of_pos_right s ht
    have hmain : ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..(s + t), V fun i => X i r))
          ∂Measure.pi (fun i => bridge 0 (s + t) (x i) (y i)) =
        ∫⁻ z, joinDensityPi 0 s (s + t) x y z *
          ((∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..s, V fun i => X i r))
              ∂Measure.pi (fun i => bridge 0 s (x i) (z i))) *
            ∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..t, V fun i => X i r))
              ∂Measure.pi (fun i => bridge 0 t (z i) (y i))) := by
      have h := piSplit hs hst x y (measurable_expIntegral hV 0 s) (measurable_expIntegral hV s (s + t))
      simp_rw [lintegral_exp_shift hV s (s + t), add_sub_cancel_left] at h
      rw [← h]
      refine lintegral_congr fun X => ?_
      exact exp_integral_split hV hK hs.le ht.le X
    have hQ : (∏ i, ENNReal.ofReal (heatKernel (s + t) (y i - x i - (s + t) • α i))) ≠ ⊤ :=
      ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    unfold feynmanKacKernel
    rw [hmain, ← lintegral_const_mul' _ _ hQ]
    refine lintegral_congr fun z => ?_
    have hd := drift_joinDensity hs hst α x y z
    simp only [add_sub_cancel_left] at hd
    calc _ = ((∏ i, ENNReal.ofReal (heatKernel (s + t) (y i - x i - (s + t) • α i))) *
          joinDensityPi 0 s (s + t) x y z) * _ := by rw [mul_assoc]
      _ = _ := by rw [hd]; ring

end KPZ.Foundations
