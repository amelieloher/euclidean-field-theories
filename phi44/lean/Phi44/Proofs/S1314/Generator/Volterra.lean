module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Volterra linearization of a forced finite-dimensional ODE is invertible
on the space of continuous paths on a compact time interval. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} (hT : 0 ≤ T)

private abbrev Time (T : ℝ) := Icc (0 : ℝ) T

private def volterraFn (a : C(Time T, E →L[ℝ] E)) (u : C(Time T, E)) (s : ℝ) :=
  ∫ r in (0 : ℝ)..s, a (projIcc 0 T hT r) (u (projIcc 0 T hT r))

omit [CompleteSpace E] in
private theorem volterraIntegrand_continuous (a : C(Time T, E →L[ℝ] E)) (u : C(Time T, E)) :
    Continuous (fun r : ℝ => a (projIcc 0 T hT r) (u (projIcc 0 T hT r))) :=
  (a.continuous.clm_apply u.continuous).comp (continuous_projIcc : Continuous (projIcc 0 T hT))

private theorem volterraFn_continuous (a : C(Time T, E →L[ℝ] E)) (u : C(Time T, E)) :
    Continuous (volterraFn hT a u) :=
  Differentiable.continuous (𝕜 := ℝ) fun s => by
    have hc := volterraIntegrand_continuous hT a u
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).differentiableAt

omit [CompleteSpace E] in
private theorem volterraFn_le (a : C(Time T, E →L[ℝ] E)) (u : C(Time T, E)) (s : Time T) :
    ‖volterraFn hT a u s‖ ≤ (‖a‖ * ‖u‖) * s := by
  unfold volterraFn
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := (s : ℝ)) (C := ‖a‖ * ‖u‖) (f := fun t =>
      a (projIcc 0 T hT t) (u (projIcc 0 T hT t))) fun r _ =>
    ((a _).le_opNorm _).trans (mul_le_mul
      (ContinuousMap.norm_coe_le_norm a _) (ContinuousMap.norm_coe_le_norm u _)
      (norm_nonneg _) (norm_nonneg (a : C(Time T, E →L[ℝ] E))))
  simpa only [sub_zero, abs_of_nonneg s.2.1] using H

/-- The linearization in the path variable of an integral ODE, before subtracting it
from the identity. -/
public def volterraOperator (a : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  let L : C(Time T, E) →ₗ[ℝ] C(Time T, E) :=
    { toFun := fun u => ⟨fun s => volterraFn hT a u s, (volterraFn_continuous hT a u).comp continuous_subtype_val⟩
      map_add' := fun u v => by
        ext s
        unfold volterraFn
        simp_rw [ContinuousMap.add_apply, map_add]
        exact intervalIntegral.integral_add ((volterraIntegrand_continuous hT a u).intervalIntegrable _ _)
          ((volterraIntegrand_continuous hT a v).intervalIntegrable _ _)
      map_smul' := fun c u => by
        ext s
        unfold volterraFn
        simp only [ContinuousMap.smul_apply, map_smul, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
  L.mkContinuous (‖a‖ * T) fun u => by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro s
    exact (volterraFn_le hT a u s).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.2.2 (norm_nonneg a)) (norm_nonneg u))

/-- Evaluation of the Volterra integral operator. -/
public theorem volterraOperator_apply (a : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u : C(Icc (0 : ℝ) T, E)) (s : Icc (0 : ℝ) T) :
    volterraOperator hT a u s =
      ∫ r in (0 : ℝ)..(s : ℝ), a (projIcc 0 T hT r) (u (projIcc 0 T hT r)) :=
  by unfold volterraOperator volterraFn; rfl

private theorem volterra_pow_apply_le (a : C(Time T, E →L[ℝ] E)) (u : C(Time T, E)) :
    ∀ n : ℕ, ∀ s : Time T,
      ‖((volterraOperator hT a ^ n) u) s‖ ≤ ‖u‖ * ‖a‖ ^ n * (s : ℝ) ^ n / n.factorial := by
  intro n
  induction n with
  | zero =>
      intro s
      simpa only [pow_zero, one_mul, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        one_apply_eq_self] using ContinuousMap.norm_coe_le_norm u s
  | succ n ih =>
      intro s
      rw [pow_succ']
      change ‖volterraFn hT a ((volterraOperator hT a ^ n) u) (s : ℝ)‖ ≤ _
      let z := (volterraOperator hT a ^ n) u
      let g (t : ℝ) := a (projIcc 0 T hT t) (z (projIcc 0 T hT t))
      let b (t : ℝ) := (‖u‖ * ‖a‖ ^ (n + 1) / n.factorial) * t ^ n
      have hcg : Continuous g := volterraIntegrand_continuous hT a z
      have hcb : Continuous b := continuous_const.mul (continuous_id.pow _)
      have hs := s.2.1
      have hb (t : ℝ) (ht : t ∈ Icc 0 (s : ℝ)) : ‖g t‖ ≤ b t := by
        have htt : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans s.2.2⟩
        have ht' : (projIcc 0 T hT t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT htt)
        have h := ih (projIcc 0 T hT t)
        rw [ht'] at h
        calc
          _ ≤ ‖a (projIcc 0 T hT t)‖ * ‖z (projIcc 0 T hT t)‖ := (a _).le_opNorm _
          _ ≤ ‖a‖ * (‖u‖ * ‖a‖ ^ n * t ^ n / n.factorial) :=
            mul_le_mul (ContinuousMap.norm_coe_le_norm a _) h (norm_nonneg _) (norm_nonneg a)
          _ = b t := by simp only [b, pow_succ]; ring
      calc
        ‖volterraFn hT a z (s : ℝ)‖ ≤ ∫ t in (0 : ℝ)..s, ‖g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs
        _ ≤ ∫ t in (0 : ℝ)..s, b t :=
          intervalIntegral.integral_mono_on hs (hcg.norm.intervalIntegrable (μ := volume) _ _)
            (hcb.intervalIntegrable (μ := volume) _ _) hb
        _ = _ := by
          unfold b
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          simp [div_mul_div_comm, mul_assoc, mul_comm (↑n.factorial : ℝ)]

/-- Successive Volterra iterates gain the factorial of their order. -/
public theorem volterra_pow_norm_le (a : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (n : ℕ) :
    ‖volterraOperator hT a ^ n‖ ≤ (‖a‖ * T) ^ n / n.factorial := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro s
  refine (volterra_pow_apply_le hT a u n s).trans ?_
  calc
    _ ≤ ‖u‖ * ‖a‖ ^ n * T ^ n / n.factorial := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.2.1 s.2.2 _) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Subtracting a Volterra operator from the identity gives an invertible linear
map even on a long interval. -/
public theorem volterra_sub_isUnit (a : C(Icc (0 : ℝ) T, E →L[ℝ] E)) :
    IsUnit (1 - volterraOperator hT a) := by
  let K := volterraOperator hT a
  have hlim := (Real.summable_pow_div_factorial (‖a‖ * T)).tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, (‖a‖ * T) ^ n / n.factorial < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := hev.exists
  have hunit : IsUnit (1 - K ^ n) :=
    isUnit_one_sub_of_norm_lt_one (x := K ^ n) ((volterra_pow_norm_le hT a n).trans_lt hn)
  have he : (∑ i ∈ Finset.range n, K ^ i) * (1 - K) = 1 - K ^ n := by
    rw [geom_sum_mul_neg]
  have hc : Commute (∑ i ∈ Finset.range n, K ^ i) (1 - K) :=
    (Commute.one_right _).sub_right
      (Commute.sum_left (Finset.range n) (fun i => K ^ i) K fun i _ => (Commute.refl K).pow_left i)
  exact (hc.isUnit_mul_iff.mp (he ▸ hunit)).2

end Phi44.Proofs.Generator
