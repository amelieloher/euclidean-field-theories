module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Reflection symmetry of the trial profiles. -/

open MeasureTheory
open scoped ENNReal Interval

namespace KPZ.OneStep

private theorem rescale_even {f : Plane → ℝ} (hf : ∀ x, f (-x) = f x) (a : ℝ) (x : Plane) :
    rescale a f (-x) = rescale a f x := by
  rw [rescale, rescale, smul_neg, hf]

private theorem circleProfile_even (η : Mollifier) (x : Plane) :
    circleProfile η (-x) = circleProfile η x := by
  let c (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]
  let f (θ : ℝ) := rescale (1/2) η.autocorr (x - c θ)
  have hc (θ : ℝ) : c (θ+Real.pi) = -c θ := by
    ext i
    fin_cases i <;> simp [c, Real.cos_add_pi, Real.sin_add_pi]
  have hperiod : Function.Periodic f (2*Real.pi) := by
    intro θ
    have hh : c (θ+2*Real.pi) = c θ := by
      rw [show θ+2*Real.pi = θ+Real.pi+Real.pi by ring, hc, hc, neg_neg]
    unfold f
    rw [hh]
  unfold circleProfile
  congr 1
  change (∫ θ in (0:ℝ)..2*Real.pi, rescale (1/2) η.autocorr (-x - c θ)) = ∫ θ in (0:ℝ)..2*Real.pi, f θ
  calc
    _ = ∫ θ in (0:ℝ)..2*Real.pi, f (θ+Real.pi) := by
      apply congrArg (fun g : ℝ → ℝ => ∫ θ in (0:ℝ)..2*Real.pi, g θ)
      funext θ
      unfold f
      rw [hc, show -x - c θ = -(x - -c θ) by abel,
        rescale_even η.autocorr_neg]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right f Real.pi, zero_add]
      simpa only [zero_add, add_comm Real.pi (2*Real.pi)] using
        (hperiod.intervalIntegral_add_eq 0 Real.pi).symm

public theorem trialProfile_even (η : Mollifier) (d D : ℝ) (x : Plane) :
    trialProfile η d D (-x) = trialProfile η d D x := by
  unfold trialProfile
  split_ifs
  · exact rescale_even (circleProfile_even η) _ _
  · exact rescale_even η.autocorr_neg _ _

public theorem periodized_trialProfile_even (η : Mollifier) (d D : ℝ) (l : ℝ≥0∞) (x : Plane) :
    periodize l (trialProfile η d D) (-x) = periodize l (trialProfile η d D) x := by
  let e : Equiv.Perm (lattice l) :=
    ⟨fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩,
      fun β => ⟨-β.1, WeightAux.neg_mem_lattice β.2⟩,
      fun β => Subtype.ext (neg_neg β.1),
      fun β => Subtype.ext (neg_neg β.1)⟩
  apply Eq.trans (e.tsum_eq _).symm
  apply tsum_congr
  intro β
  change trialProfile η d D (-x - -(β : Plane)) = trialProfile η d D (x - β)
  rw [show -x - -(β : Plane) = -(x - (β : Plane)) by abel, trialProfile_even]

end KPZ.OneStep
