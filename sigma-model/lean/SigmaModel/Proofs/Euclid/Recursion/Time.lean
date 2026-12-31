module

public import SigmaModel.Proofs.Euclid.Recursion.MomentTools
public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Propagation and time integration of a scalar response
P2:L2627–2633. The integral of the exponential time decay costs 2/γ.
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace SigmaModel.EuclidRecursion

noncomputable section

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
variable [MeasurableSpace Ω] {d : ℕ}

theorem scalar_propagator (hb : EuclidPropagatorBound.Stmt)
    {γ a M : ℝ} {W : EuclidCoords ι d → ℝ} {B : ι → ι → ℝ}
    {X : Ω → ℝ → EuclidCoords ι d} {G : EuclidPropagator Ω ι d}
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M) (hG : G.IsSolution W X)
    (z : Ω) (s t : ℝ) (hst : s ≤ t) (c e : EuclidCoord ι d) :
    |G z t s c e| ≤
      Real.exp (-γ * (t-s) / 2 - euclidRate γ a M * dist c.1 e.1) := by
  have h := hb d γ a M W B X G hW hB hG z s t hst c.1 e.1
    (Pi.single c.2 1) (Pi.single e.2 1)
  have hn (i : Fin d) : ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) :
      EuclideanSpace ℝ (Fin d))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Pi.single_apply, ite_pow]
  simpa [Pi.single_apply, hn] using h

theorem time_decay_integral {γ t : ℝ} (hγ : 0 < γ) :
    (∫ s in 0..t, Real.exp (-γ * (t-s) / 2)) ≤ 2 / γ := by
  have hd (s : ℝ) : HasDerivAt (fun u => (2 / γ) * Real.exp (-γ * (t-u) / 2))
      (Real.exp (-γ * (t-s) / 2)) s := by
    have h := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul
      (-γ)).div_const 2
    change HasDerivAt (fun u => -γ * (t-u) / 2) (-γ * (0-1) / 2) s at h
    convert (h.exp.const_mul (2/γ)) using 1
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (by
      exact Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [h]
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
  have hn : 0 ≤ (2/γ) * Real.exp (-γ * (t-0) / 2) := by positivity
  linarith

/-- Pointwise multiplication by an absolute bound transfers the section moment. -/
theorem propagated_moment {ν : Measure Ω} (p : ℝ≥0) (G f : Ω → ℝ) (a A : ℝ)
    (ha : 0 ≤ a) (hG : Measurable G) (hbound : ∀ z, |G z| ≤ a)
    (hf : MemLp f (↑p) ν ∧ euclidLp ν p f ≤ A) :
    MemLp (fun z => G z * f z) (↑p) ν ∧
      euclidLp ν p (fun z => G z * f z) ≤ a * A := by
  apply moment_dominate (g := fun z => a * f z)
    (hG.aestronglyMeasurable.mul hf.1.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall fun z => by
      change |G z * f z| ≤ |a * f z|
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)
  · refine ⟨hf.1.const_mul a, ?_⟩
    change lpNorm (a • f) (↑p) ν ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hf.2 ha

end

end SigmaModel.EuclidRecursion
