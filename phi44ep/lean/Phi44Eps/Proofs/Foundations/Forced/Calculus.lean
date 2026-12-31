module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Calculus for finite systems with a forcing

* `hasDerivWithinAt_integral`: the primitive of a function that is continuous on `[0,T]` has a derivative to the right at every point of `[0,T)`.
* `le_gronwall`: Grönwall's inequality for a real function with a derivative to the right.
* Facts on the quadratic form `v ↦ ⟨v, Q v⟩` of a positive definite matrix: symmetry, Young's inequality, coercivity in the sup norm, derivative along a curve.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.Forced

theorem hasDerivWithinAt_integral {T t : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, h s) (h t) (Ici t) t := by
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2.le
  set k : ℝ → ℝ := IccExtend hT ((Icc 0 T).domRestrict h) with hk
  have hkc : Continuous k := (continuousOn_iff_continuous_domRestrict.1 hh).Icc_extend'
  have hkeq : ∀ s ∈ Icc 0 T, k s = h s := fun s hs => by rw [hk, IccExtend_of_mem _ _ hs]; rfl
  have hint : ∀ r ∈ Icc 0 T, ∫ s in (0 : ℝ)..r, h s = ∫ s in (0 : ℝ)..r, k s := by
    intro r hr
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    exact (hkeq s ⟨hs.1, hs.2.trans hr.2⟩).symm
  have hd : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, k s) (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _) hkc.aestronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
  rw [← hkeq t ⟨ht.1, ht.2.le⟩]
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hint t ⟨ht.1, ht.2.le⟩)
  filter_upwards [Icc_mem_nhdsGE ht.2] with r hr
  exact hint r ⟨ht.1.trans hr.1, hr.2⟩

theorem le_gronwall {E E' : ℝ → ℝ} {δ K ε T : ℝ} (hc : ContinuousOn E (Icc 0 T)) (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (E' t) (Ici t) t)
    (h0 : E 0 ≤ δ) (hb : ∀ t ∈ Ico 0 T, E' t ≤ K * E t + ε) : ∀ t ∈ Icc 0 T, E t ≤ gronwallBound δ K ε t := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le hc (fun s hs r hr => (hd s hs).liminf_right_slope_le hr) h0 hb t ht
  rwa [sub_zero] at h

variable {X : Type*} [Fintype X]

theorem quad_symm {Q : Matrix X X ℝ} (hQ : Q.PosDef) (v w : X → ℝ) : v ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ (Q *ᵥ v) := by
  have h : Qᵀ = Q := by simpa using hQ.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

theorem quad_nonneg {Q : Matrix X X ℝ} (hQ : Q.PosDef) (v : X → ℝ) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  simpa using hQ.posSemidef.dotProduct_mulVec_nonneg v

theorem quad_young {Q : Matrix X X ℝ} (hQ : Q.PosDef) (v w : X → ℝ) :
    2 * (v ⬝ᵥ (Q *ᵥ w)) ≤ v ⬝ᵥ (Q *ᵥ v) + w ⬝ᵥ (Q *ᵥ w) := by
  have h := quad_nonneg hQ (v - w)
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, quad_symm hQ w v] at h
  linarith only [h]

theorem quad_coercive {Q : Matrix X X ℝ} (hQ : Q.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : X → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have hcont : Continuous fun v : X → ℝ => v ⬝ᵥ (Q *ᵥ v) := by fun_prop
  obtain hS | hS := (Metric.sphere (0 : X → ℝ) 1).eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [hS] at this
      exact this
    simp [hv]
  · obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : X → ℝ) 1).exists_isMinOn hS hcont.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    refine ⟨w ⬝ᵥ (Q *ᵥ w), by simpa using hQ.dotProduct_mulVec_pos hw0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h : w ⬝ᵥ (Q *ᵥ w) ≤ (‖v‖⁻¹ • v) ⬝ᵥ (Q *ᵥ (‖v‖⁻¹ • v)) := hmin hmem
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    calc _ ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * (v ⬝ᵥ (Q *ᵥ v))) * ‖v‖ ^ 2 := by gcongr
      _ = v ⬝ᵥ (Q *ᵥ v) := by field_simp

theorem quad_hasDeriv {Q : Matrix X X ℝ} (hQ : Q.PosDef) {v : ℝ → X → ℝ} {v' : X → ℝ} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v v' s t) : HasDerivWithinAt (fun r => v r ⬝ᵥ (Q *ᵥ v r)) (2 * (v t ⬝ᵥ (Q *ᵥ v'))) s t := by
  have h1 : ∀ x, HasDerivWithinAt (fun r => v r x) (v' x) s t := hasDerivWithinAt_pi.1 hv
  have h2 : ∀ x, HasDerivWithinAt (fun r => (Q *ᵥ v r) x) ((Q *ᵥ v') x) s t := fun x => by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivWithinAt.fun_sum fun y _ => (h1 y).const_mul (Q x y)
  have h3 : HasDerivWithinAt (fun r => v r ⬝ᵥ (Q *ᵥ v r)) (∑ x, (v' x * (Q *ᵥ v t) x + v t x * (Q *ᵥ v') x)) s t := by
    simp only [dotProduct]
    exact HasDerivWithinAt.fun_sum fun x _ => (h1 x).mul (h2 x)
  convert h3 using 1
  rw [Finset.sum_add_distrib, two_mul]
  exact congrArg (· + v t ⬝ᵥ (Q *ᵥ v')) (quad_symm hQ _ _)

end Phi44Eps.Proofs.Forced
