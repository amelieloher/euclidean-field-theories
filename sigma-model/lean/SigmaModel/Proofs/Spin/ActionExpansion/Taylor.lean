module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Local Taylor estimates for SpinActionExpansion

L3472–L3477 require simultaneous control of the value and first derivative
of the Taylor remainder for the local analytic terms in the chart action.
-/

public section

open Filter Asymptotics Set
open scoped Topology ENNReal

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem partialSum_hasSeries (p : FormalMultilinearSeries ℝ E F) (m : ℕ) :
    HasFPowerSeriesAt (p.partialSum m) (fun k => if k < m then p k else 0) 0 := by
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt (r := ∞)
  apply HasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall (n := m)
  apply HasFiniteFPowerSeriesOnBall.mk' _ (by simp)
  · intro y _
    simp only [zero_add, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.mem_range.mp hk]
  · intro k hk
    exact ite_eq_right (not_lt_of_ge hk)

/-- The analytic remainder has one less power after taking a Fréchet derivative. -/
theorem partialSum_remainder [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) (m : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x : E, ‖x‖ < δ →
      DifferentiableAt ℝ (fun y => f y - p.partialSum (m + 1) y) x ∧
      ‖f x - p.partialSum (m + 1) x‖ ≤ C * ‖x‖ ^ (m + 1) ∧
      ‖fderiv ℝ (fun y => f y - p.partialSum (m + 1) y) x‖ ≤ C * ‖x‖ ^ m := by
  let q : FormalMultilinearSeries ℝ E F := fun k => if k < m + 1 then p k else 0
  let R : E → F := fun y => f y - p.partialSum (m + 1) y
  have hR : HasFPowerSeriesAt R (p - q) 0 := hf.sub (partialSum_hasSeries p (m + 1))
  have hz (k : ℕ) (hk : k < m + 1) : (p - q) k = 0 := by
    change p k - (if k < m + 1 then p k else 0) = 0
    rw [ite_eq_left hk, sub_self]
  have hzd (k : ℕ) (hk : k < m) : (p - q).derivSeries k = 0 :=
    FormalMultilinearSeries.derivSeries_eq_zero _ (hz _ (Nat.succ_lt_succ hk))
  have hsum : (p - q).partialSum (m + 1) = 0 := by
    funext x
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz k (Finset.mem_range.mp hk)]
    rfl
  have hsumd : (p - q).derivSeries.partialSum m = 0 := by
    funext x
    apply Finset.sum_eq_zero
    intro k hk
    rw [hzd k (Finset.mem_range.mp hk)]
    rfl
  obtain ⟨r, hr⟩ := hR
  have hv : R =O[𝓝 0] fun x => ‖x‖ ^ (m + 1) := by
    simpa [hsum] using hr.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (m + 1)
  have hd : fderiv ℝ R =O[𝓝 0] fun x => ‖x‖ ^ m := by
    simpa [hsumd] using hr.fderiv.hasFPowerSeriesAt.isBigO_sub_partialSum_pow m
  obtain ⟨A, hA, hval⟩ := hv.exists_pos
  obtain ⟨B, hB, hderiv⟩ := hd.exists_pos
  have hgood : ∀ᶠ x : E in 𝓝 0, DifferentiableAt ℝ R x ∧
      ‖R x‖ ≤ A * ‖x‖ ^ (m + 1) ∧ ‖fderiv ℝ R x‖ ≤ B * ‖x‖ ^ m := by
    filter_upwards [hr.hasFPowerSeriesAt.analyticAt.eventually_analyticAt, hval.bound,
      hderiv.bound] with x ha hx hy
    refine ⟨ha.differentiableAt, ?_⟩
    simpa only [norm_pow, norm_norm] using And.intro hx hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨δ, max A B, hδ, hA.trans_le (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨hdiff, hxv, hxd⟩ := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  exact ⟨hdiff, hxv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hxd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- The constant and linear terms of the local expansion. -/
theorem partialSum_three [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) (x : E) :
    p.partialSum 3 x = f 0 + fderiv ℝ f 0 x + p 2 (fun _ => x) := by
  obtain ⟨r, hr⟩ := hf
  have h₀ := hr.coeff_zero (fun _ => x)
  have h₁ := hr.factorial_smul x 1
  simp only [Nat.factorial_one, one_nsmul, iteratedFDeriv_one_apply] at h₁
  unfold FormalMultilinearSeries.partialSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A local Taylor remainder pulled back along the scaled Gram map. -/
theorem gram_remainder_order [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) (m : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (T : V → E) (x : V) (s R : ℝ),
      0 ≤ s → 1 ≤ R → s * R ^ 2 < δ → ‖T x‖ ≤ s * R ^ 2 →
      DifferentiableAt ℝ T x → ‖fderiv ℝ T x‖ ≤ 2 * s * R →
      let err := fun y => f (T y) - p.partialSum (m + 1) (T y)
      DifferentiableAt ℝ err x ∧
        ‖err x‖ + ‖fderiv ℝ err x‖ ≤ C * (s * R ^ 2) ^ (m + 1) := by
  obtain ⟨δ, C, hδ, hC, H⟩ := partialSum_remainder hf m
  refine ⟨δ, 3 * C, hδ, mul_pos (by norm_num) hC, ?_⟩
  intro T x s R hs hR hsmall hT hdT hTd err
  let r := fun y => f y - p.partialSum (m + 1) y
  obtain ⟨hr, hv, hd⟩ := H (T x) (hT.trans_lt hsmall)
  have hchain := hr.hasFDerivAt.comp x hdT.hasFDerivAt
  refine ⟨hchain.differentiableAt, ?_⟩
  change ‖r (T x)‖ + ‖fderiv ℝ (r ∘ T) x‖ ≤ _
  have hval : ‖r (T x)‖ ≤ C * (s * R ^ 2) ^ (m + 1) := hv.trans (by gcongr)
  have hderiv : ‖fderiv ℝ (r ∘ T) x‖ ≤ 2 * C * (s * R ^ 2) ^ (m + 1) := by
    rw [hchain.fderiv]
    calc
      _ ≤ ‖fderiv ℝ r (T x)‖ * ‖fderiv ℝ T x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (s * R ^ 2) ^ m) * (2 * s * R) := by
        gcongr
        exact hd.trans (by gcongr)
      _ ≤ (C * (s * R ^ 2) ^ m) * (2 * s * R ^ 2) := by
        gcongr
        exact le_self_pow₀ hR (by decide : (2 : ℕ) ≠ 0)
      _ = _ := by rw [pow_succ]; ring
  linarith only [hval, hderiv]

theorem gram_remainder [CompleteSpace F] {f : E → F}
    {p : FormalMultilinearSeries ℝ E F} (hf : HasFPowerSeriesAt f p 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (T : V → E) (x : V) (s R : ℝ),
      0 ≤ s → 1 ≤ R → s * R ^ 2 < δ → ‖T x‖ ≤ s * R ^ 2 →
      DifferentiableAt ℝ T x → ‖fderiv ℝ T x‖ ≤ 2 * s * R →
      let err := fun y => f (T y) - p.partialSum 3 (T y)
      DifferentiableAt ℝ err x ∧ ‖err x‖ + ‖fderiv ℝ err x‖ ≤ C * s ^ 3 * R ^ 6 := by
  simpa only [mul_pow, ← pow_mul, Nat.reduceAdd, Nat.reduceMul, mul_assoc] using
    (gram_remainder_order (V := V) hf 2)

end

end SigmaModel.SpinActionExpansion
