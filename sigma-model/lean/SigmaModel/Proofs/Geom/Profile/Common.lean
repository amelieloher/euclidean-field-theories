module

public import SigmaModel.Statements.Geom.Profile
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact chart families and scale covariance for the insertion profile,
P2:L3978, P2:L4131–4152, P2:L4511–4514. -/

public section

namespace SigmaModel.ProfileAux

abbrev Chart := E2 →L[ℝ] E2

def charts (K : ℝ) : Set Chart :=
  {B | ‖B‖ ≤ K ∧ ∀ y : E2, ‖y‖ ≤ K * ‖B y‖}

theorem chart_lower {K : ℝ} {B : Chart} (hB : B ∈ charts K) (x : E2) :
    ‖x‖ ≤ K * ‖B x‖ := hB.2 x

theorem chart_mem {K : ℝ} {A : E2 ≃L[ℝ] E2}
    (hA : ‖A.toContinuousLinearMap‖ ≤ K)
    (hInv : ‖A.symm.toContinuousLinearMap‖ ≤ K) :
    A.toContinuousLinearMap ∈ charts K := by
  refine ⟨hA, fun y => ?_⟩
  calc
    ‖y‖ = ‖A.symm (A y)‖ := by rw [A.symm_apply_apply]
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A y‖ :=
      A.symm.toContinuousLinearMap.le_opNorm (A y)
    _ ≤ K * ‖A y‖ := mul_le_mul_of_nonneg_right hInv (norm_nonneg _)

theorem charts_compact (K : ℝ) : IsCompact (charts K) := by
  have hclosed : IsClosed (⋂ y : E2, {B : Chart | ‖y‖ ≤ K * ‖B y‖}) :=
    isClosed_iInter fun y =>
      isClosed_le continuous_const
        (continuous_const.mul (continuous_id.clm_apply continuous_const).norm)
  have hc : charts K = Metric.closedBall 0 K ∩
      (⋂ y : E2, {B : Chart | ‖y‖ ≤ K * ‖B y‖}) := by
    ext B
    simp [charts, Metric.mem_closedBall, dist_zero_right]
  rw [hc]
  exact (isCompact_closedBall _ _).inter_right hclosed

theorem cutoff_smooth {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D : ℝ} :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : E2 => ψ (‖x‖ / D)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ y : E2 in nhds 0, ‖y‖ / D < 1 :=
      (continuous_norm.div_const D).continuousAt.eventually_lt_const (by simp)
    filter_upwards [h] with y hy using hψ.2.2.1 _ hy.le
  · exact hψ.1.contDiffAt.comp x ((contDiffAt_id.norm ℝ hx).div_const D)

theorem profile_coord_scale (ψ : ℝ → ℝ) (R t r : ℝ) (hr : 0 < r)
    (A : E2 ≃L[ℝ] E2) (x : E2) :
    insertionProfile ψ R t A x =
      insertionProfile ψ (R / r) (t / r) A (r⁻¹ • x) := by
  have hnorm : ‖r⁻¹ • x‖ / (R / r) = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    by_cases hR : R = 0
    · simp [hR]
    · field_simp
  have hA : A (r⁻¹ • x) = r⁻¹ • A x := A.map_smul _ _
  have hn : r⁻¹ * ‖x‖ / (R / r) = ‖x‖ / R := by
    simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] using hnorm
  ext i
  fin_cases i <;>
    simp [insertionProfile, hA, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hn] <;>
    rw [show (r⁻¹ * ‖A x‖) ^ 2 + (t / r * ψ (‖x‖ / R)) ^ 2 =
      (‖A x‖ ^ 2 + (t * ψ (‖x‖ / R)) ^ 2) / r ^ 2 by ring] <;>
    by_cases hd : ‖A x‖ ^ 2 + (t * ψ (‖x‖ / R)) ^ 2 = 0 <;>
    (try simp [hd]) <;> field_simp

end SigmaModel.ProfileAux
