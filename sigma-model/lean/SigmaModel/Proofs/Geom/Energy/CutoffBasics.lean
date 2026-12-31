module

public import SigmaModel.Proofs.Geom.Energy.Metric

/-! Smoothness and support of insertion cutoff energies, P2:L3982, L4141–4152. -/

public section

open MeasureTheory Set Filter

namespace SigmaModel.InsertionEnergyAux

theorem cutoff_amplitude_smooth {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E2 => t * ψ (‖x‖ / R)) := by
  apply contDiff_const.mul
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun x : E2 => ‖x‖ / R) 0 := by fun_prop
    have he : ∀ᶠ x : E2 in nhds 0, ‖x‖ / R < 1 :=
      hc.eventually_lt_const (by simp)
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with x hx using hψ.2.2.1 _ hx.le
  · exact hψ.1.contDiffAt.comp x
      ((contDiffAt_norm ℝ hx).div contDiffAt_const hR.ne')

theorem cutoff_den_pos {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R t : ℝ} (ht : 0 < t) (A : E2 ≃L[ℝ] E2) (x : E2) :
    0 < ‖A x‖ ^ 2 + (t * ψ (‖x‖ / R)) ^ 2 := by
  by_cases hx : x = 0
  · subst x
    rw [show ψ (‖(0 : E2)‖ / R) = 1 from hψ.2.2.1 _ (by simp)]
    positivity
  · have : 0 < ‖A x‖ := by simpa using hx
    positivity

theorem cutoff_smooth {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (A : E2 ≃L[ℝ] E2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (insertionProfile ψ R t A) := by
  rw [profile_eq_rational]
  exact rational_smooth A.toContinuousLinearMap.contDiff
    (cutoff_amplitude_smooth hψ hR t) (fun x => (cutoff_den_pos hψ ht A x).ne')

theorem cutoff_exterior {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R t : ℝ} (hR : 0 < R) (A : E2 ≃L[ℝ] E2) {x : E2} (hx : 2 * R ≤ ‖x‖) :
    insertionProfile ψ R t A x = EuclideanSpace.single 2 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    linarith
  have hz : ψ (‖x‖ / R) = 0 := hψ.2.2.2 _ ((le_div_iff₀ hR).2 hx)
  have hu : ‖A x‖ ≠ 0 := by simpa using hx0
  ext i
  fin_cases i <;> simp [insertionProfile, hz, hu]

theorem density_continuous {q : E2 → Amb 3}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q) :
    Continuous (insertionEnergyDensity q) := by
  unfold insertionEnergyDensity
  have hd := hq.continuous_fderiv (by simp)
  fun_prop

theorem cutoff_integrable {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (A : E2 ≃L[ℝ] E2) :
    Integrable (insertionEnergyDensity (insertionProfile ψ R t A)) := by
  apply (density_continuous (cutoff_smooth hψ hR ht A)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Metric.closedBall (0 : E2) (2 * R))
    (isCompact_closedBall _ _)
  intro x hx
  have hlt : 2 * R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have he : insertionProfile ψ R t A =ᶠ[nhds x]
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hlt] with y hy
      using cutoff_exterior hψ hR A hy.le
  unfold insertionEnergyDensity
  rw [he.fderiv_eq]
  simp

end SigmaModel.InsertionEnergyAux
