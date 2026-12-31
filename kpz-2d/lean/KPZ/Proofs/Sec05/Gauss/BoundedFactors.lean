module

public import KPZ.Proofs.Sec05.Gauss.PeriodicProduct
import KPZ.Proofs.DiskProblem.Potential
import KPZ.Proofs.Sanity

/-!
For fixed parameters the coefficients in the oscillator form are bounded.
These bounds are used for Bochner integrability and for taking limits in
the compact-support cutoff of the weighted estimates.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace KPZ

private theorem gauss_periodic_continuous_bounded {f : Plane → ℝ} (hf : Continuous f)
    (hs : ∀ z, 3 / 4 ≤ ‖z‖ → f z = 0) {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) :
    Continuous (periodize l f) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖periodize l f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Plane) (3 / 4)).image hf.norm).bddAbove
  let K := max 0 C
  have hb (z : Plane) : ‖f z‖ ≤ K := by
    by_cases hz : ‖z‖ ≤ 3 / 4
    · have h : z ∈ closedBall (0 : Plane) (3 / 4) := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      exact (hC ⟨z, h, rfl⟩).trans (le_max_right _ _)
    · rw [hs z (le_of_not_ge hz), norm_zero]
      exact le_max_left _ _
  have H (z : Plane) : ContinuousAt (periodize l f) z ∧ ‖periodize l f z‖ ≤ K := by
    rcases gauss_lattice_local_translates hl z with ⟨β, hβ⟩ | hz
    · have he := gauss_periodize_eq_single hβ hs
      exact ⟨(hf.comp (continuous_id.sub continuous_const)).continuousAt.congr he.symm,
        by rw [he.eq_of_nhds]; exact hb _⟩
    · have he := gauss_periodize_eq_zero hz hs
      exact ⟨continuousAt_const.congr he.symm, by rw [he.eq_of_nhds, norm_zero]; exact le_max_left _ _⟩
  exact ⟨continuous_iff_continuousAt.2 (fun z => (H z).1), K, le_max_left _ _, fun z => (H z).2⟩

/-- Continuity, boundedness and positivity of the scaled pair potentials. -/
public theorem gauss_scaled_pair_properties {n : ℕ} {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    (η : Mollifier) {h v : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hv : 0 ≤ v)
    (c : GaussPair n → Plane) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ e : GaussPair n,
      Continuous (gaussScaledPairPotential η h v l c e) ∧
        ∀ x, 0 ≤ gaussScaledPairPotential η h v l c e x ∧ ‖gaussScaledPairPotential η h v l c e x‖ ≤ B := by
  have hW : Continuous (pairPotential η h v) := by
    unfold pairPotential rescale
    exact continuous_const.mul (continuous_const.mul
      ((DiskProblem.contDiff_diskAutocorr η).continuous.comp (continuous_const_smul h⁻¹)))
  have hs (z : Plane) (hz : 3 / 4 ≤ ‖z‖) : pairPotential η h v z = 0 := by
    have H : 1 / 4 < ‖h⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul, lt_div_iff₀ hh]
      linarith
    simp only [pairPotential, rescale, η.autocorr_eq_zero_of_lt H, mul_zero]
  obtain ⟨hc, B, hB, hBb⟩ := gauss_periodic_continuous_bounded hW hs hl
  refine ⟨B, hB, fun e => ⟨hc.comp
    ((gaussPairDisplacement e.1.1 e.1.2).continuous.sub continuous_const), fun x => ⟨?_, hBb _⟩⟩⟩
  exact tsum_nonneg fun _ => mul_nonneg hv
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (DiskProblem.diskAutocorr_nonneg _ _))

/-- Uniform in position bounds at fixed cutoffs for the disk product and its
contact weights. These bounds may depend on the cutoffs. -/
public theorem gauss_disk_product_bounded {n : ℕ} {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    {ε : ℝ} (hε : 0 < ε) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (c : GaussPair n → Plane) :
    ∃ H : ℝ, 0 ≤ H ∧ (∀ x, ‖gaussDiskProduct l χ c x‖ ≤ H) ∧
      ∀ e : GaussPair n, ∀ x, ‖gaussPairWeight l ε c e x‖ ≤ H := by
  classical
  obtain ⟨_, K, hK, hKb⟩ := gauss_periodic_continuous_bounded
    (gauss_profileCorrection_smooth hχ).continuous
    (fun z hz => gauss_profileCorrection_zero χ (by linarith)) hl
  obtain ⟨_, J, hJ, hJb⟩ := gauss_periodic_continuous_bounded
    (gauss_contactCutoff_smooth hε).continuous (fun _ hz => gauss_contactCutoff_zero ε hz) hl
  refine ⟨(1 + K) ^ Fintype.card (GaussPair n) + J, by positivity, ?_, fun _ _ =>
    (hJb _).trans (le_add_of_nonneg_left (by positivity))⟩
  intro x
  have hH (e : GaussPair n) : ‖gaussPairFactor l χ c e x‖ ≤ 1 + K := by
    change ‖1 + periodize l (gaussProfileCorrection χ) _‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (by norm_num) (hKb _))
  have HH := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun e => ‖gaussPairFactor l χ c e x‖)
    (g := fun _ => 1 + K) (fun _ _ => norm_nonneg _) (fun e _ => hH e)
  rw [Finset.prod_const, Finset.card_univ] at HH
  rw [gaussDiskProduct, norm_prod]
  exact HH.trans (le_add_of_nonneg_right hJ)

end KPZ
