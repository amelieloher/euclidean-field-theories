module

public import SigmaModel.Proofs.Step.Long.Field
public import SigmaModel.Proofs.Step.Long.Region
public import SigmaModel.Proofs.Exp.CentreChords.Values
public import SigmaModel.Statements.Exp.Prediction

/-! Interior cutoffs on a small-noise event (L1820, L1875).
The coordinate maximum event is independent of the output configuration. -/

public section

namespace SigmaModel.MovedLongAux

open OrbitDomination GaussianCoordinates
open scoped Matrix

/-- A vector at a site has Euclidean norm bounded by the common coordinate maximum. -/
theorem site_noise_norm {I : Type} [Fintype I] {n : ℕ}
    (Z : I × Fin n → ℝ) (y : I) :
    ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ≤ (n + 1 : ℕ) * ‖Z‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ^ 2 ≤
      (n : ℝ) * ‖Z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, ‖Z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_le_pi_norm Z (y, i)
        change ‖Z (y, i)‖ ≤ ‖Z‖ at h
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (Z (y, i))) h 2
      _ = _ := by simp
  have h : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have h' := hsq.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [← mul_pow] at h'
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by push_cast; exact h')

/-- On the chart branch, projection recovers the tangent coordinate. The opposite
hemisphere assignment has chord two and is excluded by a strict chord bound. -/
theorem coord_norm_le_of_chord {n : ℕ} (e : Sph n) (w : Amb n)
    (htan : inner ℝ (e : Amb n) w = 0)
    (h : ‖(chartSpin e w : Amb n) - e‖ < 2) :
    ‖w‖ ≤ ‖(chartSpin e w : Amb n) - e‖ := by
  have hw : tang (e : Amb n) w = w := by simp [tang, htan]
  have hb : ‖tang (e : Amb n) w‖ ≤ 1 := by
    by_contra! hl
    rw [chartSpin, dite_eq_right (not_le.mpr hl)] at h
    change ‖-(e : Amb n) - e‖ < 2 at h
    rw [show -(e : Amb n) - e = (-2 : ℝ) • (e : Amb n) by module, norm_smul] at h
    simp at h
  have he : tangL (e : Amb n) ((chartSpin e w : Amb n) - e) = w := by
    rw [map_sub]
    change tang (e : Amb n) (chartSpin e w : Amb n) - tang (e : Amb n) e = w
    rw [TransferSmooth.tang_chartSpin e w hb, hw]
    simp [tang]
  calc
    ‖w‖ = ‖tangL (e : Amb n) ((chartSpin e w : Amb n) - e)‖ := congrArg norm he.symm
    _ ≤ _ := DensityTransferBound.tang_norm_le e _

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))

/-- The tested local sample margins imply all three cutoff tests on the common chart. -/
theorem good_noise_tests (V : Config G' n)
    (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hE : X.T.sites E ⊆ Q) (hu : 0 < X.u) (hK : 0 < X.Kc)
    (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (hmargin : ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
      (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
        ‖X.T.diff (movedSample X x Q V Z) e‖ < X.u / 8) ∧
      ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y <
        (X.Kc * X.u / 2) ^ 2) :
    let w := movedCoord X x Q V Z
    let q := chartConfig X x Q V w
    (∀ y : angleSites X x Q, ‖w y‖ < 1 / 4) ∧
      (∀ y : angleSites X x Q, ‖(q y : Amb n) - X.parent V y‖ < 2 * X.Kc * X.u) ∧
      ∀ e ∈ E, ‖X.T.diff q e‖ < X.u / 2 := by
  classical
  intro w q
  have hchord (y : angleSites X x Q) :
      ‖(q y : Amb n) - X.parent V y‖ < X.Kc * X.u / 2 := by
    have hy := (Finset.mem_filter.mp y.property).2
    have hys : (y : G) ∈ X.sites {X.T.blockOf X.g X.T' y} :=
      (Tools.step_mem_sites_iff X hg hc _ _).mpr (Finset.mem_singleton_self _)
    have hs := (hmargin _ hy).2 y hys
    rw [StepOn.turnSq, sample_angle_eq X x Q V Z y] at hs
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hs
  refine ⟨fun y => ?_, fun y => (hchord y).trans (by nlinarith [mul_pos hK hu]), ?_⟩
  · have hq : q y = chartSpin (X.parent V y) (w y) := by
      simp [q, chartConfig, y.property]
    have h := hchord y
    rw [hq] at h
    have hlt : ‖(chartSpin (X.parent V y) (w y) : Amb n) - X.parent V y‖ < 2 :=
      h.trans (by linarith)
    exact (coord_norm_le_of_chord _ _ (coord_inner_zero X x Q V Z y) hlt).trans_lt
      (h.trans (by linarith))
  · intro e he
    have hb := site_mem_angle X x Q hg hc
      (hE (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)))
    have ht := site_mem_angle X x Q hg hc
      (hE (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he)))
    let y : angleSites X x Q := ⟨e.1, hb⟩
    let y' : angleSites X x Q := ⟨X.T.tip e, ht⟩
    have hY := (Finset.mem_filter.mp y.property).2
    have hweight : endWeight X.g X.T X.T' e (X.T.blockOf X.g X.T' y) ≠ 0 := by
      simp only [endWeight, y, ite_true]
      split <;> norm_num
    have hd := (hmargin _ hY).1 e hweight
    unfold Periods.diff at hd ⊢
    rw [sample_angle_eq X x Q V Z y, sample_angle_eq X x Q V Z y'] at hd
    exact hd.trans (by linarith)

private theorem sample_zero_eq_predicted (V : Config G' n) (y : angleSites X x Q) :
    movedSample X x Q V 0 y = X.predicted (meanState X x Q V) y := by
  classical
  have hz : (WithLp.toLp 2 (fun _ : Fin n => (0 : ℝ)) : Amb n) = 0 := by
    ext i
    rfl
  simp only [movedSample, StepOn.sample, angleSites_free X x Q y, dite_true,
    tangentSample, withFixed_empty, meanState, StepOn.predicted, Pi.zero_apply, hz,
    tang, inner_zero_right, zero_smul, sub_zero, smul_zero, add_zero]

/-- The zero-noise margin gives the smallness of the deterministic mean chart. -/
theorem mean_small_of_margin (V : Config G' n) (y : angleSites X x Q)
    (hu : 0 < X.u) (hK : 0 < X.Kc) (hcap : 3 * X.Kc * X.u ≤ 1 / 8)
    (h : X.turnSq V (movedSample X x Q V 0) y < (X.Kc * X.u / 2) ^ 2) :
    ‖X.mu (meanState X x Q V) y‖ < 1 := by
  have he := sample_zero_eq_predicted X x Q V y
  have h' : ‖(X.predicted (meanState X x Q V) y : Amb n) - X.parent V y‖ <
      X.Kc * X.u / 2 := by
    rw [StepOn.turnSq, he] at h
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp h
  exact (CentreChords.mu_norm_le_of_chord X _ _ (h'.trans (by linarith))).trans_lt
    (h'.trans (by linarith))

end SigmaModel.MovedLongAux
