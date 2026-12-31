module

public import SigmaModel.Proofs.Step.WindowRetained.SampleGerms
public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets

/-! Parameter jets of unmarked sampled coordinates, LowWindowRetainedBound, L2028–L2034.
Adapted from Step/Tail/SampleChart.lean in this project. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}

theorem noise_vector_norm {I : Type} [Fintype I] (Z : I × Fin n → ℝ) (y : I) :
    ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ≤ ((n : ℝ) + 1) * ‖Z‖ := by
  have hsq : ‖(WithLp.toLp 2 fun i => Z (y, i) : Amb n)‖ ^ 2 ≤
      (n : ℝ) * ‖Z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, ‖Z‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (Z (y, i))) (norm_le_pi_norm Z (y, i)) 2
      _ = _ := by simp
  have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

/-- The sample coordinate has a polynomial derivative bound in the parent/mean jets
and the norm of the fixed Gaussian coordinates. -/
theorem sampleCoord_path_jet (X : StepOn 𝕜 n G G') (B : Finset G')
    (V : D → Config G' n) (a : D) (Z : X.free B ∅ × Fin n → ℝ) (y : X.free B ∅)
    (R : ℝ) (hR : 1 ≤ R) (hg : 0 ≤ X.eps) (hg₁ : X.eps ≤ 1)
    (hp : LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) y : Amb n)) a R)
    (hm : LiftFlatScore.JetAt 8 (fun t => X.mu ⟨B, ∅, V t, X.parent (V t)⟩ y) a R) :
    LiftFlatScore.JetAt 8 (fun t => sampleCoord X B (V t) Z y) a
      ((2 + (2 : ℝ) ^ 16) * ((n : ℝ) + 1) * R ^ 2 * (1 + ‖Z‖)) := by
  let z := (WithLp.toLp 2 fun i => Z (y, i) : Amb n)
  have hz := noise_vector_norm Z y
  have ht := tangent_jet hp (LiftFlatScore.JetAt.const 8 z a)
  have h := hm.add (ht.smul X.eps)
  change LiftFlatScore.JetAt 8 (fun t => sampleCoord X B (V t) Z y) a _
  apply h.mono
  have hZ' : ‖z‖ ≤ ((n : ℝ) + 1) * (1 + ‖Z‖) :=
    hz.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  rw [Real.norm_of_nonneg hg]
  calc
    _ ≤ R + 1 * (‖z‖ + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R) := by gcongr
    _ ≤ R ^ 2 + ((1 + (2 : ℝ) ^ 16) * R ^ 2) *
        (((n : ℝ) + 1) * (1 + ‖Z‖)) := by
      rw [one_mul]
      apply add_le_add hR2
      calc
        _ ≤ (R ^ 2 * ‖z‖) + 2 ^ 8 * (2 ^ 8 * R * ‖z‖) * R :=
          add_le_add (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hR)) le_rfl
        _ = (1 + (2 : ℝ) ^ 16) * R ^ 2 * ‖z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ' (by positivity)
    _ ≤ _ := by
      have hmul : R ^ 2 ≤ ((n : ℝ) + 1) * R ^ 2 * (1 + ‖Z‖) :=
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
      nlinarith only [hmul]

/-- When the coordinate stays in the small chart, the actual unmarked sample
has the same parameter bound as the principal graph readout. -/
theorem sampled_spin_path_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] (X : StepOn 𝕜 n G G') (B : Finset G')
      (V : D → Config G' n) (a : D) (Z : X.free B ∅ × Fin n → ℝ) (y : X.free B ∅)
      (R : ℝ), 1 ≤ R → ‖sampleCoord X B (V a) Z y‖ ≤ 1 / 3 →
      LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) y : Amb n)) a R →
      LiftFlatScore.JetAt 8 (fun t => sampleCoord X B (V t) Z y) a R →
      LiftFlatScore.JetAt 8 (fun t => ((X.calmState B (V t) Z).q y : Amb n))
        a (C * R ^ 8) := by
  obtain ⟨C, hC, h⟩ := StepTail.chart_path_budget n
  refine ⟨C, hC, ?_⟩
  intro 𝕜 G G' D _ _ _ _ _ X B V a Z y R hR hsmall hp hw
  have he : (fun t => ((X.calmState B (V t) Z).q y : Amb n)) =
      fun t => (chartSpin (X.parent (V t) y) (sampleCoord X B (V t) Z y) : Amb n) := by
    funext t
    rw [sample_chart_eq X B (V t) Z y]
  rw [he]
  exact h (fun t => X.parent (V t) y) (fun t => sampleCoord X B (V t) Z y) a R hR hsmall hp hw

end SigmaModel.WindowRetained
