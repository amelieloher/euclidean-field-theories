module

public import SigmaModel.Proofs.FieldLimit.Coupling.RangeInputs
public import SigmaModel.Proofs.FieldLimit.Coupling.WindowTests

/-! # Uniform strong budgets for the selected smooth tests, L8155–L8191. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

/-- A graph approximation tolerance that remains small after time and gradient
scaling. -/
private theorem small_tolerance (x θ : ℝ) (hx : 0 < x) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ x ∧ (1 + θ) * η ≤ x ∧ Real.sqrt θ * η ≤ x := by
  let den := 1 + θ + Real.sqrt θ
  have hd : 0 < den := by dsimp [den]; positivity
  refine ⟨x / den, div_pos hx hd, ?_, ?_, ?_⟩
  · exact div_le_self hx.le (by dsimp [den]; linarith [Real.sqrt_nonneg θ])
  · rw [← mul_div_assoc, div_le_iff₀ hd]
    rw [mul_comm x den]
    exact mul_le_mul_of_nonneg_right (by dsimp [den]; linarith [Real.sqrt_nonneg θ]) hx.le
  · rw [← mul_div_assoc, div_le_iff₀ hd]
    rw [mul_comm x den]
    exact mul_le_mul_of_nonneg_right (by dsimp [den]; linarith) hx.le

/-- Choose the whole stopped family with one common budget of order KS⁴/m
for all three strong errors. -/
theorem uniform_window_tests {n L R J : ℕ} [NeZero L] [NeZero R]
    (hn : 3 ≤ n) (hR : 3 ≤ R) {β r B c C : ℝ} (hβ : 0 < β) (hr : 0 < r)
    {ρ : ℝ → ℝ} {ζ h : E2 → ℝ} {S : ℕ → ℝ} {T : ℝ}
    (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hm : 1 ≤ fieldSide L r B) (hC : 0 ≤ C)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)))
    (H : FieldRangeBounds n L R β r B c ρ ζ h S T C)
    (F : Fin J → E2 → ℝ) (σ : Fin J → ℝ) (hσ : ∀ i, 0 < σ i)
    (K s Cj Cw : ℝ) (hK : 0 < K) (hs : 1 ≤ s) (hCj : 0 ≤ Cj) (hCw : 0 ≤ Cw)
    (hf : ∀ i, ContDiff ℝ 10 (F i))
    (hb : ∀ i j, j ≤ 10 → ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (F i) x‖ ≤ Cw * K)
    (hheat : ∀ i t, t ∈ Icc 0 (σ i) → ContDiff ℝ 6 (backwardProfile (σ i) (F i) t) ∧
      ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ j (backwardProfile (σ i) (F i) t) x‖ ≤ Cj * K * s ^ 4) :
    let m := fieldSide L r B
    let a := 1 + 5 * C * (1 + ‖laplacianTrace‖) * Cj
    let err := a * K * s ^ 4 / m
    Nonempty (SmoothWindowTests (torusLaw β R R n) (fieldTorusPotential β R n)
      (pointTime β r) err err err σ
      (fieldSmoothAmbient (L := L) ρ c S (fieldLevel L r B) m ζ h) F) := by
  let m := fieldSide L r B
  let k := fieldLevel L r B
  let θ := pointTime β r
  let D := Cj * K * s ^ 4
  let a := 1 + 5 * C * (1 + ‖laplacianTrace‖) * Cj
  let err := a * K * s ^ 4 / m
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hθ : 0 < θ := div_pos (sq_pos_of_pos hr) hβ
  obtain ⟨η, hη, hη₁, hη₂, hη₃⟩ := small_tolerance (K / m) θ (by positivity) hθ
  have hη₄ : K / m ≤ K * s ^ 4 / m := by
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ s ^ 4 from one_le_pow₀ hs) hK.le)
      hm'.le
  obtain ⟨tests⟩ := construct_field_window hn hR β hβ ρ c S k m ζ h hζ hh hm hsmooth
    θ η (C / m) (C * Real.sqrt (Real.log (2 * m))) hθ hη (by positivity)
    (by positivity) H.anchor H.drift σ hσ F hf (by positivity) (by positivity) hb hheat
  have hmain : C / m * (5 * (1 + ‖laplacianTrace‖) * D) + K * s ^ 4 / m = err := by
    dsimp [D, a, err]
    ring
  have hsmall : C / m * (5 * D) ≤ C / m * (5 * (1 + ‖laplacianTrace‖) * D) := by
    gcongr
    linarith [norm_nonneg laplacianTrace]
  refine ⟨tests.enlarge ?_ ?_ ?_⟩
  · exact (add_le_add hsmall (hη₁.trans hη₄)).trans_eq hmain
  · exact (add_le_add le_rfl (hη₂.trans hη₄)).trans_eq hmain
  · exact (add_le_add hsmall (hη₃.trans hη₄)).trans_eq hmain

end SigmaModel.FieldCouplingProof

