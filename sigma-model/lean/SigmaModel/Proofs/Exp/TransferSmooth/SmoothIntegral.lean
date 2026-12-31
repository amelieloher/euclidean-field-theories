module

public import SigmaModel.Proofs.Exp.TransferSmooth.Integral
public import SigmaModel.Proofs.Exp.TransferSmooth.Quadratic

/-! Smoothness of the transported Gaussian integral for `DensityTransferSmooth` (L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory Set Bg

variable {P E Ω W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [MeasurableSpace Ω]

/-- Gaussian smoothing for a test with bounded jets after a coordinate change. -/
theorem smooth_transport (μ : Measure Ω) (r : ℕ) (U : Set P) (hU : IsOpen U)
    (F : P → Ω → W) (N : P → Ω → E) (J : P → Ω → ℝ) (s : Ω → ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v ≠ 0, 0 < -B v v)
    (d K : ℝ) (hd : 0 < d) (hK : 1 ≤ K) (hs : ∀ v, 0 ≤ s v)
    (hint : ∀ a > 0, Integrable (fun v => Real.exp (-a * (s v) ^ 2)) μ)
    (hm : ∀ x ∈ U, AEStronglyMeasurable
      (fun v => Real.exp (B (N x v) (N x v)) • (J x v • F x v)) μ)
    (hf : ∀ x ∈ U, ∀ v, ContDiffAt ℝ r (F · v) x ∧
      ∀ i ≤ r, ‖iteratedFDeriv ℝ i (F · v) x‖ ≤ K)
    (hn : ∀ x ∈ U, ∀ v, ContDiffAt ℝ r (N · v) x ∧
      ∀ i ≤ r, ‖iteratedFDeriv ℝ i (N · v) x‖ ≤ K * (1 + s v))
    (hj : ∀ x ∈ U, ∀ v, ContDiffAt ℝ r (J · v) x ∧
      ∀ i ≤ r, ‖iteratedFDeriv ℝ i (J · v) x‖ ≤ K)
    (hsize : ∀ x ∈ U, ∀ v, d * s v ≤ ‖N x v‖ + K) :
    ContDiffOn ℝ r (fun x => ∫ v, Real.exp (B (N x v) (N x v)) • (J x v • F x v) ∂μ) U := by
  obtain ⟨a, ha, hco⟩ := quadratic_coercive (-B) (by simpa only [neg_apply] using hB)
  obtain ⟨C, hC, hq⟩ := quadratic_jet_bound (P := P) B r K hK
  let g := fun x v => B (N x v) (N x v)
  let f := fun x v => J x v • F x v
  let q := fun v => (s v) ^ 2
  let M := max C (a * K ^ 2)
  let D := (2 : ℝ) ^ r * K * K
  have hM : 1 ≤ M := hC.trans (le_max_left _ _)
  have hD : 1 ≤ D := by
    dsimp [D]
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc
      (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  refine contDiffOn_integral_exp_mul μ r U f g q (a * d ^ 2 / 2) D M
    (by positivity) hD hM hU (fun _ => sq_nonneg _) ?_ hm ?_ ?_ ?_ ?_ ?_
  · exact hint _ (by positivity)
  · intro x hx v
    exact (hj x hx v).1.smul (hf x hx v).1
  · intro x hx v
    exact (B.contDiff.contDiffAt.comp x (hn x hx v).1).clm_apply (hn x hx v).1
  · intro x hx v
    exact bounded_smul_jet (by linarith : 0 ≤ K) (by linarith : 0 ≤ K)
      (hj x hx v).1 (hf x hx v).1 (hj x hx v).2 (hf x hx v).2
  · intro x hx v
    exact (hq (N · v) x (s v) (hs v) (hn x hx v).1 (hn x hx v).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro x hx v
    have h₁ := hco (N x v)
    simp only [neg_apply] at h₁
    have h₂ := pow_le_pow_left₀ (mul_nonneg hd.le (hs v)) (hsize x hx v) 2
    have h₃ : (d * s v) ^ 2 ≤ 2 * (‖N x v‖ ^ 2 + K ^ 2) := by
      nlinarith [sq_nonneg (‖N x v‖ - K)]
    have h₄ := mul_le_mul_of_nonneg_left h₃ ha.le
    change B (N x v) (N x v) ≤ M - a * d ^ 2 / 2 * (s v) ^ 2
    have hM' : a * K ^ 2 ≤ M := le_max_right _ _
    nlinarith only [h₁, h₄, hM']

end SigmaModel.TransferSmooth

