module

public import SigmaModel.Proofs.Lift.InverseSource.ParamWindow
public import SigmaModel.Proofs.Lift.InverseSource.Iteration
public import SigmaModel.Proofs.Tools.AngleGrowth.Parameters

/-!
# Scale-dependent budgets for the angle inverse

The global growth and local window estimates of L3967–L3979 give
one common power of the logarithmic scale, independent of the inverse order.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore

/-- Scalar angle operators on a parameter domain satisfy both iteration
budgets, with a window loss of three times the chosen noise threshold. -/
theorem angle_iteration_bounds (A C : ℝ) (D M r d : ℕ) (hA : 1 ≤ A) (hC : 0 < C) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I : Type} {E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s t radius H : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (score : Joint E I → I → ℝ),
      1 ≤ s → 0 ≤ t → 0 ≤ H → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      radius ≤ A * s ^ M → (∀ w ∈ S, ‖w‖ ≤ A * s ^ M) →
      (∀ w ∈ S, (P w).PosSemidef ∧ (∀ i, P w i i ≤ C)) →
      (∀ w ∈ S, ‖m w‖ ≤ t) →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) →
      (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ p : Joint E I, p.1 ∈ S → ∀ i, JetAt r (fun y => score y i) p H) →
      AngleIterationBounds r d S
        (fun f p i => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i)
        score (K * s ^ e) H (Real.exp (-(t ^ 2) / (4 * C))) (3 * t) radius := by
  obtain ⟨K₀, hK₀, hg⟩ := Tools.gaussianG0_param_growth A D M r d hA
  obtain ⟨K₁, hK₁, hl⟩ := gaussianG0_param_window r d C hC
  let q := d + r + 1
  let K₂ := K₁ * (2 * A) ^ q * (1 + A) ^ (2 * q)
  let K := K₀ + K₂
  let e := max ((M + D) * q) (M * q + D * (2 * q))
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hK : 0 < K := add_pos hK₀ hK₂
  refine ⟨K, e, hK, ?_⟩
  intro I E _ _ _ _ _ s t radius H S P m R score hs ht hH hS hcard hradius hw hspec hmval
    hLaw hm hR hscore
  have hscale : 1 ≤ A * s ^ M := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hs)
  have hT : 1 ≤ 2 * A * s ^ M := by nlinarith
  have hcard' : 1 + (Fintype.card I : ℝ) ≤ (1 + A) * s ^ D := by
    rw [add_mul, one_mul]
    linarith [one_le_pow₀ (n := D) hs]
  have h₀ : K₀ * s ^ ((M + D) * q) ≤ K * s ^ e := by
    exact mul_le_mul (le_add_of_nonneg_right hK₂.le)
      (pow_le_pow_right₀ hs (le_max_left _ _)) (by positivity) hK.le
  have h₁ : K₁ * (2 * A * s ^ M) ^ q * (1 + (Fintype.card I : ℝ)) ^ (2 * q) ≤
      K * s ^ e := by
    calc
      _ ≤ K₁ * (2 * A * s ^ M) ^ q * ((1 + A) * s ^ D) ^ (2 * q) := by gcongr
      _ = K₂ * s ^ (M * q + D * (2 * q)) := by
        dsimp [K₂]
        simp only [mul_pow, pow_add, pow_mul]
        ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hK₀.le)
        (pow_le_pow_right₀ hs (le_max_right _ _)) (by positivity) hK.le
  refine ⟨⟨by positivity, hH, Real.exp_nonneg _⟩, hscore, ?_, ?_⟩
  · intro f B hB hf p hp i
    have hj := hg s B S P m R f hs hB hS hcard hLaw hm hR
      (fun w hw z => hf (w, z) hw) i p hp
    refine hj.mono ?_
    calc
      _ = (K₀ * s ^ ((M + D) * q)) * B * (1 + ‖p.2‖) ^ d := by ring
      _ ≤ _ := by gcongr
  · intro f B V rad hB hV hrad hf hf' p hp hz i
    have hpT : ‖p‖ < 2 * A * s ^ M := by
      rw [Prod.norm_def]
      have hm' : max ‖p.1‖ ‖p.2‖ ≤ A * s ^ M :=
        max_le (hw p.1 hp) (hz.trans (hrad.trans hradius))
      linarith
    have hroll : 2 * ‖m p.1‖ + ‖p.2‖ + t ≤ rad + 3 * t := by
      linarith [hmval p.1 hp]
    have hj := hl (2 * A * s ^ M) B V (rad + 3 * t) t S P m R f p
      hT hB hV ht hS hp hpT (hspec p.1 hp).1 (hspec p.1 hp).2 hroll hLaw
      (fun w hw => (hm w hw).mono (by nlinarith))
      (fun w hw => (hR w hw).mono (by nlinarith))
      (fun w hw z => hf (w, z) hw)
      (fun z hz => hf' (p.1, z) hp hz) i
    exact hj.mono (mul_le_mul_of_nonneg_right h₁ (by positivity))

end SigmaModel.LiftInverseSource
