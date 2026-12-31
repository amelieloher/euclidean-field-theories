module

public import SigmaModel.Proofs.Ends.SquareReplacement.Rule
import SigmaModel.Proofs.Ends.MarkMass.Proof
import SigmaModel.Proofs.Ends.SquareReplacement.RotationOrbit
import SigmaModel.Proofs.Hist.Data.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import SigmaModel.Proofs.Moves.NoiseFlow.Lipschitz
import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-! Uniform positive mass of square replacements (P2:L1750–1753). -/

public section

open Matrix MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage
open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace SigmaModel.CompactSquareReplacement
noncomputable section

private theorem rotation_uniform (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (O O' : G) (q : Sph 3), dist O' O < ε →
      ‖(rotate O' q : Amb 3) - rotate O q‖ < η := by
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Amb 3 →L[ℝ] Amb 3) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let A := L.toContinuousLinearMap
  let K : ℝ := ‖A‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨η / K, div_pos hη hK, fun O O' q ho => ?_⟩
  let u : Fin 3 → Fin 3 → ℝ := O'.val
  let v : Fin 3 → Fin 3 → ℝ := O.val
  let d := u - v
  have he : (rotate O' q : Amb 3) - rotate O q = A d (q : Amb 3) := by
    change _ = A (u - v) (q : Amb 3)
    rw [map_sub]
    rfl
  have hmat : ‖d‖ < η / K := by
    change ‖u - v‖ < η / K
    rw [← dist_eq_norm]
    exact ho
  rw [he]
  calc
    _ ≤ ‖A d‖ * ‖(q : Amb 3)‖ := (A _).le_opNorm _
    _ = ‖A d‖ := by rw [norm_eq_of_mem_sphere, mul_one]
    _ ≤ ‖A‖ * ‖d‖ := A.le_opNorm d
    _ ≤ K * ‖d‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg d)
    _ < η := by simpa only [mul_comm K] using (lt_div_iff₀ hK).mp hmat

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem exists_mark (y : Site R R) (r : ℕ) (q q' : Config (Site R R) 3)
    (hout : ∀ x ∉ ball y r, q' x = q x) : ∃ O : ball y r → G, turn y r O q = q' := by
  choose O hO using fun x : ball y r => exists_rotation_of_spins (by decide) (q x) (q' x)
  refine ⟨O, funext fun x => ?_⟩
  by_cases hx : x ∈ ball y r
  · rw [turn_in _ _ hx]
    exact hO ⟨x, hx⟩
  · rw [turn_out _ _ hx, hout x hx]

private theorem mass_of_on_set {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x)
    (h₁ : ∀ x, f x ≤ 1) {S : Set α} (hS : MeasurableSet S) (h : ∀ x ∈ S, 1 / 2 ≤ f x)
    {c : ℝ} (hc : 0 ≤ c) (hμ : ENNReal.ofReal c ≤ μ S) :
    c / 2 ≤ ∫ x, f x ∂μ := by
  have hi : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h₀ x)]; exact h₁ x)
  have hle : (fun x => S.indicator (fun _ => (1 / 2 : ℝ)) x) ≤ f := by
    intro x
    by_cases hx : x ∈ S
    · simpa [Set.indicator_of_mem hx] using h x hx
    · simpa [Set.indicator_of_notMem hx] using h₀ x
  have hin := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hS) hi hle
  rw [integral_indicator hS, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hin
  have hreal : c ≤ μ.real S := by
    rw [← ENNReal.toReal_ofReal hc]
    exact ENNReal.toReal_mono (measure_ne_top μ S) hμ
  exact (by linarith : c / 2 ≤ μ.real S * (1 / 2)).trans hin

theorem exists_rule_mass (Bw : ℕ → ℝ) (kf : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (R : ℕ) [NeZero R] (y : Site R R) (r D : ℕ), r ≤ kf →
      ∀ (w : Config (Site R R ⊕ Site R R) 3 → ℝ), SquareWeight w y r D Bw →
      ∀ (s : Config (Site R R) 3 × Config Empty 3) (q' : Config (Site R R) 3),
        (∀ z ∉ ball y r, q' z = s.1 z) → w (joinState (s.1, q')) = 1 →
        m ≤ (rule y r D w).mass s := by
  let C := max 1 (Bw 1)
  have hC : 1 ≤ C := le_max_left _ _
  let η := 1 / (4 * C)
  have hη : 0 < η := div_pos one_pos (mul_pos (by norm_num) (by linarith))
  obtain ⟨ε, hε, hε'⟩ := rotation_uniform η hη
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
  have hμ : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  obtain ⟨c, hc, hmarks⟩ := CompactReplacementMarkMass.proof μ hμ inferInstance
    ((2 * kf + 1) ^ 2) ε hε
  refine ⟨c / 2, half_pos hc, fun R _ y r D hr w hw s q' hout hfull => ?_⟩
  obtain ⟨O, hO⟩ := exists_mark y r s.1 q' hout
  have hcard : Fintype.card (ball y r) ≤ (2 * kf + 1) ^ 2 := by
    rw [Fintype.card_coe]
    exact (MovesMixture.card_ball_le y r).trans (by gcongr)
  obtain ⟨hS, hmass⟩ := hmarks (ball y r) hcard O
  have := prob_marks y r
  have hmeas : Measurable fun O' : ball y r → G => (rule y r D w).fail (s, O') :=
    (m_fail hw).comp ((measurable_const (a := s)).prodMk measurable_id)
  refine mass_of_on_set (marks y r) hmeas (fun O' => (hw.1 _).1) (fun O' => (hw.1 _).2)
    hS (fun O' hO' => ?_) hc.le hmass
  let z := joinState (s.1, turn y r O' s.1)
  let z' := joinState (s.1, q')
  have hdist : ∀ x, ‖(z x : Amb 3) - z' x‖ ≤ η := by
    rintro (x | x)
    · change ‖(s.1 x : Amb 3) - s.1 x‖ ≤ η
      simpa using hη.le
    · change ‖(turn y r O' s.1 x : Amb 3) - q' x‖ ≤ η
      rw [← hO]
      by_cases hx : x ∈ ball y r
      · rw [turn_in _ _ hx, turn_in _ _ hx]
        exact (hε' _ _ _ (hO' ⟨x, hx⟩)).le
      · rw [turn_out _ _ hx, turn_out _ _ hx, sub_self, norm_zero]
        exact hη.le
  have hl := CompactMoveLipschitz.proof _ 3 (by decide) ℝ w C (by linarith)
    (Hist.smoothBound_mono (hw.2.2.2 1) (le_max_right 1 (Bw 1))) z z'
  have hdiff : |w z - 1| ≤ 1 / 2 := by
    have hh := hl.trans (mul_le_mul_of_nonneg_left (ciSup_le hdist)
      (mul_nonneg (by norm_num) (by linarith) : 0 ≤ 2 * C))
    change |w z - w z'| ≤ 2 * C * η at hh
    rw [show w z' = 1 from hfull] at hh
    convert hh using 1
    dsimp [η]
    field_simp
    ring
  change 1 / 2 ≤ w z
  linarith [(abs_le.mp hdiff).1]

end
end SigmaModel.CompactSquareReplacement
