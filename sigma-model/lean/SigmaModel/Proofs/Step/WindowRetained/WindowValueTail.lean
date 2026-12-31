module

public import SigmaModel.Proofs.Step.WindowRetained.WindowValueLocal
public import SigmaModel.Proofs.Step.WindowRetained.SamplePathJets
public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientBounds
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes
public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail

/-! Global Gaussian polynomial bounds for the finite-window coefficients,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux StepEvaluation WindowTail

theorem window_term_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K : ℝ), 1 ≤ K → X₀.IsNormal →
      0 ≤ X₀.u' → X₀.u'*(1+2*(X₀.M':ℝ))^8 ≤ 1 →
      ExponentCoefficientBounds n X₀ K →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
        (L : Finset (Leg Lattice Lattice)) (j : ℕ), j ≤ 5 →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => X₀.eps^j*(((X₀.shortIn n).term j o).inWindow L).eval
          (readLegs X₀ Y V (B := B) Z))
        (9*K*(C*X₀.b^6000*(1+((n:ℝ)+1)*‖Z‖)^6000)) := by
  obtain ⟨C,hC,hjet⟩ := noisy_eval_jet n 3000
  refine ⟨C,hC,?_⟩
  intro X₀ K hK hX hu hsmall hcoef Y o B Z L j hj
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  let T := ((n:ℝ)+1)*‖Z‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hz (x : Lattice) : ‖X.noiseField B Z x‖ ≤ T := by
    by_cases hx : x ∈ X.free B ∅
    · simpa [StepOn.noiseField,hx,T] using noise_vector_norm Z ⟨x,hx⟩
    · rw [noiseField_zero_outside X B Z x hx,norm_zero]
      exact hT
  let F := ((X₀.shortIn n).term j o).inWindow L
  have hF : LetterDegree 3000 F := degree_inWindow (exponent_degree _ _ _) L
  have hN : F.NormLe (fun _ => 1) K := norm_inWindow (hcoef.norm o (j+2) (by omega)) L
  have H := smoothLe_of_unit_jet X₀ Y
    (fun V => hjet X₀ Y V (X.noiseField B Z) (X.free B ∅) T K hX.strength hT hz
      (noiseField_zero_outside X B Z) F hF hN)
    (noisy_depends X₀ Y (X.noiseField B Z) F) hsmall hu
  obtain ⟨he,he₁,_,_⟩ := eps_properties X₀ hX.strength
  apply smoothLe_mono_real (smoothLe_mul_const H (X₀.eps^j))
  rw [abs_of_nonneg (pow_nonneg he.le _)]
  change X₀.eps^j*((8+1:ℝ)*(K*(C*X₀.b^6000*(1+T)^6000))) ≤ _
  have hpos : 0 ≤ (8+1:ℝ)*(K*(C*X₀.b^6000*(1+T)^6000)) := by positivity
  calc
    _ ≤ 1*((8+1:ℝ)*(K*(C*X₀.b^6000*(1+T)^6000))) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ he.le he₁) hpos
    _ = _ := by
      rw [one_mul,show (8+1:ℝ) = 9 by norm_num]
      dsimp only [T]
      ac_rfl

theorem window_value_tail (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K : ℝ), 1 ≤ K → X₀.IsNormal →
      0 ≤ X₀.u' → X₀.u'*(1+2*(X₀.M':ℝ))^8 ≤ 1 →
      ExponentCoefficientBounds n X₀ K →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
        (L : Finset (Leg Lattice Lattice)) (j : ℕ), j ≤ 6 →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (windowFormalValue Y B Z o L j) (C*K*X₀.b^6000*(1+‖Z‖)^6000) := by
  obtain ⟨C,hC,h⟩ := window_term_tail n
  let D := 54*C*((n:ℝ)+1)^6000
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  refine ⟨D,hD,?_⟩
  intro X₀ K hK hX hu hsmall hcoef Y o B Z L j hj
  let T := ((n:ℝ)+1)*‖Z‖
  let A := 9*K*(C*X₀.b^6000*(1+T)^6000)
  have hA : 0 ≤ A := by dsimp [A,T]; positivity [hX.strength]
  have hZT : 1+T ≤ ((n:ℝ)+1)*(1+‖Z‖) := by
    dsimp [T]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  let f (i : ℕ) (V : Config Lattice n) := X₀.eps^i *
    (((X₀.shortIn n).term i o).inWindow L).eval (readLegs X₀ Y V (B := B) Z)
  have H := smoothLe_sum_real (Finset.range j) f (fun _ => A)
    (fun i hi => h X₀ K hK hX hu hsmall hcoef Y o B Z L i (by
      have := Finset.mem_range.mp hi
      omega))
  apply smoothLe_mono_real H
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ ≤ 6*A := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hA
    _ ≤ 6*(9*K*(C*X₀.b^6000*(((n:ℝ)+1)*(1+‖Z‖))^6000)) := by
      dsimp only [A]
      gcongr
    _ = _ := by
      dsimp only [D]
      rw [mul_pow,← show (6*9:ℝ) = 54 by norm_num]
      ac_rfl

end SigmaModel.WindowRetained.CommonRead
