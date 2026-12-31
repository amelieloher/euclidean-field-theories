module

public import SigmaModel.Proofs.Step.WindowRetained.CommonValues
public import SigmaModel.Proofs.Step.WindowRetained.FiniteEval
public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets
public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail
public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! The full and displacement-truncated coefficient sums at a common pole,
LowWindowRetainedBound, L2036–L2055. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux StepEvaluation

variable {n : ℕ} {X₀ : StepData} {K : ℝ}
  (P : PlaneInputs n X₀ K)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)

variable (Y o : Lattice) (B : Finset Lattice)
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

private theorem evaluation_sub {G G' : Type} {n : ℕ} {F H : Gram G G'}
    (ψ : Leg G G' → Amb n) (hF : F.HasEval ψ) (hH : H.HasEval ψ) :
    (F-H).eval ψ = F.eval ψ-H.eval ψ := by
  obtain ⟨hh,he⟩ := hasEval_smul (-1:ℝ) hH
  obtain ⟨_,h⟩ := hasEval_add hF hh
  rw [he,neg_one_mul] at h
  simpa only [neg_one_smul,sub_eq_add_neg] using h

theorem common_formal_tail_identity (V : Config Lattice n) :
    commonFormalValue Y B Z o 8 V - commonCutValue Y B Z o V =
      ∑ j ∈ Finset.range 8, X₀.eps^((j:ℤ)-2) *
        (PowerSeries.coeff j ((I).exponentAt o-(Icut).exponentAt o)).eval
          (readLegs X₀ Y V (B := B) Z) := by
  unfold commonFormalValue commonCutValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hF := noisy_hasEval X₀ Y ((X).noiseField B Z) ((X).free B ∅)
    (noiseField_zero_outside X B Z) _ (exponent_degree I o j) V
  have hH := noisy_hasEval X₀ Y ((X).noiseField B Z) ((X).free B ∅)
    (noiseField_zero_outside X B Z) _ (exponent_degree Icut o j) V
  unfold readLegs
  rw [map_sub,evaluation_sub _ hF hH]
  ring

theorem common_formal_tail (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ)
      (_P : PlaneInputs n X₀ K), 1 ≤ K → X₀.IsLarge s J → 9 ≤ s →
      1000*K ≤ J → 4*(3:ℝ)^8 ≤ J →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => commonFormalValue Y B Z o 8 V - commonCutValue Y B Z o V)
        (72*C^12000*X₀.big^108000*X₀.eps^6) := by
  obtain ⟨D,hD,hjet⟩ := coefficient_smoothLe n
  refine ⟨D,hD,?_⟩
  intro X₀ K J s P hK hX hs hJ hJ' Y o B Z hZ
  have hX' : X₀.IsLarge 9 J := Tools.isLarge_mono hX hs (by linarith) le_rfl
  let JI := X₀.shortIn n
  let Jcut := cutFormal JI (X₀.M/1000)
  let F := fun j => PowerSeries.coeff j (JI.exponentAt o - Jcut.exponentAt o)
  let A := 9*(D*X₀.big^9)^12000*X₀.eps^6
  have hterm (j : ℕ) (hj : j < 8) :
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => X₀.eps^((j:ℤ)-2)*(F j).eval (readLegs X₀ Y V (B := B) Z)) A := by
    have hd : LetterDegree 3000 (F j) := by
      dsimp [F]
      rw [map_sub]
      exact (exponent_degree JI o j).sub (exponent_degree Jcut o j)
    have hh := hjet X₀ J hX' hJ' Y B Z K hK hZ (F j) 3000
      (K*Real.exp (-K⁻¹*X₀.M)) hd (P.coeffTail o j (by omega))
    have hg := hX.normal.eps_pos
    apply smoothLe_mono_real (smoothLe_mul_const hh (X₀.eps^((j:ℤ)-2)))
    rw [abs_of_nonneg (zpow_nonneg hg.le _)]
    have hb := scaled_coefficient_tail X₀ hX hK hJ (by omega) j
    dsimp [A]
    calc
      _ = 9*(X₀.eps^((j:ℤ)-2)*(K*Real.exp (-K⁻¹*X₀.M)))*(D*X₀.big^9)^12000 := by ring
      _ ≤ 9*X₀.eps^6*(D*X₀.big^9)^12000 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
      _ = _ := by ring
  have hs' := smoothLe_sum_real (Finset.range 8) _ (fun _ => A)
    (fun j hj => hterm j (Finset.mem_range.mp hj))
  apply smoothLe_mono_real (Tools.smoothLe_congr_test
    (hX.ratioU.1.trans_le hX.ratioU.2.1) hs'
    (fun V _ => (common_formal_tail_identity Y o B Z V).symm))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp [A]
  rw [mul_pow,← pow_mul]
  ring_nf
  rfl

end SigmaModel.WindowRetained.CommonRead

