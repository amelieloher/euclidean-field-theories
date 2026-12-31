module

public import SigmaModel.Proofs.Step.LowExpansion.FormalValue
public import SigmaModel.Proofs.Step.LowExpansion.PlaneEvaluation
public import SigmaModel.Proofs.Step.LowExpansion.PlaneInputs
public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor
public import SigmaModel.Proofs.Step.Contraction.JetSums
public import SigmaModel.Proofs.Tools.StepScale.Scales
public import SigmaModel.Proofs.Step.LowExpansion.ScaleTail
public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-! The exponentially small coefficient difference after displacement truncation (L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical StepEvaluation FormalContraction

theorem evaluation_sub {X X' : Type} {n : ℕ} {F H : Gram X X'} (φ : Leg X X' → Amb n)
    (hF : F.HasEval φ) (hH : H.HasEval φ) :
    (F-H).eval φ = F.eval φ-H.eval φ := by
  obtain ⟨hh,he⟩ := hasEval_smul (-1:ℝ) hH
  obtain ⟨_,h⟩ := hasEval_add hF hh
  rw [he,neg_one_mul] at h
  simpa only [neg_one_smul,sub_eq_add_neg] using h

variable {n : ℕ} {X₀ : StepData} {K J : ℝ} {k : ℕ}
  (P : PlaneInputs n X₀ K)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)
variable (Y : Lattice) (B : Finset Lattice)
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

include P in
theorem cutValue_eval (V : Config Lattice n) (j : ℕ) (hj : j < 8) :
    (PowerSeries.coeff j ((Icut).exponentAt Y)).HasEval (readLegs X₀ Y V (B := B) Z) := by
  obtain ⟨A,hA⟩ := P.grid
  obtain ⟨he,ht⟩ := actual_leg_conditions X₀ Y V ((X).noiseField B Z)
  have he' : inner ℝ (readLegs X₀ Y V (B := B) Z Leg.pole)
      (readLegs X₀ Y V (B := B) Z Leg.pole) = 1 := by
    rw [readLegs,real_inner_self_eq_norm_sq,he,one_pow]
  exact ((FormalInput.numerator_taylor Icut (readLegs X₀ Y V (B := B) Z)
    (cutFormal_stencils I _ P.stencil) (cutFormal_fieldMass I _ P.fieldMass)
    (cutFormal_origin I _ hA.lawful rfl rfl) he' ht Y).coeff j (by omega)).1

include P in
theorem formal_tail_identity (hEval : PlaneEvaluation n X₀ K)
    (hB : Periods.plane.ball X₀.M' Y ⊆ B) (hZ : Z ∈ (X).calm B K)
    (V : Config Lattice n) (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y),
      ‖Periods.plane.diff V e‖ < 4*X₀.u') :
    formalValueAt Y B Z 8 V - cutFormalValue Y B Z V =
      ∑ j ∈ Finset.range 8, X₀.eps^((j:ℤ)-2) *
        (PowerSeries.coeff j ((I).exponentAt Y-(Icut).exponentAt Y)).eval
          (readLegs X₀ Y V (B := B) Z) := by
  unfold formalValueAt cutFormalValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hf : (PowerSeries.coeff j ((I).exponentAt Y)).HasEval
      (readLegs X₀ Y V (B := B) Z) :=
    (hEval Y B hB Z hZ V hV j (Finset.mem_range.mp hj)).1
  rw [map_sub,evaluation_sub _ hf (cutValue_eval P Y B Z V j (Finset.mem_range.mp hj))]
  ring

theorem uniform_formal_tail (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X₀ : StepData) (K J : ℝ) (k : ℕ)
      (_P : PlaneInputs n X₀ K) (_hEval : PlaneEvaluation n X₀ K),
      1 ≤ K → X₀.IsLarge k J → 9 ≤ k → 1000*K ≤ J → 4*(3:ℝ)^8 ≤ J →
      ∀ Y B, Periods.plane.ball X₀.M' Y ⊆ B →
      ∀ Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ,
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => formalValueAt Y B Z 8 V - cutFormalValue Y B Z V)
        (72*C^12000*X₀.big^108000*X₀.eps^6) := by
  obtain ⟨D,hD,hjet⟩ := coefficient_smoothLe n
  refine ⟨D,hD,?_⟩
  intro X₀ K J k P hEval hK hX hk hJ hJ' Y B hB Z hZ
  have hX' : X₀.IsLarge 9 J := Tools.isLarge_mono hX hk (by linarith) le_rfl
  let input := X₀.shortIn n
  let icut := cutFormal input (X₀.M/1000)
  let F := fun j => PowerSeries.coeff j (input.exponentAt Y - icut.exponentAt Y)
  let A := 9*(D*X₀.big^9)^12000*X₀.eps^6
  have hterm (j : ℕ) (hj : j < 8) :
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => X₀.eps^((j:ℤ)-2)*(F j).eval (readLegs X₀ Y V (B := B) Z)) A := by
    have hd : LetterDegree 3000 (F j) := by
      dsimp [F]
      rw [map_sub]
      exact (exponent_degree input Y j).sub (exponent_degree icut Y j)
    have hh := hjet X₀ J hX' hJ' Y B Z K hK hZ (F j) 3000
      (K*Real.exp (-K⁻¹*X₀.M)) hd (P.coeffTail Y j (by omega))
    have hg := (eps_properties X₀ hX.normal.strength).1
    apply smoothLe_mono_real (smoothLe_mul_const hh (X₀.eps^((j:ℤ)-2)))
    rw [abs_of_nonneg (zpow_nonneg hg.le _)]
    have hb := scaled_coefficient_tail X₀ hX hK hJ (by omega) j
    dsimp [A]
    calc
      _ = 9 * (X₀.eps^((j:ℤ)-2)*(K*Real.exp (-K⁻¹*X₀.M))) *
        (D*X₀.big^9)^12000 := by ring
      _ ≤ 9*X₀.eps^6*(D*X₀.big^9)^12000 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by norm_num)) (by positivity)
      _ = _ := by ring
  have hs := smoothLe_sum_real (Finset.range 8) _ (fun _ => A)
    (fun j hj => hterm j (Finset.mem_range.mp hj))
  apply smoothLe_mono_real (Tools.smoothLe_congr_test
    (hX.ratioU.1.trans_le hX.ratioU.2.1) hs
    (fun V hV => (formal_tail_identity P Y B Z hEval hB hZ V hV).symm))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp [A]
  rw [mul_pow,← pow_mul]
  ring_nf
  exact le_rfl

end SigmaModel.LowExpansionAux
