module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixWindow

/-! The two matrix factors in the common short window (L2040–L2055). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)

local notation "R" => matrixBlocks X₀ Y
local notation "S" => StepOn.freeIn (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩)
  (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z) (matrixBlocks X₀ Y)

include D h in
theorem matrix_read_terms (x : S) (hx : (I).parent x = Y)
    (hY : wide X₀.g Periods.plane X₀.M 21 {Y} ⊆ Periods.plane.ball X₀.M' Y) :
    (X).matAt st R 0 x = (1/2:ℝ) * FormalInput.pathCovRadial I
        (readLegs X₀ Y V (B := B) Z) x x X₀.eps -
      (X).b/2 * (FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z)
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
        FormalInput.tangentLow I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
            (readLegs X₀ Y V (B := B) Z)) x X₀.eps) ∧
    (X).matAt st R 1 x = -(1/4:ℝ) * FormalInput.traceHigh I (readLegs X₀ Y V (B := B) Z) x X₀.eps +
      (X).b/2 * (FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z)
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) x X₀.eps -
        FormalInput.tangentHigh I (readLegs X₀ Y V (B := B) Z) (FormalInput.pathMean I
            (readLegs X₀ Y V (B := B) Z)) x X₀.eps) := by
  obtain ⟨hC,hH,hN⟩ := matrix_read_kernels Z D h
  obtain ⟨hT,hξ,hμ⟩ := matrix_sample_fields Z D h
  have D' := matrix_domain Z D h x hx hY
  have hξt (i : S) : inner ℝ ((X).walkT st R i : Amb n)
      (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 0 := by
    rw [hT]
    exact FormalInput.pathChart_tangent_at I (readLegs X₀ Y V (B := B) Z) h i
  have hμt (i : S) : inner ℝ ((X).walkT st R i : Amb n)
      (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 0 := by
    rw [hT]
    have hu : inner ℝ (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) i X₀.eps)
        (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) i X₀.eps) = 1 := by
      rw [real_inner_self_eq_norm_sq,h.ref_unit,one_pow]
    unfold FormalInput.pathMean
    rw [inner_neg_right,tang,inner_sub_right,real_inner_smul_right,hu,mul_one,sub_self,neg_zero]
  have eξ : (fun y : S => (X).coord V (st).q y) =
      fun y : S => FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) y X₀.eps := funext hξ
  have eμ : (fun y : S => (X).mu st y) =
      fun y : S => FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) y X₀.eps := funext hμ
  constructor
  · unfold StepOn.matAt
    rw [hN,hH,hC]
    dsimp only
    rw [show (st).V = V from rfl,eξ,eμ,FormalInput.traceTerm_zero I
        (readLegs X₀ Y V (B := B) Z) X₀.eps D' x rfl,
      FormalInput.tangentTerm_zero I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) hξt x rfl (X).b,
      FormalInput.tangentTerm_zero I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z)) hμt x rfl (X).b]
    ring
  · unfold StepOn.matAt
    rw [hN,hH,hC]
    dsimp only
    rw [show (st).V = V from rfl,eξ,eμ,FormalInput.traceTerm_one I
        (readLegs X₀ Y V (B := B) Z) X₀.eps D' x rfl,
      FormalInput.tangentTerm_one I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z)) hξt x rfl (X).b,
      FormalInput.tangentTerm_one I (readLegs X₀ Y V (B := B) Z) X₀.eps D' _ hT
          (FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z)) hμt x rfl (X).b]
    ring

end SigmaModel.LowExpansionAux
