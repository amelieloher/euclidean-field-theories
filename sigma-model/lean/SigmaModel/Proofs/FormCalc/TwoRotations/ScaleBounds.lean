module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Proofs.FormCalc.TwoRotations.PairingBounds
import SigmaModel.Proofs.FormCalc.TwoRotations.FormScales
import SigmaModel.Proofs.FormCalc.TwoRotations.SmallDimension
import SigmaModel.Proofs.FormCalc.TwoRotations.ScoreClass

/-!
# TwoRotations and RotationScore
Proof of the separated-label estimates in L4836–L4865 and L5924–L5968,
using the finite scale telescoping of the two graph residuals.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open TwoRotations

variable {𝕜 ι κ κ' : Type} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype κ'] {n p : ℕ}

private theorem minCost_nonneg {ν : Measure (Config ι n)} (w : ι → ℝ)
    (A : FormSp 𝕜 ν p) : 0 ≤ minCost w A := sq_nonneg _

theorem wedge_scale_bound
    (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))
    (A : FormSp 𝕜 (expLaw D.U) 1) (B : FormSp 𝕜 (expLaw D.U') 1)
    (v : ℝ) (hv : 0 < v)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 2 × PairSp 𝕜 (expLaw D.potential) 1))
    (hV : V ∈ hodgeGraph 𝕜 (expLaw D.potential) (fun _ => v) 1)
    (hs : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 2,
      ((I 0).1 ∈ Set.range D.s ↔ (I 1).1 ∈ Set.range D.s) →
      (V.fst : Config ι n → Arr 𝕜 ι n 2) q I = 0)
    (L : ℝ) (N : ℕ) (hL : 1 ≤ L) :
    ‖⟪wedgeForm D.data A B, V.fst⟫_𝕜‖ ≤
      (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1), (L ^ m)⁻¹ *
        √(minCost (fun _ => v / L ^ m) A * minCost (fun _ => v / L ^ m) B) +
        (L ^ N)⁻¹ * (‖A‖ * ‖B‖)) * ‖V‖ := by
  by_cases hn : 2 ≤ n
  · let R := formResiduals v L hv hL A
    let S := formResiduals v L hv hL B
    have hh := residual_pairing_le R S (wedgePairing D hn v V hV hs)
      hL (norm_nonneg V) N
    rw [wedgePairing_apply] at hh
    simp only [R, S, formResiduals_size] at hh
    simp_rw [← Real.sqrt_mul (minCost_nonneg _ A)] at hh
    exact hh
  · rw [small_form_zero (by omega : n ≤ 1) V.fst, inner_zero_right, norm_zero]
    have hLp : 0 < L := by linarith
    positivity

theorem score_scale_bound
    (D : SeparateSystem (ι := ι) (κ := κ) (κ' := κ') (n := n))
    (A : FormSp 𝕜 (expLaw D.U) 1) (B : FormSp 𝕜 (expLaw D.U') 0)
    (v : ℝ) (hv : 0 < v)
    (V : WithLp 2 (FormSp 𝕜 (expLaw D.potential) 1 × PairSp 𝕜 (expLaw D.potential) 0))
    (hV : V ∈ hodgeGraph 𝕜 (expLaw D.potential) (fun _ => v) 0)
    (hs : ∀ᵐ q ∂expLaw D.potential, ∀ I : Idx ι n 1,
      (I 0).1 ∈ Set.range D.t → (V.fst : Config ι n → Arr 𝕜 ι n 1) q I = 0)
    (L : ℝ) (N : ℕ) (hL : 1 ≤ L) :
    ‖⟪scalarForm D.data A B, V.fst⟫_𝕜‖ ≤
      (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1), (L ^ m)⁻¹ *
        √(minCost (fun _ => v / L ^ m) A * minCost (fun _ => v / L ^ m) B) +
        (L ^ N)⁻¹ * (‖A‖ * ‖B‖)) * ‖V‖ := by
  by_cases hn : 2 ≤ n
  · let R := formResiduals v L hv hL A
    let S := formResiduals v L hv hL B
    have hh := residual_pairing_le R S (scorePairing D hn v V hV hs)
      hL (norm_nonneg V) N
    rw [scorePairing_apply] at hh
    simp only [R, S, formResiduals_size] at hh
    simp_rw [← Real.sqrt_mul (minCost_nonneg _ A)] at hh
    exact hh
  · rw [small_form_zero (by omega : n ≤ 1) V.fst, inner_zero_right, norm_zero]
    have hLp : 0 < L := by linarith
    positivity

end SigmaModel.FormCalc
