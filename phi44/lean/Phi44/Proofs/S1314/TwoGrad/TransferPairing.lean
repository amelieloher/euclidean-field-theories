module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.TransferError
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# The pairing reduction of Step 1

The error in replacing the first gradient by the intermediate block
sum is paired against the tested gradient. Its normalization by the
intermediate length cancels the scale factor from (T2).
-/

open Filter MeasureTheory

namespace Phi44.Proofs.TwoGrad

/-- Pair the pointwise splitting of (e.difference) against the test
gradient and insert the bounds of (T1) and the tested equation. -/
public theorem transfer_pairing_error (Ch : ObservationChain) (i d : ℕ)
    (hj : i + 1 + d ≤ Ch.M) (α : ℝ)
    (F : TorusField (Ch.side 0) → ℂ) (GF : TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ)
    (Gi : TorusField (Ch.side i) → TorusSite (Ch.side i) → ℂ)
    (v : TorusField (Ch.side (i + 1 + d)) → TorusSite (Ch.side (i + 1 + d)) → ℂ)
    (μ : Measure (TorusField (Ch.side (i + 1 + d))))
    (σ g V H K A B S : ℝ)
    (hσ : 0 ≤ σ) (hg : 0 ≤ g) (hV : 0 ≤ V) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hv : Real.sqrt σ * Real.sqrt V ≤ K) (hh : Real.sqrt H ≤ K) :
    let j := i + 1 + d
    let ℓi := (Ch.b : ℝ) ^ i
    let ℓj := (Ch.b : ℝ) ^ j
    let A₁ := Ch.condExpUpField (i + 1) (d + 1) (by omega)
      (fun ψ y => ∑ x, (Ch.blockSum (i + 1) (d + 1) (by omega) y x : ℂ) * Gi ψ x)
    let G₂ := Ch.spinsToField j hj
      (fun ψ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF ψ x)
    let E := fun ψ y => (↑(ℓi / ℓj) : ℂ) * classicalGrad (Ch.condExpUp (i + 1) (d + 1)
        (by omega) (Ch.spinsTo i (by omega) F)) ψ y - A₁ ψ y
    let G₀ := fun ψ y => (ℓi⁻¹ : ℂ) * A₁ ψ y - (α : ℂ) * G₂ ψ y
    (∀ y, MemLp (fun ψ => v ψ y) 2 μ) →
    (∀ y, MemLp (fun ψ => E ψ y) 2 μ) →
    (∀ y, MemLp (fun ψ => G₀ ψ y) 2 μ) →
    ‖l2InnerField μ v E‖ ≤ A * (g * V + H) ^ (1 / 4 : ℝ) *
      V ^ (1 / 4 : ℝ) * (B * ℓi * S) →
    Real.sqrt σ * ‖l2InnerField μ v (Ch.gradDifference j hj α F GF) -
        l2InnerField μ v G₀‖ ≤ A * B * K * (g + σ) ^ (1 / 4 : ℝ) * S := by
  dsimp only
  intro hv₁ hE hG₀ hT
  let j := i + 1 + d
  let ℓi := (Ch.b : ℝ) ^ i
  let ℓj := (Ch.b : ℝ) ^ j
  let A₁ : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ := Ch.condExpUpField (i + 1) (d + 1) (by omega)
    (fun ψ y => ∑ x, (Ch.blockSum (i + 1) (d + 1) (by omega) y x : ℂ) * Gi ψ x)
  let G₂ := Ch.spinsToField j hj
    (fun ψ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF ψ x)
  let E : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ := fun ψ y => (↑(ℓi / ℓj) : ℂ) * classicalGrad (Ch.condExpUp (i + 1) (d + 1)
    (by omega) (Ch.spinsTo i (by omega) F)) ψ y - A₁ ψ y
  let G₀ : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ := fun ψ y => (ℓi⁻¹ : ℂ) * A₁ ψ y - (α : ℂ) * G₂ ψ y
  have he : Ch.gradDifference j hj α F GF = fun ψ y => 1 * G₀ ψ y + (ℓi⁻¹ : ℂ) * E ψ y := by
    funext ψ y
    rw [one_mul]
    exact gradDifference_split Ch i d hj α F GF Gi ψ y
  change Real.sqrt σ * ‖l2InnerField μ v (Ch.gradDifference j hj α F GF) - l2InnerField μ v G₀‖ ≤ _
  change (∀ y, MemLp (fun ψ => G₀ ψ y) 2 μ) at hG₀
  change (∀ y, MemLp (fun ψ => E ψ y) 2 μ) at hE
  rw [he, l2InnerField_lincomb hv₁ hG₀ hE, one_mul, add_sub_cancel_left, norm_mul]
  have hbase : (0 : ℝ) < Ch.b := by exact_mod_cast Ch.b_pos
  have hℓi : 0 < ℓi := pow_pos hbase i
  have hinv : ‖(ℓi⁻¹ : ℂ)‖ = ℓi⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hℓi.le]
  rw [hinv, ← mul_assoc]
  change ‖l2InnerField μ v E‖ ≤ _ at hT
  calc
    _ ≤ Real.sqrt σ * ℓi⁻¹ * (A * (g * V + H) ^ (1 / 4 : ℝ) *
        V ^ (1 / 4 : ℝ) * (B * ℓi * S)) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = A * B * (Real.sqrt σ * (g * V + H) ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ)) * S := by
      field_simp
    _ ≤ A * B * K * (g + σ) ^ (1 / 4 : ℝ) * S := by
      have hh' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (transfer_fourth_root_le hσ hg hV hH hK hv hh)
          (mul_nonneg hA hB)) hS
      exact hh'.trans_eq (by ring)

end Phi44.Proofs.TwoGrad
