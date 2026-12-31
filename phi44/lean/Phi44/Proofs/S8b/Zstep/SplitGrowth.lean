module

public import Phi44.Defs.S8b.BareDerivative
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8b.Zstep.MassSplit
import Phi44.Proofs.S8b.Zstep.Growth
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S8b.Zstep.Remainder

/-! # The mass split lies in the growth domains of both interpolation formulas -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

/-- The two observables used in the differentiated interpolation have the
required exponential growth. The first- and second-order estimates use one
common coefficient, independent of the side of the torus. -/
public theorem zstep_split_growth {ρ ν t ε V C : ℝ} {D : TorusField N → ℝ}
    (hρ : 0 < ρ) (hε : DerivRemainderLE b m N ρ ν t D ε)
    (hEven : ∀ φ, D (-φ) = D φ) (hV : ∀ y, refCov b m N ν t y y ≤ V) (hC : 0 ≤ C)
    (hQ : ContDiff ℝ 2 (massQuad b m N ν t))
    (hQj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j (massQuad b m N ν t) C) :
    let Q := massQuad b m N ν t
    let z := zCirc b m N ν t D
    let F (φ : TorusField N) := D φ - z * Q φ
    let W := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
    let A := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
    let L := 1 + A + 2 * W * A
    0 < L ∧ HasExpGrowthDerivsThrough 0 D ∧ HasExpGrowthDerivsThrough 3 F ∧
    (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j F (L * ε)) ∧
    (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j D (|z| * C + L * ε)) ∧
    matrixTotal (refAvgHessian b m N ν t F) = 0 ∧
    (∀ x, ∑ y, Real.exp (ρ * torusDist x y) * |refAvgHessian b m N ν t F x y| ≤ ε) ∧
    DerivBound ρ 3 F ε := by
  dsimp only
  let Q := massQuad b m N ν t
  let z := zCirc b m N ν t D
  let F (φ : TorusField N) := D φ - z * Q φ
  let W := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
  let A := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
  let L := 1 + A + 2 * W * A
  have hε₀ := zstep_remainder_nonneg hε
  obtain ⟨hF, _, _, hTotal, hRows, hF₃, hF₁, hF₂⟩ := zstep_mass_split hρ hε hEven hV
  have hL : 0 < L := by dsimp [L, A, W]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hFj (j : ℕ) (hj : j ∈ ({1, 2} : Finset ℕ)) : DerivBound ρ j F (L * ε) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact zstep_jet_mono hF₁ (mul_le_mul_of_nonneg_right (show 2 * W * A ≤ L by dsimp [L]; linarith) hε₀)
    · exact zstep_jet_mono hF₂ (mul_le_mul_of_nonneg_right (show A ≤ L by dsimp [L]; nlinarith) hε₀)
  have heq : D = fun φ => z * Q φ + F φ := funext fun _ => (add_sub_cancel _ _).symm
  have hDj (j : ℕ) (hj : j ∈ ({1, 2} : Finset ℕ)) : DerivBound ρ j D (|z| * C + L * ε) := by
    have hjk : (j : WithTop ℕ∞) ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h <;> rw [h] <;> norm_num
    have hf : ContDiff ℝ j F := hF.of_le (hjk.trans (by norm_num))
    have hq : ContDiff ℝ j Q := hQ.of_le hjk
    rw [heq]
    exact zstep_jet_add (contDiff_const.mul hq) hf (zstep_jet_mul hq (hQj j hj) z) (hFj j hj)
  have hD₂ : ContDiff ℝ 2 D := (hε.contDiff b m _).of_le (by norm_num)
  have hDg := zstep_hasExpGrowthDerivs_of_bounds (k := 2) (by norm_num) hρ hD₂
    (fun _ => |z| * C + L * ε) (fun _ _ _ => by positivity)
    (fun j hj hj' => hDj j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
  have hFg := zstep_hasExpGrowthDerivs_of_bounds (k := 3) (by norm_num) hρ hF
    (fun i => if i = 3 then ε else L * ε) (fun i _ _ => by split_ifs <;> positivity)
    (fun j hj hj' => by
      by_cases h : j = 3
      · rw [ite_eq_left h, h]
        exact hF₃
      · rw [ite_eq_right h]
        exact hFj j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
  exact ⟨hL, ⟨hDg.1.of_le (by norm_num), fun j hj => hDg.2 j (hj.trans (by norm_num))⟩,
    hFg, hFj, hDj, hTotal, hRows, hF₃⟩

end Phi44.Proofs
