module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S8a.Cumbd.Factors
import Phi44.Proofs.S8a.Expand.Jets
import Phi44.Proofs.S8b.Zstep.WindowBounds
import Phi44.Proofs.S8b.Zstep.ReferenceEnvelopes
import Phi44.Proofs.S8b.Zstep.FieldDerivative

/-! The derivative envelopes and smallness needed at the fitted stiffness
on a shooting window, paper lines 2438–2444. -/

open Finset Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fixed

/-- Upper bounds for the second through fifth field derivatives at a
window point, together with the smallness tests for the fitted equation.
The constants can use the fixed window parameters. -/
public theorem window_energy_jets {b N m : ℕ} [NeZero b] [NeZero N]
    {cst : AdmConstants} {t K W g ν r gm E C c : ℝ} {H : TorusField N → ℝ}
    (hw : InWindow b m N cst t K W g 0 H ν r gm)
    (hρ : 0 < cst.ϱ') (hρc : cst.ϱ' ≤ c) (hK : 0 < K) (hW : 0 ≤ W)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hgm : gm ≤ 1)
    (hInv : ∀ x y, |(refCov b m N ν t)⁻¹ x y| ≤ C * Real.exp (-c * torusDist x y))
    (hT : ∀ x y, |refInvDerivT b m N ν t x y| ≤ C * Real.exp (-c * torusDist x y))
    (hExpand : (∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      DerivBound cst.ϱ' k (expandRemainder b m N ν t gm H) (E * W * gm ^ 2)) ∧
      ∀ φ x y, |hessian H φ x y - (refCov b m N ν t)⁻¹ x y| ≤
        E * (1 + W * gm) * gm * envGrowth cst.ϱ' 1 ![x, y] φ) :
    let S := (2 * (1 - Real.exp (-(cst.ϱ' / 2)))⁻¹) ^ 4
    let D := cst.ς ^ 2 * K ^ 2 + 2 * S * K ^ 3
    (∀ x y, |coordB b m N t H ν x y| ≤ (1 + 2 * C) * W * gm ^ 2 * env cst.ϱ' 1 ![x, y]) ∧
    DerivBound cst.ϱ' 2 H (C + E * (1 + W) * gm) ∧
    DerivBound cst.ϱ' 3 H (2 * S * D * gm) ∧
    DerivBound cst.ϱ' 4 H (D * gm) ∧
    DerivBound cst.ϱ' 5 H (E * W * gm ^ 2) := by
  dsimp only
  let S := (2 * (1 - Real.exp (-(cst.ϱ' / 2)))⁻¹) ^ 4
  let D := cst.ς ^ 2 * K ^ 2 + 2 * S * K ^ 3
  have hD : 0 ≤ D := by dsimp [D, S]; positivity
  have hg := hw.2.2.2.2.1
  have hc := hw.2.2.1
  have h₄ : DerivBound cst.ϱ' 4 H (D * gm) :=
    zstep_window_fourth_bound hw hρ hK hgm
  have hen (x y : TorusSite N) :
      Real.exp (-c * torusDist x y) ≤ env cst.ϱ' 1 ![x, y] :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρc) (Real.sqrt_nonneg _))).trans
      (zstep_exp_dist_le_env cst.ϱ' x y)
  refine ⟨?_, ?_, ?_, h₄, ?_⟩
  · intro x y
    have hh := zstep_window_coordB_bound hw (fun x y =>
      (hT x y).trans (mul_le_mul_of_nonneg_left (hen x y) hC)) x y
    exact hh.trans_eq (by ring)
  · intro φ ys
    let x := ys 0
    let y := ys 1
    have he : (![x, y] : Fin 2 → TorusSite N) = ys := by
      funext i
      fin_cases i <;> rfl
    rw [← he]
    change |hessian H φ x y| ≤ _
    have h := hExpand.2 φ x y
    have hQ := (hInv x y).trans (mul_le_mul_of_nonneg_left
      (hen x y) hC)
    have hQ' : |(refCov b m N ν t)⁻¹ x y| ≤ C * envGrowth cst.ϱ' 1 ![x, y] φ :=
      hQ.trans (mul_le_mul_of_nonneg_left (zstep_env_le_growth cst.ϱ' _ φ) hC)
    have hB : E * (1 + W * gm) * gm ≤ E * (1 + W) * gm := by
      gcongr
      exact mul_le_of_le_one_right hW hgm
    have ht := abs_add_le (hessian H φ x y - (refCov b m N ν t)⁻¹ x y) ((refCov b m N ν t)⁻¹ x y)
    rw [sub_add_cancel] at ht
    have hh := ht.trans
      (add_le_add (h.trans (mul_le_mul_of_nonneg_right hB (Cumbd.envelope_nonneg _ _ _))) hQ')
    exact hh.trans_eq (by ring)
  · intro φ ys
    have hz := Expand.even_entry_odd_zero (hc.1.2.2.1.of_le (by norm_num) : ContDiff ℝ 4 H)
      (by decide : (3 : ℕ) ≤ 4) hc.1.2.2.2.1 (by decide : Odd (3 : ℕ)) ys
    have hh := zstep_field_entry_from_zero_le (k := 3) (hc.1.2.2.1.of_le (by norm_num))
      hρ (mul_nonneg hD hg.le) h₄ φ ys
    rw [hz, sub_zero] at hh
    simpa only [S, D, mul_assoc] using hh
  · intro φ ys
    have hh := Expand.remainder_entry (b := b) (m := m) (ν := ν) (t := t) (g := gm) hc.1.2.2.1 (by decide : 1 ≤ (5 : ℕ)) (by decide) φ ys
    rw [Expand.quartic_entry_high (by decide : 4 < (5 : ℕ)), sub_zero,
      Expand.refQuad_entry_high (by decide : 3 ≤ (5 : ℕ)), sub_zero] at hh
    rw [← hh]
    exact hExpand.1 5 (by decide) (by decide) φ ys

end Phi44.Proofs.Fixed
