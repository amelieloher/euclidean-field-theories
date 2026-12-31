module

public import YMFlow.M1.Proofs.Rows.Term
public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.SUChart.SUChart08

/-!
# The sum of the terms of `W` (Statement 5.6)

The terms `α a_Y(θ_x U)`, over `(x, Y)`, are absolutely summable with sum `α · torusSum a U`, because
`|a_Y(V)| ≤ ‖a_Y‖_{C^0}` and `Σ_Y ‖a_Y‖_{C^0} < ∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Rows

variable {N : ℕ}

theorem cNorm_summable {c : ℝ} (hc : 0 < c) {C0 : ℝ} (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ)
    (hs : ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) *
      cNorm (a Y) Y 0 ≤ ENNReal.ofReal C0) :
    (∀ Y, cNorm (a Y) Y 0 ≠ ⊤) ∧ Summable fun Y => (cNorm (a Y) Y 0).toReal := by
  have h1 : ∀ Y, cNorm (a Y) Y 0 ≤ ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) *
      cNorm (a Y) Y 0 := fun Y => by
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have h2 : ∑' Y, cNorm (a Y) Y 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((ENNReal.tsum_le_tsum h1).trans hs)
  exact ⟨fun Y => ne_top_of_le_ne_top h2 (ENNReal.le_tsum Y), ENNReal.summable_toReal h2⟩

theorem torusTerm_one {L : ℕ+} (f : Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) :
    torusTerm f x (1 : Field (Torus L) (SU N)) = f 1 := rfl

theorem hasSum_W {L : ℕ+} {c : ℝ} (hc : 0 < c) {C0 : ℝ} (β : ℝ)
    (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (ha1 : ∀ Y, a Y 1 = 0)
    (hs : ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * (dOrigin Y : ℝ))) *
      cNorm (a Y) Y 0 ≤ ENNReal.ofReal C0) (U : Field (Torus L) (SU N)) :
    HasSum (fun p : Pt (Torus L) × Finset (Link ℤ) => termFn β (a p.2) p.1 U)
      (β * torusSum a U) := by
  obtain ⟨hfin, hg⟩ := cNorm_summable hc a hs
  set V : Pt (Torus L) → Field ℤ (SU N) := fun x => translate (liftPt x) (periodic L U) with hV
  have hf : ∀ p : Pt (Torus L) × Finset (Link ℤ), termFn β (a p.2) p.1 U = β * a p.2 (V p.1) := by
    intro p
    simp only [termFn, torusTerm_one, ha1, sub_zero]
    rfl
  have hb : ∀ p : Pt (Torus L) × Finset (Link ℤ),
      ‖termFn β (a p.2) p.1 U‖ ≤ |β| * (cNorm (a p.2) p.2 0).toReal := fun p => by
    rw [hf, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Lib.SUChart.abs_le_cNorm (a p.2) p.2 _ (hfin _)) (abs_nonneg _)
  have hsm : Summable fun p : Pt (Torus L) × Finset (Link ℤ) => |β| * (cNorm (a p.2) p.2 0).toReal := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    exact ⟨fun x => hg.mul_left _, Summable.of_finite⟩
  have hsum : Summable fun p : Pt (Torus L) × Finset (Link ℤ) => termFn β (a p.2) p.1 U :=
    Summable.of_norm_bounded hsm hb
  convert hsum.hasSum using 1
  rw [hsum.tsum_prod, tsum_fintype]
  unfold torusSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun Y => (hf (x, Y)).symm

end YMFlow.M1.Rows
