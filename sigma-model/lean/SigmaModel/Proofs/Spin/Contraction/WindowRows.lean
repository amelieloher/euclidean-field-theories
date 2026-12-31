module

public import SigmaModel.Proofs.Spin.Contraction.RealizedRows
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff

/-!
# Prediction bounds on the lifted spin windows

L3439–L3443. On the auxiliary square, the centered output weight has
exact periodic distance, and folding can only decrease the fine input
distance.
-/

public section

namespace SigmaModel.SpinContraction

open DriftHighPrediction ObsTorus
open scoped Matrix

/-- The input label in the auxiliary torus, centred at the ancestor block. -/
@[expose] noncomputable def inputLabel {L r : ℕ} [NeZero L] (g : StepGrid) (o x : Lattice) :
    (spinAux L r).Grp 0 :=
  ((spinAux L r).per 0).proj (x - g.mat *ᵥ g.index o)

theorem inputLabel_block {L r : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hg : (ordinaryGrid φ L).IsLawful) (o : Lattice) :
    ((spinAux L r).per 0).blockOf (ordinaryGrid φ L) ((spinAux L r).per 1)
      (inputLabel (r := r) (ordinaryGrid φ L) o o) = 0 := by
  let g := ordinaryGrid φ L
  let P := (spinAux L r).per 0
  let Q := (spinAux L r).per 1
  unfold inputLabel
  rw [blockOf_project hg (auxiliary_coarse φ L r)]
  have h := hg.index_add (o - g.mat *ᵥ g.index o) (g.index o)
  rw [sub_add_cancel] at h
  have he : g.index (o - g.mat *ᵥ g.index o) = 0 := by
    apply add_right_cancel (b := g.index o)
    simpa only [zero_add] using h.symm
  change Q.proj (g.index (o - g.mat *ᵥ g.index o)) = 0
  rw [he, map_zero]

theorem inputLabel_dist_le {L r : ℕ} [NeZero L] (g : StepGrid) (o x : Lattice) :
    ((spinAux L r).per 0).dist (inputLabel g o o) (inputLabel g o x) ≤ euclNorm (x - o) := by
  unfold inputLabel
  have h := ObsTorus.dist_sub_le ((spinAux L r).per 0)
    (o - g.mat *ᵥ g.index o) (x - g.mat *ᵥ g.index o)
  rw [sub_sub_sub_cancel_right, show o - x = -(x - o) by abel, euclNorm_neg] at h
  exact h

theorem aux_output_dist {L r : ℕ} [NeZero L] (y : (spinAux L r).Grp 1) :
    ((spinAux L r).per 1).dist 0 y = euclNorm (((spinAux L r).per 1).lift y) := by
  have H := square_dist_eq_lift (0 : (spinAux L r).Grp 1) y
  simpa only [sub_zero] using H

/-- Fixed-centre quadratic weights give the exact fine-window comparison of L3441. -/
theorem window_prediction_rows (hPred : Prediction.Stmt) (n : ℕ) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧ 3 ≤ L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (b c C : ℝ) (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      let X := spinAux L (spinRadius 1 b)
      let g := ordinaryGrid φ L
      ∀ (o : Lattice) (w : X.Grp 1 → Amb n),
        (∀ y, ‖w y‖ ≤ euclNorm ((X.per 1).lift y) ^ 2) →
        let u := fun x : Lattice => ∑ y, D.ops.pred (inputLabel g o x) y • w y
        ‖u o‖ ≤ B ∧ ∀ x, ‖u x - u o‖ ≤ B / L * euclNorm (x - o) ^ 2 := by
  obtain ⟨B, L₀, hB, hL₀, hrows⟩ := realized_quadratic_rows hPred n φ A F
  refine ⟨B, L₀, hB, hL₀, ?_⟩
  intro L _ hL b c C σpoly C_L A₀ d D O hD X g o w hw
  obtain ⟨_, _, _, _, K, i, κ, C₀, ε, ε', hg, _, hreal⟩ := hD
  have hreg := hreal.1.grid.lawful
  rw [hg] at hreg
  have hweights (y : X.Grp 1) : ‖w y‖ ≤
      (X.per 1).dist ((X.per 0).blockOf g (X.per 1) (inputLabel g o o)) y ^ 2 := by
    rw [inputLabel_block hreg, aux_output_dist]
    exact hw y
  have H := hrows L hL b c C σpoly C_L A₀ d D O
    ⟨by assumption, by assumption, by assumption, by assumption, K, i, κ, C₀, ε, ε', hg,
      by assumption, hreal⟩ (inputLabel g o o) w hweights
  obtain ⟨hcentre, hnear, hfar⟩ := H
  refine ⟨hcentre, fun x => ?_⟩
  let t := (X.per 0).dist (inputLabel g o o) (inputLabel g o x)
  have ht : t ≤ euclNorm (x - o) := inputLabel_dist_le g _ _
  have ht₀ : 0 ≤ t := dist_nonneg _ _ _
  by_cases hx : x = o
  · subst x
    simp [euclNorm]
  have hdist := SpinCutoffBounds.one_le_distance hx
  have hL' : 0 ≤ B / (L : ℝ) := by positivity
  by_cases h : t ≤ L
  · exact (hnear _ h).trans (mul_le_mul_of_nonneg_left
      (ht.trans (by nlinarith only [hdist])) hL')
  · exact (hfar _ (le_of_not_ge h)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht₀ ht _) hL')

end SigmaModel.SpinContraction
