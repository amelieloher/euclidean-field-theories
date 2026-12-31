module

public import SigmaModel.Statements.Pred.Prediction
import SigmaModel.Proofs.Pred.Prediction.ColumnData
import SigmaModel.Proofs.Pred.Prediction.ColumnEquations
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.GridFacts.Lift

/-! CutPredictionColumns, P2:L2433. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Prediction

private theorem column_decay (g : Grid) (hg : g.Legal) {a B D : ℝ} (ha : 0 < a)
    (hB : 0 < B) (hD : 0 < D) (P : Lattice → ℝ) (Y z : Lattice)
    (hz : g.liftIndex z = Y)
    (hP : ∀ H, 0 ≤ H →
      (∀ x, |weight g.L a z H x * P x| ≤ B * (2*D)) ∧
      ∀ e, |weight g.L a z H e.1 * grad P e| ≤ B * (2*D) / g.L) :
    ∀ x μ, |P x| + g.L * |P (x + unitStep μ) - P x| ≤
      (4*B*D*Real.exp (2*a)) * Real.exp (-a * stepNorm (g.liftIndex x-Y)) := by
  intro x μ
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  let H := a * stepNorm (x-z) / g.L
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨hp,hgr⟩ := hP H hH
  have hχ : weight g.L a z H x = Real.exp H := by simp [weight,H]
  have hp' := hp x
  have hg' := hgr (x,μ)
  rw [hχ,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] at hp'
  change |weight g.L a z H x * (P (x + unitStep μ) - P x)| ≤ _ at hg'
  rw [hχ,abs_mul,abs_of_nonneg (Real.exp_nonneg _)] at hg'
  have hh : Real.exp H * (|P x| + g.L * |P (x+unitStep μ)-P x|) ≤ 4*B*D := by
    have hmul := mul_le_mul_of_nonneg_left hg' hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at hmul
    nlinarith only [hp',hmul]
  have hd := liftIndex_distance g hg x z
  rw [hz] at hd
  have hdist : a * stepNorm (g.liftIndex x-Y) - 2*a ≤ H := by
    dsimp [H]
    rw [le_div_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left hd ha.le]
  calc
    _ ≤ (4*B*D) / Real.exp H := by
      rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
      exact hh
    _ = (4*B*D) * Real.exp (-H) := by rw [Real.exp_neg,div_eq_mul_inv]
    _ ≤ _ := by
      rw [mul_assoc (4*B*D),← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem CutPredictionColumns.proof : CutPredictionColumns.Stmt := by
  intro φ hφ a B ha hB
  obtain ⟨U,hU,hq⟩ := CompactGridFacts.Q_uniform hφ
  let V := max 1 U
  let D := Real.exp (4*a) * V
  refine ⟨a,4*B*D*Real.exp (2*a),ha,by positivity,80,by omega,?_⟩
  intro g hg hL K G hG hK hKr hGb hsup
  have hLp : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hGb' : ObsFold.AbsBound G := abs_bound_exp (a := a/g.L) (B := B*(g.L:ℝ)^2)
    (by positivity) (by positivity) (fun x y => by
      rw [show -(a/(g.L:ℝ)) * stepNorm (x-y) = -a * stepNorm (x-y)/g.L by ring]
      exact hGb x y)
  have hQ (Y x) : g.Q φ Y x ≤ V / (g.L : ℝ)^2 :=
    (hq g hg hL Y x).trans (by gcongr; exact le_max_right _ _)
  refine ⟨?_,column_row_mass g hφ K G hG hGb' hK hKr
    (fun Y => ((CompactLiftGrid.proof φ hφ g hg (by omega)).2.1 Y).2)⟩
  intro x Y μ
  obtain ⟨z,hz,hdata⟩ := column_data g hg hφ (by omega) ha (le_max_left 1 U) hQ Y
  have hs := column_solves g hφ K G hG hGb' hKr Y
  apply column_decay g hg ha hB (by positivity : 0 < D) _ Y z hz ?_ x μ
  intro H hH
  have h := hsup _ _ hs z H (D/g.L) (D/(g.L : ℝ)^2) hH
    (by positivity) (by positivity) (hdata H hH)
  have he : g.L * (D/g.L) + (g.L : ℝ)^2 * (D/(g.L : ℝ)^2) = 2*D := by
    field_simp
    ring
  simpa only [he] using h

end SigmaModel

