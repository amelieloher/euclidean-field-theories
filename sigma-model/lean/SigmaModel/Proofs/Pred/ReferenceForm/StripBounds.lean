module

public import SigmaModel.Statements.Pred.Forms
public import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Loc.LogDetCorrection.SymbolBounds

/-! Reference coefficient and relative symbol bounds, P2:L2384, L2400–2404. -/

public section

open scoped ENNReal
open SigmaModel.Pred

namespace SigmaModel.PredReference

open FreeStep DriftSchur LocLogDetCorrectionAnalysis

theorem latticeSize_eq_stepNorm (x : Lattice) : latticeSize x = (stepNorm x : ℝ) := by
  simp [latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs, Int.cast_abs]

theorem weighted_to_abs {κ : Lattice → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |κ x|) :=
  hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
    calc
      |κ x| = |κ x| * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg hh (by rw [latticeSize_eq_stepNorm]; positivity)))
        (abs_nonneg _)

private theorem real_symbol_sub {κ ψ : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|)) (hψ : Summable (fun x => |ψ x|))
    (p : Fin 2 → ℝ) :
    formSymbol (κ - ψ) p = formSymbol κ p - formSymbol ψ p := by
  have hs (k : Lattice → ℝ) (hk : Summable (fun x => |k x|)) :
      Summable (fun x => k x * Real.cos (∑ i, p i * (x i : ℝ))) := by
    apply Summable.of_norm
    refine hk.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq
      (mul_one _)
  simp only [formSymbol, Pi.sub_apply, sub_mul]
  exact (hs κ hκ).tsum_sub (hs ψ hψ)

theorem strip_relative_symbol {h : ℝ} (hh : 0 < h) :
    ∃ M : ℝ, 0 < M ∧ ∀ {κ ψ : Lattice → ℝ} {E : ℝ}, 0 ≤ E →
      Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
      Summable (fun x => |ψ x| * Real.exp (h * latticeSize x)) →
      (∀ x, (κ - ψ) (quarterTurn x) = (κ - ψ) x) →
      (∑' x, (κ - ψ) x) = 0 →
      driftStripNorm (κ - ψ) h ≤ ENNReal.ofReal E →
      ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
      |formSymbol κ p - formSymbol ψ p| ≤ M * E * latticeSymbol p := by
  obtain ⟨C, hC, hvanish⟩ := stripVanishingBounds hh
  refine ⟨C * (Real.pi ^ 2 / 4), by positivity, ?_⟩
  intro κ ψ E hE hκ hψ ht hz hstrip p hp
  let δ := κ - ψ
  have hs := weighted_sub hκ hψ
  have hp' : realMomentum p ∈ Bg.momentumStrip h := by
    intro i
    simpa [realMomentum] using hh
  obtain ⟨_, _, heq, _⟩ := stripKernel hh hs (even_of_turn ht)
  have hval : driftStripSymbol δ (realMomentum p) = (formSymbol δ p : ℂ) :=
    (heq _ hp').symm.trans (waveSymbol_real (even_of_turn ht) (weighted_to_abs hh.le hs) p)
  have H := (hvanish hE hs ht hz hstrip _ hp').1
  rw [hval, Complex.norm_real, Real.norm_eq_abs,
    real_symbol_sub (weighted_to_abs hh.le hκ) (weighted_to_abs hh.le hψ),
    ← realEmbedding_apply, norm_realEmbedding_apply] at H
  have hnorm := latticeSymbol_norm_lower p hp
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hnorm' : ‖p‖ ^ 2 ≤ (Real.pi ^ 2 / 4) * latticeSymbol p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at hnorm
    linarith
  exact H.trans ((mul_le_mul_of_nonneg_left hnorm' (mul_nonneg hC.le hE)).trans_eq (by ring))

end SigmaModel.PredReference
