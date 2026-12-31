module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.TransferWeightBound
import Phi44.Proofs.S1314.TwoGrad.IntermediateRareRow
import Phi44.Proofs.S1314.TwoGrad.RareWeightRows
import Phi44.Proofs.S1314.TwoGrad.WeightedRows
import Phi44.Proofs.S1314.TwoGrad.RowSupport
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Weighted tests for the two transferred gradients

The same weighted spin moment controls both quantities in
(5175), with the scale factor (ℓᵢ²) visible for the first.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Topology Matrix MatrixOrder

namespace Phi44.Proofs.TwoGrad

private theorem torusDist_nonnegative {L : ℕ} (x y : TorusSite L) : 0 ≤ torusDist x y := by unfold torusDist; positivity

/-- The two row estimates of line 5264 in their common observable
weight at any site of the final field. -/
public theorem transfer_weighted_rows (hT : TransferOfGradients.Stmt) (hChain : ConditionalChainRule.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => Odd D.b → ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (i d : ℕ) (hj : i + 1 + d ≤ M),
        let j := i + 1 + d
        let hi : i ≤ Ch.M := by change i ≤ M; omega
        let H : i + 1 + (d + 1) ≤ Ch.M + 1 := by change i + 1 + (d + 1) ≤ M + 1; omega
        1 < Ch.side j →
        ∀ (F : TorusField (D.side M) → ℂ) (GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsWeakGrad (T.gibbs M) F GF →
        let G := classicalGrad (Ch.spinsTo i hi F)
        (∀ x, MemLp (fun φ => G φ x) 2 (T.law M i)) →
        ∀ y : TorusSite (D.levSide M j),
          let p := levelEmbed (N := D.side M) (D.b ^ j) y
          let S (φ : TorusField (D.side M)) :=
            ∑ x, ENNReal.ofReal (Real.exp (-(2 * c * torusDist x p / D.ell j))) * ‖GF φ x‖ₑ ^ 2
          let B := Ch.blockSum (i + 1) (d + 1) H
          ∀ᵐ ψ ∂T.law M j,
            ‖Ch.condExpUp (i + 1) (d + 1) H (fun φ => ∑ x, (B y x : ℂ) * G φ x) ψ‖ₑ ^ 2 ≤
              ENNReal.ofReal (K * (D.ell i)^2) * (∫⁻ φ, S φ ∂Ch.spinsLawGiven j hj ψ) ∧
            ‖Ch.spinsTo j hj (fun φ => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF φ x) ψ‖ₑ ^ 2 ≤
              ENNReal.ofReal K * (∫⁻ φ, S φ ∂Ch.spinsLawGiven j hj ψ) := by
  refine MobilityAux.tunedEventually_mono ?_ (weighted_spin_grad hT hChain)
  intro D hD' hb
  obtain ⟨c,hc,C,hC,h⟩ := hD'
  let m := Real.exp (-(3*c/2))
  have hm : 0 < m := Real.exp_pos _
  let K := m⁻¹ ^ 2 * max 1 C
  have hK : 0 < K := mul_pos (sq_pos_of_pos (inv_pos.mpr hm)) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨c/2, by positivity, K, hK, ?_⟩
  filter_upwards [h] with g h
  intro hg T M hM Ch J hJ i d hj j hi H hN F GF hGF G hG y p S B
  have hb₀ : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  let s := D.ell j
  have hs : 0 < s := pow_pos hb₀ _
  have hs' : 0 < D.ell i := pow_pos hb₀ _
  have hij : D.ell i ≤ s := (pow_right_mono₀ hb₁) (by dsimp only [j]; omega)
  let w (x : TorusSite (D.side M)) := Real.exp (-(c/2) * (torusDist1 x p : ℝ) / s)
  let w' (x : TorusSite (Ch.side i)) := w (levelEmbed (D.b ^ i) x)
  obtain ⟨hw,hwlog⟩ := block_weight_log_lipschitz p hc.le hs
  have hwlog' (x x') : |Real.log (w x) - Real.log (w x')| ≤ c * torusDist x x' / D.ell i :=
    (hwlog x x').trans (div_le_div_of_nonneg_left (mul_nonneg hc.le (torusDist_nonnegative x x')) hs' hij)
  let S' (φ : TorusField (D.side M)) := ∑ x, ‖(w x : ℂ) * GF φ x‖ₑ ^ 2
  have hW (x) : AEMeasurable (fun φ => ‖(w x : ℂ) * GF φ x‖ₑ ^ 2) (Ch.extLaw 0) :=
    (((hGF.2.1 x).const_mul _).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hS' : AEMeasurable S' (Ch.extLaw 0) := by dsimp only [S']; fun_prop
  have hbnd := h T M hM J hJ i hi w hw hwlog' F GF hGF
  have hB := row_sq_le_of_gram B (blockSum_gram_eq Ch hb i (d + 1) H).le y
  have hS (x : TorusSite (Ch.side i)) (hx : B y x ≠ 0) : m ≤ w' x := by
    have hh := blockSum_support Ch hb i (d + 1) H hi y x hx
    have he : i + (d + 1) = j := by dsimp only [j]; omega
    rw [he] at hh
    change (torusDist1 (levelEmbed (D.b ^ i) x) p : ℝ) ≤ 2 * s at hh
    exact block_weight_lower hc.le hs _ _ (hh.trans (by linarith only [hs]))
  have h₁ := intermediate_row_rare_bound hD hCons D.b D.Q M (T.lam M) g hg i d hj G (B y) w' S' hS' hG
    m hm hB hS (ENNReal.ofReal (C * D.ell i ^ 2)) hbnd
  have h₂ := spin_row_rare_bound hD hCons D.b D.Q M (T.lam M) g hg hb j hj hN GF hGF.2.1 c hc.le y
  have hle (φ : TorusField (D.side M)) : S' φ ≤ S φ := by
    apply Finset.sum_le_sum
    intro x _
    have hpos : 0 ≤ w x := (Real.exp_pos _).le
    change ‖(w x : ℂ) * GF φ x‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.exp (-(2 * (c/2) * torusDist x p / s))) * ‖GF φ x‖ₑ ^ 2
    rw [enorm_mul,mul_pow,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hpos,← ENNReal.ofReal_pow hpos]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (block_weight_le_euclidean p x hc.le hs)) le_rfl
  filter_upwards [h₁,h₂] with ψ h₁ h₂
  constructor
  · have hmC : m⁻¹ ^ 2 * C ≤ K :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    have hcoeff : ENNReal.ofReal (m⁻¹ ^ 2) * ENNReal.ofReal (C * D.ell i ^ 2) ≤
        ENNReal.ofReal (K * D.ell i ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hmC (sq_nonneg _))
    exact h₁.trans (mul_le_mul' hcoeff (lintegral_mono hle))
  · have hcoeff : m⁻¹ ^ 2 ≤ K := by
      exact le_mul_of_one_le_right (sq_nonneg _) (le_max_left _ _)
    refine h₂.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) (le_of_eq ?_))
    apply lintegral_congr
    intro φ
    apply Finset.sum_congr rfl
    intro x _
    rw [show 2 * (c/2) = c by ring]
    rfl

end Phi44.Proofs.TwoGrad
