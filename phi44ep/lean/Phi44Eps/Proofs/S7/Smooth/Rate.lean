module

public import Phi44Eps.Statements.S5.LimitStatements
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S7.Series.TwoPoint
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Box
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Joins
import Phi44Eps.Proofs.S7.Series.Kernel

/-!
# The sums of all cumulants at the corner `(R₁, s₁)` of the window

Paper `paper/phi44eps.tex`, Step 2 of the proof of Proposition 7.1, lines 1722–1740. The lemmas and their proofs are those of `Proofs/S7/Series/Proof.lean`, where they are private.

* `exists_window_rate`: the sums of `V_k` at `(R₁, s₁)` converge with one weight for all `k ≤ N`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSmooth

open FlowSeries

/-! ### The kernels -/

theorem interactionKernel_inserted (ε lam R s : ℝ) (Q : Site → ℝ) :
    interactionKernel ε lam (insertedCutoff ε R s Q) = fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z := by
  funext z
  simp only [interactionKernel, insertedCutoff]
  ring

theorem interactionKernel_mono {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (z : Site) :
    interactionKernel ε lam (cutKernel ε R) z ≤ interactionKernel ε lam (cutKernel ε R') z := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h1 := (interactionIncreases ε hε lam).2.1 _ _ (ENNReal.ofReal_pos.2 hR) ((ENNReal.ofReal_lt_ofReal_iff (hR.trans h)).2 h) z
  simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (hR.trans h).le] using h1.le

/-! ### The sums at `(R₁, s₁)` -/

private theorem tsum_cut_le {g : ℝ≥0∞} {ε lam R : ℝ} (hgb : IsFerroParam g (-lam)) (hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) :
    FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) 1 ≤ cutSusceptibility ε g lam R := by
  rw [FlowEquations.cumulantNorm_one (FlowEquations.free_pair hgb hJ)]
  refine iSup_le fun a => le_of_eq ?_
  simp only [Sources.pairMoment_freeState_eq hgb hJ]
  exact (Equiv.subRight a).tsum_eq fun z => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z)

/-- **The sums of `V_k` at `(R₁, s₁)`**, `k ≤ N`, with the weight `e^{c max_i |x_i|}`, `0 ≤ c ≤ 1/2`; `c > 0` if `Q` decays exponentially (Step 2, lines 1734–1738). -/
theorem exists_window_rate {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {Q : Site → ℝ} {R₁ s₁ : ℝ} (hw : IsFlowWindow ε g lam Q R₁ s₁) (N : ℕ) :
    ∃ c ≥ 0, c ≤ 1 / 2 ∧ (DecaysExponentially Q → 0 < c) ∧ ∑' z, ENNReal.ofReal (Q z) * expWeight c z ≠ ⊤ ∧
      ∀ k, 1 ≤ k → k ≤ N → cumulantDecaySum (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) k c ≠ ⊤ := by
  obtain ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, hχ, hs₁, hwin⟩ := hw
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hJ₁ := isInteractionKernel_cutKernel hε lam hR₁
  have hK := FlowEquations.isInteractionKernel_add hJ₁ hQ0 hQe hQs hs₁
  -- the law `E_{R₁}`
  have hdec (k : ℕ) (hk : 1 ≤ k) : ∃ c > 0, cumulantDecaySum (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) k c ≠ ⊤ := by
    obtain ⟨c, hc, C, h⟩ := finiteSetTestDecay R₁ (cutSusceptibility ε g lam R₁).toReal k hk
    exact ⟨c, hc, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h ε hε g lam R₁ hgb hR₁ le_rfl (ENNReal.ofReal_toReal hχ.ne).ge).2.1⟩
  have hfin₁ (m : ℕ) (hm : Odd m) : FlowEquations.cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) m ≠ ⊤ := by
    obtain ⟨k, hk⟩ := hm
    obtain ⟨c, hc, h⟩ := hdec (k + 1) (by omega)
    exact cumulantNorm_ne_top hgb hJ₁ hc.le (n := k + 1) (by omega) (by omega) h
  have hθ : cutSusceptibility ε g lam R₁ * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z)) < 1 := by
    rw [← ENNReal.ofReal_toReal hχ.ne, ← ENNReal.ofReal_tsum_of_nonneg hQ0 hQs, ← ENNReal.ofReal_mul hs₁, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_one]
    calc _ = s₁ * cutChi ε g lam R₁ * ∑' x, Q x := by
          rw [cutChi]
          ring
      _ < 1 := hwin
  -- without a weight
  have hfin (m : ℕ) (hm : Odd m) := FlowEquations.free_norm_ne_top hgb hJ₁ hQ0 hQe hQs hs₁ hfin₁ ((mul_le_mul_left (tsum_cut_le hgb hJ₁) _).trans_lt hθ) hm
  by_cases hQd : DecaysExponentially Q
  swap
  · refine ⟨0, le_rfl, by norm_num, fun h => absurd h hQd, ?_, fun k hk _ => cumulantDecaySum_zero_ne_top hfin hk⟩
    simpa only [expWeight_zero, mul_one] using hQs.tsum_ofReal_ne_top
  -- with a weight
  obtain ⟨c₁, hc₁, hQc⟩ := hQd
  obtain ⟨c₂, hc₂, hGc⟩ := hdec 1 le_rfl
  have hG := tsum_twoPoint_ne_top hgb hJ₁ hGc
  set c₀ := min (min c₁ c₂) (1 / 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (lt_min hc₁ hc₂) (by norm_num)
  have hQc₁ : ∑' z, ENNReal.ofReal (Q z) * expWeight c₁ z ≠ ⊤ := by
    simp only [ofReal_mul_expWeight]
    exact hQc.tsum_ofReal_ne_top
  have hQ₀ {c : ℝ} (hc : c ≤ c₀) : ∑' z, ENNReal.ofReal (Q z) * expWeight c z ≠ ⊤ := ne_top_of_le_ne_top hQc₁ (ENNReal.tsum_le_tsum fun z =>
    mul_le_mul_right (expWeight_mono (hc.trans ((min_le_left _ _).trans (min_le_left _ _))) z) _)
  have hG₀ := ne_top_of_le_ne_top hG (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (expWeight_mono (((min_le_left _ _).trans (min_le_right _ _) : c₀ ≤ c₂)) z) _)
  have hs₁Q (z : Site) : 0 ≤ s₁ * Q z := mul_nonneg hs₁ (hQ0 z)
  have hmul (c : ℝ) : ∑' z, ENNReal.ofReal (s₁ * Q z) * expWeight c z = ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z) * expWeight c z := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [ENNReal.ofReal_mul hs₁, mul_assoc]
  have hG0 (z : Site) : 0 ≤ twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) z := by
    have h := FlowEquations.free_nonneg (ι := Fin 2) hgb hJ₁ (by simp) (by simp) ![0, z]
    rwa [FlowEquations.free_pair hgb hJ₁] at h
  obtain ⟨s, hs, hsc, hlt⟩ := exists_small_rate hG0 hs₁Q hc₀0 hG₀ (by
    rw [hmul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQ₀ le_rfl)) (by
    have h : ∑' z, ENNReal.ofReal (s₁ * Q z) = ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z) := by
      simpa only [expWeight_zero, mul_one] using hmul 0
    rw [h]
    exact hθ)
  have hGs := ne_top_of_le_ne_top hG₀ (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (expWeight_mono hsc z) _)
  have hχ₁ : ∑' z, ENNReal.ofReal (twoPoint (freeState g (-lam) (fun z => interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z) 0) z) ≠ ⊤ := by
    have h := tsum_twoPoint_ne_top hgb hK (cumulantDecaySum_zero_ne_top hfin le_rfl)
    simpa only [expWeight_zero, mul_one] using h
  have hdiff (z : Site) : interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z - interactionKernel ε lam (cutKernel ε R₁) z = s₁ * Q z := add_sub_cancel_left _ _
  have hν := tsum_weight_le hgb hK hJ₁ (fun z => le_add_of_nonneg_right (hs₁Q z)) hs.le hχ₁ (by simpa only [hdiff] using hlt)
  obtain ⟨c, hc, hcs, h⟩ := exists_rate hgb hK hs (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by simpa only [hdiff] using hlt)).ne') hGs) hν) N
  exact ⟨c, hc.le, (hcs.trans hsc).trans (min_le_right _ _), fun _ => hc, hQ₀ (hcs.trans hsc), h⟩

end Phi44Eps.Proofs.FlowSmooth
