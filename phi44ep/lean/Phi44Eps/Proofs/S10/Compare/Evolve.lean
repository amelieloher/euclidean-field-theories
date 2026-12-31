module

public import Phi44Eps.Proofs.S10.Compare.Flows
public import Phi44Eps.Proofs.S10.Compare.Jumps
public import Phi44Eps.Proofs.S10.Compare.Weighted
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Evolution.Evolution
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The evolution of a difference, in weighted norms

Paper `paper/phi44eps.tex`, lines 3573–3578 and 3716–3738. A family of measures with a derivative `μ̇` solves (e.fix.evolution) for all jumps and rates, with the remainder `μ̇ - j ∑_i (μ^{(i)} - μ) - b μ` as the forcing. So Lemma 10.6 (iii) bounds
its weighted norm by the initial value and the weighted norm of the remainder.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm

variable {m : ℕ}

/-- The hypotheses on the lengths `R` with `1 ≤ R < S`: `δ` is the derivative of `μ`, the norms `‖·‖₁` are bounded, and all data are continuous. -/
structure IsFlowing (M A B b : ℝ) (S : ℝ≥0∞) (j bR : ℝ → ℝ) (Q : ℝ → Measure Space) (μ δ : ℝ → SignedMeasure (Fin m → Space)) : Prop where
  jump : ∀ R ∈ lengthWindow S, 0 ≤ j R ∧ j R ≤ 2
  rate : ∀ R ∈ lengthWindow S, bR R ≤ b ∧ |bR R| ≤ B
  law : ∀ R ∈ lengthWindow S, IsProbabilityMeasure (Q R) ∧ displacementNormOne (Q R) ≤ ENNReal.ofReal M
  flow : ∀ R ∈ lengthWindow S, FlowsAt R μ (δ R)
  norm : ∀ R ∈ lengthWindow S, cOne (μ R) ≤ ENNReal.ofReal A ∧ cOne (δ R) ≤ ENNReal.ofReal A
  jump_cont : ∀ R ∈ lengthWindow S, ContinuousAt j R
  rate_cont : ∀ R ∈ lengthWindow S, ContinuousAt bR R
  law_cont : ∀ R ∈ lengthWindow S, WeakAt R fun r => signedDiff (Q r) 0
  self_cont : ∀ R ∈ lengthWindow S, WeakAt R μ
  deriv_cont : ∀ R ∈ lengthWindow S, WeakAt R δ
  conv_cont : ∀ R ∈ lengthWindow S, ∀ i : Fin m, WeakAt R fun r => signedConv (μ r) ((signedDiff (Q r) 0).map (edgeShift {i}))

theorem integral_law (Q : Measure Space) [IsFiniteMeasure Q] {F : Space → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ v, |F v| ≤ A) : ∫ᵛ v, F v ∂•(signedDiff Q 0) = ∫ v, F v ∂Q := by
  rw [integral_signedDiff Q 0 (Integrable.of_bound hF.aestronglyMeasurable A (Eventually.of_forall hA)) (integrable_zero_measure), integral_zero_measure, sub_zero]

private theorem edge_single (i : Fin m) (v : Space) : edgeShift {i} v = Pi.single i v := by
  funext k
  by_cases h : k = i
  · subst h; simp [edgeShift]
  · simp [edgeShift, h]

/-- The jump of the point `i` against a test function. -/
theorem integral_jump (μ : SignedMeasure (Fin m → Space)) (Q : Measure Space) [IsProbabilityMeasure Q] {F : (Fin m → Space) → ℝ} (hF : Continuous F) {A : ℝ} (hA : ∀ z, |F z| ≤ A) (i : Fin m) :
    ∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂Q) - F z) ∂•μ = ∫ᵛ z, F z ∂•(signedConv μ ((signedDiff Q 0).map (edgeShift {i}))) - ∫ᵛ z, F z ∂•μ := by
  have hs : Continuous fun p : (Fin m → Space) × Space => F (p.1 + Pi.single i p.2) :=
    hF.comp (continuous_fst.add ((continuous_single (A := fun _ : Fin m => Space) i).comp continuous_snd))
  have h1 (z : Fin m → Space) : ∫ᵛ y, F (z + y) ∂•((signedDiff Q 0).map (edgeShift {i})) = ∫ v, F (z + Pi.single i v) ∂Q := by
    rw [integral_map_bdd _ (measurable_edgeShift _) (f := fun y => F (z + y)) (hF.comp (continuous_const.add continuous_id)).measurable fun y => hA _]
    simp only [edge_single]
    have hc : Continuous fun v : Space => F (z + Pi.single i v) := hF.comp (continuous_const.add (continuous_single (A := fun _ : Fin m => Space) i))
    exact integral_law Q hc.measurable fun v => hA _
  rw [integral_conv _ _ hF.measurable hA]
  simp only [h1]
  refine VectorMeasure.integral_fun_sub (integrable_bdd μ (B := A) ?_ fun z => ?_) (integrable_bdd μ hF.measurable hA)
  · exact (hs.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (hA _))).trans_eq ?_
    rw [probReal_univ, mul_one]

theorem integral_jumps (μ : SignedMeasure (Fin m → Space)) (Q : Measure Space) [IsProbabilityMeasure Q] (j : ℝ) {F : (Fin m → Space) → ℝ} (hF : Continuous F) {A : ℝ} (hA : ∀ z, |F z| ≤ A) :
    ∫ᵛ z, F z ∂•(jumps (signedDiff Q 0) j μ) = j * ∑ i : Fin m, (∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂Q) - F z) ∂•μ) := by
  rw [jumps, integral_smul_signed, VectorMeasure.integral_finsetSum_vectorMeasure fun i _ => integrable_bdd _ hF.measurable hA]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_jump μ Q hF hA, integral_sub_bdd _ _ hF.measurable hA]

theorem cOne_jumps_le (Q : SignedMeasure Space) (j : ℝ) (μ : SignedMeasure (Fin m → Space)) : cOne (jumps Q j μ) ≤ ‖j‖ₑ * (m * (dOne Q * cOne μ + cOne μ)) := by
  refine (cOne_smul_le _ _).trans (mul_le_mul' le_rfl ((cOne_sum_le _ _).trans ?_))
  refine (sum_le_sum (g := fun _ => dOne Q * cOne μ + cOne μ) fun i _ => (cOne_sub_le _ _).trans (add_le_add ?_ le_rfl)).trans_eq ?_
  · rw [signedConv_comm]
    exact cOne_edge_le _ _ _
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {M A B b : ℝ} {S : ℝ≥0∞} {j bR : ℝ → ℝ} {Q : ℝ → Measure Space} {μ δ : ℝ → SignedMeasure (Fin m → Space)}

theorem IsFlowing.isKernelEvolution (h : IsFlowing M A B b S j bR Q μ δ) {R : ℝ} (hR : R ∈ lengthWindow S) :
    IsKernelEvolution M b 1 R j bR Q μ fun r => remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r) := by
  have hI {r : ℝ} (hr : r ∈ Set.Icc 1 R) : r ∈ lengthWindow S := ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR.2⟩
  have hint {r : ℝ} (hr : r ∈ Set.Icc 1 R) {F : (Fin m → Space) → ℝ} (hF : Continuous F) {A : ℝ} (hA : ∀ z, |F z| ≤ A) :
      ∫ᵛ z, F z ∂•(remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r)) =
        ∫ᵛ z, F z ∂•(δ r) - (j r * ∑ i : Fin m, (∫ᵛ z, ((∫ v, F (z + Pi.single i v) ∂Q r) - F z) ∂•(μ r)) + bR r * ∫ᵛ z, F z ∂•(μ r)) := by
    have := (h.law r (hI hr)).1
    rw [remainder, integral_sub_bdd _ _ hF.measurable hA, integral_add_bdd _ _ hF.measurable hA, integral_smul_signed, integral_jumps _ _ _ hF hA]
  refine ⟨fun r hr => (h.jump r (hI hr)).1, fun r hr => (h.jump r (hI hr)).2, fun r hr => (h.rate r (hI hr)).1, fun r hr => h.law r (hI hr), fun F hF r hr => ?_, ?_,
    fun r hr => (h.jump_cont r (hI hr)).continuousWithinAt, fun r hr => (h.rate_cont r (hI hr)).continuousWithinAt, fun F hF ⟨A, hA⟩ => ?_, fun F hF r hr => ?_⟩
  · obtain ⟨A, -, hA, -⟩ := abs_radial_le hF
    refine ((h.flow r (hI hr) F hF).congr_deriv ?_).hasDerivWithinAt
    rw [hint hr hF.contDiff.continuous hA]
    ring
  · set T : ℝ≥0∞ := ENNReal.ofReal A + (ENNReal.ofReal 2 * (m * (ENNReal.ofReal M * ENNReal.ofReal A + ENNReal.ofReal A)) + ENNReal.ofReal B * ENNReal.ofReal A) with hT
    have hTt : T ≠ ⊤ := by finiteness
    refine ⟨T.toReal, fun r hr => ?_⟩
    rw [ENNReal.ofReal_toReal hTt]
    obtain ⟨n1, n2⟩ := h.norm r (hI hr)
    refine ⟨n1.trans le_self_add, ?_⟩
    obtain ⟨p1, p2⟩ := h.law r (hI hr)
    obtain ⟨j1, j2⟩ := h.jump r (hI hr)
    refine (cOne_sub_le _ _).trans (add_le_add n2 ((cOne_add_le _ _).trans (add_le_add ((cOne_jumps_le _ _ _).trans ?_) ((cOne_smul_le _ _).trans ?_))))
    · refine mul_le_mul' ?_ (mul_le_mul' le_rfl (add_le_add (mul_le_mul' ((dOne_signedDiff_le _).trans p2) n1) n1))
      rw [Real.enorm_of_nonneg j1]
      exact ENNReal.ofReal_le_ofReal j2
    · refine mul_le_mul' ?_ n1
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (h.rate r (hI hr)).2
  · have h1 : ContinuousOn (fun r => ∫ᵛ v, F v ∂•(signedDiff (Q r) 0)) (Set.Icc 1 R) := fun r hr => (h.law_cont r (hI hr) F hF ⟨A, hA⟩).continuousWithinAt
    refine h1.congr fun r hr => ?_
    have := (h.law r (hI hr)).1
    exact (integral_law (Q r) hF.measurable hA).symm
  · obtain ⟨A, -, hA, -⟩ := abs_radial_le hF
    have hw := hI hr
    have h1 : WeakAt r fun r => remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r) :=
      (h.deriv_cont r hw).sub (((WeakAt.sum univ fun i _ => (h.conv_cont r hw i).sub (h.self_cont r hw)).smul (h.jump_cont r hw)).add ((h.self_cont r hw).smul (h.rate_cont r hw)))
    exact (h1 F hF.contDiff.continuous ⟨A, hA⟩).continuousWithinAt

/-- **Lemma 10.6 (iii) in weighted norms.** -/
theorem exists_flow_bound (hm : 1 ≤ m) (M : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {θ : ℝ} {S : ℝ≥0∞} {w : ℝ → ℝ} {A B b : ℝ} {j bR : ℝ → ℝ} {Q : ℝ → Measure Space} {μ δ : ℝ → SignedMeasure (Fin m → Space)},
    IsComparisonWeight θ S w → θ ≤ 1 / 100 → 1 < S → IsFlowing M A B b S j bR Q μ δ →
      (b ≤ -(1 / 4) ∨ (b ≤ 3 / 4 ∧ μ 1 Set.univ = 0 ∧ ∀ r ∈ lengthWindow S, remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r) Set.univ = 0) ∨
        ∃ h2 : m = 2, b ≤ 7 / 4 ∧ (μ 1 Set.univ = 0 ∧ ∀ r ∈ lengthWindow S, remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r) Set.univ = 0) ∧
          (∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•(μ 1) = 0) ∧
          ∀ r ∈ lengthWindow S, ∀ k : Fin 3, ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•(remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r)) = 0) →
      weightedSup S w (fun R => configNorm (μ R)) ≤
        C * (ENNReal.ofReal (w 1) * configNorm (μ 1) + weightedSup S w fun r => configNorm (remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r))) := by
  obtain ⟨C, hC, hev⟩ := kernelCalculusEvolution m hm M
  refine ⟨ENNReal.ofReal (5 * C), ENNReal.ofReal_ne_top, fun {θ S w A B b j bR Q μ δ} hw hθ hS h hcase => ?_⟩
  have key (s : ℝ) (hs : b - s ≤ -(1 / 4)) (hg : ∀ R ∈ lengthWindow S, KernelGapBound C b s 1 R μ fun r => remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r)) :
      weightedSup S w (fun R => configNorm (μ R)) ≤
        ENNReal.ofReal (5 * C) * (ENNReal.ofReal (w 1) * configNorm (μ 1) + weightedSup S w fun r => configNorm (remainder (δ r) (μ r) (signedDiff (Q r) 0) (j r) (bR r))) := by
    refine weightedSup_gap hw hθ hS hs hC.le fun R hR => ?_
    have h1 := hg R hR R ⟨hR.1, le_rfl⟩
    rwa [div_one] at h1
  have hsub {R r : ℝ} (hR : R ∈ lengthWindow S) (hr : r ∈ Set.Icc 1 R) : r ∈ lengthWindow S := ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR.2⟩
  rcases hcase with hb | ⟨hb, z1, z2⟩ | ⟨h2, hb, ⟨z1, z2⟩, f1, f2⟩
  · exact key 0 (by linarith) fun R hR => (hev b 1 R j bR Q μ _ one_pos hR.1 (h.isKernelEvolution hR)).1
  · exact key 1 (by linarith) fun R hR => ((hev b 1 R j bR Q μ _ one_pos hR.1 (h.isKernelEvolution hR)).2 z1 fun r hr => z2 r (hsub hR hr)).1
  · exact key 2 (by linarith) fun R hR => ((hev b 1 R j bR Q μ _ one_pos hR.1 (h.isKernelEvolution hR)).2 z1 fun r hr => z2 r (hsub hR hr)).2 h2 f1 fun r hr => f2 r (hsub hR hr)

end Phi44Eps.Proofs.Compare
