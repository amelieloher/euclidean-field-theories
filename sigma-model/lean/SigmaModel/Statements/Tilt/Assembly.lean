module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.Local
public import SigmaModel.Statements.Tilt.Recovery
public import SigmaModel.Statements.Entropy.Windows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# t.tilt.local, u.tilt.pathsum assembly, P2:L5754–5768
The terminal restoration uses the explicit product posterior and the
integrated conditional Pinsker estimate. The final implication retains the
large-rule and H quantifiers of the terminal spin law.
-/

@[expose] public section

open SigmaModel.Tilt Filter MeasureTheory InformationTheory
open scoped Topology ENNReal

namespace SigmaModel

/-- The mesh restriction and final conditional product comparison
(P2:L5761–5767). A marginal tilt lifts to the joint experiment by restoration
of the reference posterior. The sum is over graph balls contained in S. -/
def TiltTerminalRestore.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid → ∀ H : ℝ, 1 ≤ H →
    TerminalSpinLaw r H → LocalAtRules r H

theorem tiltLocal_of_terminalSpin
    (hSpin : TiltTerminalSpin.Stmt) (hRestore : TiltTerminalRestore.Stmt) :
    TiltLocal.Stmt := by
  refine Tilt.forLargeRules_mono (fun r hvalid h => ?_) hSpin
  obtain ⟨H₀, hH₀, hs⟩ := h
  exact ⟨H₀, hH₀, fun H hH => hRestore r hvalid H (hH₀.trans hH) (hs H hH)⟩

private theorem exists_exp_tail (C c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (j : ℕ) :
    ∃ i > j, C * Real.exp (-c*i) < δ := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have h' : Tendsto (fun x : ℝ => C * Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa [Real.rpow_zero] using h.const_mul C
  have hev := h'.eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  obtain ⟨i, hi⟩ := exists_nat_ge N
  refine ⟨max i (j+1), by omega, hN _ ?_⟩
  exact hi.trans (by exact_mod_cast le_max_left i (j+1))

private theorem exists_quad_exp_tail (C c δ : ℝ) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * (1+(m : ℝ))^2 * Real.exp (-c*m) < δ := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc
  have h' : Tendsto (fun x : ℝ => (4*C) * x^2 * Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa [Real.rpow_two, ← mul_assoc] using h.const_mul (4*C)
  have hev := h'.eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  obtain ⟨i, hi⟩ := exists_nat_ge N
  let m := max i 1
  have hm : 1 ≤ m := le_max_right _ _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN' := hN (m : ℝ) (hi.trans (by exact_mod_cast le_max_left i 1))
  refine ⟨m, hm, ?_⟩
  calc
    C * (1+(m : ℝ))^2 * Real.exp (-c*m) ≤
      (4*C) * (m : ℝ)^2 * Real.exp (-c*m) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hsq : (1+(m : ℝ))^2 ≤ (2*(m : ℝ))^2 := by
          gcongr; linarith
        nlinarith
    _ < δ := hN'


/-- Choose the intermediate depth first, then the component cutoff.
P2:L5754–5757. The final inner tolerance absorbs the remaining three terms. -/
theorem tiltSpinRecovery_of_pathBound (hPath : TiltPathBound.Stmt) :
    TiltSpinRecovery.Stmt := by
  refine Tilt.forLargeRules_mono (fun r _ h => ?_) hPath
  obtain ⟨H₀, hH₀, hH⟩ := h
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH'
  obtain ⟨r₀, C, c, c', hr₀, hC, hc, hc', hmain⟩ := hH H hH'
  refine ⟨r₀, hr₀, ?_⟩
  intro j hj A hA δ hδ
  have hδ' : 0 < δ/3 := by linarith
  obtain ⟨i, hi, herr⟩ := exists_exp_tail (C*A.card) c (δ/3) hc hδ' j
  obtain ⟨Cᵢ, hCᵢ, hmain'⟩ := hmain j hj A hA i hi
  have hsum : 0 < H+(j:ℝ) := by
    have := hH₀.trans hH'
    positivity
  obtain ⟨m, hm, herr'⟩ :=
    exists_quad_exp_tail Cᵢ (c'*(H+j)) (δ/3) hCᵢ (mul_pos hc' hsum) hδ'
  obtain ⟨h₀, β₀, ε, hh₀, hβ₀, hε, htest⟩ := hmain' m hm (δ/3) hδ'
  refine ⟨h₀, β₀, ε, hh₀, hβ₀, hε, ?_⟩
  intro s hs D hsH hβ hj' E hE hsupport o h hh hw T hT hKL
  obtain ⟨π, hπ, hcost⟩ := htest s hs D hsH hβ hj' E hE hsupport o h hh hw T hKL
  refine ⟨π, hπ, hcost.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have herr'' : Cᵢ*(1+(m:ℝ))^2*Real.exp (-c'*(H+j)*m) < δ/3 := by
    simpa only [neg_mul] using herr'
  linarith

/-- Passing from the terminal marginal statement to the joint tilt in
P2:L5207–5216,L5832–5837 costs only KL data processing. -/
theorem tiltLocal_joint_projection {R : ℕ} [NeZero R] {V Ω : Type*}
    [MeasurableSpace V] [MeasurableSpace Ω]
    (P T : Measure Ω) (ω : Ω → Site R R → V) (hm : Measurable ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (u h₀ : ℕ) (ε δ : ℝ) (hLocal : Tilt.LocalAt (P.map ω) u h₀ ε δ)
    (o : Site R R) (h : ℕ) (hh : h₀ ≤ h) (hw : 2*h ≤ R)
    (hKL : klDiv T P ≤ ENNReal.ofReal (ε * (h : ℝ)^2)) :
    Tilt.windowVariation (T.map ω) (P.map ω) (square o h) h u ≤ ENNReal.ofReal δ := by
  let : IsProbabilityMeasure (T.map ω) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  apply hLocal o h hh hw (T.map ω)
  exact (klDiv_map_le T P hm).trans hKL

end SigmaModel


