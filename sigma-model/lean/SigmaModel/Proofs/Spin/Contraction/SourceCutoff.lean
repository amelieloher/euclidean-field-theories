module

public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Source cutoff and longitudinal tests for SpinCentredContraction

L3406–L3416 and L3456. The cutoff has vanishing differential even at the
boundary of the multiplier-one plateau.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped Topology

/-- The source cutoff does not alter the value or differential on the good event. -/
theorem source_cutoff_derivative {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb : 1 < b)
    (q : Config S n) (hq : spinGood b 1 q) (f : (S → Amb n) → E)
    (hf : DifferentiableAt ℝ f (ambientConfig q)) :
    let χ := spinChordCutoff (n := n) (S := S) (Bg.descendingCutoff 1 2) b
    (χ (ambientConfig q) = 1) ∧
      fderiv ℝ (fun u => χ u • f u) (ambientConfig q) = fderiv ℝ f (ambientConfig q) := by
  intro χ
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 1
  obtain ⟨hs, hr, hone, _, _⟩ := hcut 1 2 (by norm_num)
  have hd : 0 < spinNoise b * Real.log b ^ 2 := by
    unfold spinNoise
    positivity [Real.log_pos hb]
  have hχ : χ (ambientConfig q) = 1 := by
    unfold χ spinChordCutoff
    exact Finset.prod_eq_one fun e he => hone _ ((div_le_iff₀ hd).2 (by
      simpa only [ambientConfig, one_mul] using hq e he))
  have hmax : IsLocalMax χ (ambientConfig q) := by
    rw [IsLocalMax]
    filter_upwards with u
    rw [hχ]
    exact (SpinCutoffBounds.cutoff_range hr u).2
  have hdiff : DifferentiableAt ℝ χ (ambientConfig q) :=
    (SpinCutoffBounds.cutoff_smooth (hs.of_le (by simp)) hone).differentiable (by simp) _
  refine ⟨hχ, ?_⟩
  change fderiv ℝ (χ • f) (ambientConfig q) = _
  rw [(hdiff.hasFDerivAt.smul hf.hasFDerivAt).fderiv, hmax.fderiv_eq_zero, hχ]
  simp

/-- The longitudinal scalar test is smooth near the good set. -/
theorem spinParallel_near {S : Finset Lattice} {n l : ℕ} {b : ℝ}
    (hn : 2 ≤ n) (o : S) (f : (S → Amb n) → Tensor n l) (hf : SpinTestNear b f) :
    SpinTestNear b (spinParallel o f) := by
  obtain ⟨U, hU, hFU, hmem⟩ := hf
  let W := U ∩ {p : S → Amb n | p o ≠ 0}
  have hW : IsOpen W := hU.inter (isOpen_ne_fun (continuous_apply o) continuous_const)
  refine ⟨W, hW, ?_, fun q hq => ⟨hmem q hq, ?_⟩⟩
  · apply (hW.contDiffOn_iff).mpr
    intro p hp
    have hh := (harmonic_contDiffAt_nonzero (l := l) hn hp.2).comp p
      (contDiff_apply ℝ (Amb n) o).contDiffAt
    exact (hFU.contDiffAt (hU.mem_nhds hp.1)).inner ℝ hh
  · change (q o : Amb n) ≠ 0
    exact norm_ne_zero_iff.mp (by simp)

end SigmaModel.SpinContraction
