module

public import SigmaModel.Proofs.Obs.EdgeLift.Preliminary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Curl division for analytic rows annihilating gradients (L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift

noncomputable section

@[expose] def curlRow (p : Momentum) : Fin 2 → ℂ := ![-forward p 1, forward p 0]

private theorem update_mem {a : ℝ} (ha : 0 < a) {p : Momentum}
    (hp : p ∈ momentumStrip a) :
    Function.update p 0 0 ∈ momentumStrip a := by
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hp 1

private theorem update_continuous :
    Continuous (fun p : Momentum => Function.update p 0 0) := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · subst i
    simpa only [Function.update_self] using
      (continuous_const : Continuous fun _ : Momentum => (0 : ℂ))
  · simpa only [Function.update_of_ne hi] using (continuous_apply i)

theorem curl_row_vanish {a : ℝ} (ha : 0 < a) {f g : Momentum → ℂ}
    (hg : ContinuousOn g (momentumStrip a))
    (h : ∀ p ∈ momentumStrip a, forward p 0 * f p + forward p 1 * g p = 0) :
    ∀ p ∈ momentumStrip a, g (Function.update p 0 0) = 0 := by
  have hc := hg.comp update_continuous.continuousOn (fun _ => update_mem ha)
  apply division_unique (i := 1) hc continuousOn_const (f := fun _ => 0)
  · intro p hp
    have he := h (Function.update p 0 0) (update_mem ha hp)
    simpa [forward] using he
  · intro p hp
    simp

/-- A common linear division supplies the curl coefficient, and the same strip loss
controls differences of curl coefficients. -/
theorem curl_row_division (a b : ℝ) (hb : 0 < b) (hba : b < a) :
    ∃ (D : (Momentum → ℂ) → Momentum → ℂ) (C : ℝ), 0 < C ∧
      (∀ B (f g : Momentum → ℂ), 0 ≤ B → StripSymbol a B f → StripSymbol a B g →
        (∀ p ∈ momentumStrip a, forward p 0 * f p + forward p 1 * g p = 0) →
        StripSymbol b (C * B) (D g) ∧
        ∀ p ∈ momentumStrip b, f p = -forward p 1 * D g p ∧
          g p = forward p 0 * D g p) ∧
      ∀ B (g g' : Momentum → ℂ), (∃ M, 0 ≤ M ∧ StripSymbol a M g) →
        (∃ M, 0 ≤ M ∧ StripSymbol a M g') → 0 ≤ B →
        StripSymbol a B (fun p => g p - g' p) →
          StripSymbol b (C * B) (fun p => D g p - D g' p) := by
  obtain ⟨D, C, hC, hD, hdiff⟩ := exists_coordinateDivision a b hb hba
  refine ⟨D 0, C, hC, ?_, fun B g g' hg hg' hB hd => hdiff 0 B g g' hg hg' hB hd⟩
  intro B f g hB hf hg h
  obtain ⟨hs, he⟩ := hD 0 B g hB hg
  have sub : momentumStrip b ⊆ momentumStrip a :=
    fun _ hp i => (hp i).trans hba
  have hz := curl_row_vanish (hb.trans hba) hg.2.1.continuousOn h
  have he' (p : Momentum) (hp : p ∈ momentumStrip b) :
      forward p 0 * D 0 g p = g p := by
    simpa only [anchored, hz p (sub hp), sub_zero] using he p hp
  have hcont : Continuous (fun p : Momentum => -forward p 1) := by
    unfold forward
    fun_prop
  have hf' : ContinuousOn f (momentumStrip b) := hf.2.1.continuousOn.mono sub
  have heq := division_unique (i := 0) hf'
    (hcont.continuousOn.mul hs.2.1.continuousOn)
    (f := fun p => -forward p 1 * g p)
    (fun p hp => by
      have hp' := h p (sub hp)
      linear_combination hp')
    (fun p hp => by simp only [Pi.mul_apply]; rw [← he' p hp]; ring)
  exact ⟨hs, fun p hp => ⟨heq hp, (he' p hp).symm⟩⟩

end

end SigmaModel.ObsIsometry
