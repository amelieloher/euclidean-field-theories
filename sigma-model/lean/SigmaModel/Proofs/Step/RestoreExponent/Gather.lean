module

public import SigmaModel.Defs.Step.Restore
public import Mathlib.Tactic.Ring

/-! Finite masked sums under gathering, for RestoreExponent (L1804, L2116–L2137). -/

public section

namespace SigmaModel

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- The change in the masked sum at an anchor is exactly its gather mask change. -/
theorem TermFamily.gather_masked_sum (T : Periods G) (M : ℕ) (u : ℝ)
    (F : TermFamily 𝕜 n G) (Y : G) (V : Config G n) :
    (∑ P, ∑ E, T.short u E V * F.gather T M Y P E V) -
      (∑ P, ∑ E, T.short u E V * F Y P E V) =
        ∑ P, F.gatherChange T M u Y P V := by
  classical
  let B := T.ball M Y
  let D := T.bondsIn B
  let f := fun P E => F Y P E V
  let m := fun E => T.short (𝕜 := 𝕜) u E V
  let S := ∑ Q ∈ B.powerset, ∑ Z ∈ D.powerset, f Q Z
  have hg (P : Finset G) (E : Finset (EdgeOf G)) :
      m E * F.gather T M Y P E V - m E * f P E =
        (if P = B ∧ E = D then m D * S else 0) -
          (if P ∈ B.powerset ∧ E ∈ D.powerset then m E * f P E else 0) := by
    by_cases h : P = B ∧ E = D
    · obtain ⟨rfl, rfl⟩ := h
      simp [TermFamily.gather, B, D, S, f, m]
    · simp only [TermFamily.gather, ← Finset.mem_powerset]
      change m E * (if P ∈ B.powerset ∧ E ∈ D.powerset then
        (if P = B ∧ E = D then S else 0) else f P E) - m E * f P E = _
      rw [ite_eq_right h, ite_eq_right h]
      split <;> simp_all
  simp only [← Finset.sum_sub_distrib]
  change (∑ P, ∑ E, (m E * F.gather T M Y P E V - m E * f P E)) = _
  simp only [hg, Finset.sum_sub_distrib]
  have hsingle : (∑ P : Finset G, ∑ E : Finset (EdgeOf G),
      if P = B ∧ E = D then m D * S else 0) = m D * S := by
    simp [ite_and]
  have hrect : (∑ P : Finset G, ∑ E : Finset (EdgeOf G),
      if P ∈ B.powerset ∧ E ∈ D.powerset then m E * f P E else 0) =
        ∑ P ∈ B.powerset, ∑ E ∈ D.powerset, m E * f P E := by
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
    apply Finset.sum_congr rfl
    intro P _
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hsingle, hrect]
  unfold TermFamily.gatherChange
  change _ = ∑ P : Finset G, if P = B then
    ∑ Q ∈ B.powerset, ∑ Z ∈ D.powerset, (m D - m Z) * f Q Z else 0
  simp [S, sub_mul, Finset.mul_sum, Finset.sum_sub_distrib]

end SigmaModel
