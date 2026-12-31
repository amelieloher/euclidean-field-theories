module
public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! CompactGridLiftMatch, P2:L973–978.
-/

public section

namespace SigmaModel
open Compact CompactGridFacts

private theorem match_axis {L r r' Y Y' a a' : ℕ} {sg sh : ℤ} (hsg : sg = 1 ∨ sg = -1)
    (h1 : axisStart L r Y ≤ a) (h1' : axisStart L r' Y' ≤ a')
    (hoff : if sg = 1 then a - axisStart L r Y = a' - axisStart L r' Y'
      else a - axisStart L r Y + (a' - axisStart L r' Y') + 1 = L + if Y < r then 1 else 0)
    (hfar : sh ≠ 0 ∨ sg ≠ 1 → r ≤ Y ∧ r' ≤ Y') (hrr : r = r')
    (hY : (Y' : ℤ) = sg * Y + sh) :
    (sg = 1 → (a' : ℤ) = a + L * sh) ∧
    (sg = -1 → (a' : ℤ) = L * (sh + 1) + 2 * r - 1 - a) := by
  subst hrr
  constructor
  · intro h
    subst h
    rw [ite_eq_left rfl] at hoff
    by_cases h0 : sh = 0
    · subst h0
      have : Y' = Y := by omega
      subst this
      rw [mul_zero, add_zero]
      omega
    · obtain ⟨h2, h3⟩ := hfar (Or.inl h0)
      unfold axisStart at *
      rw [min_eq_right h2] at *
      rw [min_eq_right h3] at *
      have h4 : ((L * Y' : ℕ) : ℤ) = ((L * Y : ℕ) : ℤ) + L * sh := by
        push_cast
        rw [hY]
        ring
      generalize (L : ℤ) * sh = t at *
      generalize L * Y = u at *
      generalize L * Y' = u' at *
      omega
  · intro h
    subst h
    obtain ⟨h2, h3⟩ := hfar (Or.inr (by norm_num))
    rw [ite_eq_right (by norm_num), ite_eq_right (by omega)] at hoff
    unfold axisStart at *
    rw [min_eq_right h2] at *
    rw [min_eq_right h3] at *
    have h4 : ((L * Y' : ℕ) : ℤ) = -((L * Y : ℕ) : ℤ) + L * sh := by
      push_cast
      rw [hY]
      ring
    have h5 : (L : ℤ) * (sh + 1) = L * sh + L := by ring
    rw [h5]
    generalize (L : ℤ) * sh = t at *
    generalize L * Y = u at *
    generalize L * Y' = u' at *
    omega

theorem CompactGridLiftMatch.proof : CompactGridLiftMatch.Stmt := by
  intro g g' hg hg' x x' s m hm j
  obtain ⟨hLL, hm⟩ := hm
  have hmem : g.index x ∈ neighbourhood ({g.index x} : Finset g.Y) s := by
    simp [neighbourhood, siteDist]
  have heq : ((m.equiv ⟨g.index x, hmem⟩ :
      neighbourhood ({g'.index x'} : Finset g'.Y) s) : g'.Y)
      = g'.index x' := by
    have := (m.changed ⟨g.index x, hmem⟩).mp (Finset.mem_singleton_self _)
    exact Finset.mem_singleton.mp this
  have hc := m.coordinate ⟨g.index x, hmem⟩ j
  have hp := partition_index g hg x j
  have hp' := partition_index g' hg' x' j
  have hmj := hm j
  have hsgn := m.sign_ok j
  dsimp only at hc hp hp' hmj ⊢
  rw [heq] at hc
  have hYe : (![((g.index x).1.val : ℤ), ((g.index x).2.val : ℤ)] : Fin 2 → ℤ) j =
      ((if j = 0 then (g.index x).1.val else (g.index x).2.val : ℕ) : ℤ) := by
    fin_cases j <;> simp
  have hYe' : (![((g'.index x').1.val : ℤ), ((g'.index x').2.val : ℤ)] : Fin 2 → ℤ) j =
      ((if j = 0 then (g'.index x').1.val else (g'.index x').2.val : ℕ) : ℤ) := by
    fin_cases j <;> simp
  have hae : ((if j = 0 then x.1.val else x.2.val : ℤ)) =
      ((if j = 0 then x.1.val else x.2.val : ℕ) : ℤ) := by split_ifs <;> rfl
  have hae' : ((if j = 0 then x'.1.val else x'.2.val : ℤ)) =
      ((if j = 0 then x'.1.val else x'.2.val : ℕ) : ℤ) := by split_ifs <;> rfl
  rw [hYe, hYe'] at hc
  rw [hae, hae']
  generalize (if j = 0 then (g.index x).1.val else (g.index x).2.val : ℕ) = Y at *
  generalize (if j = 0 then (g'.index x').1.val else (g'.index x').2.val : ℕ) = Y' at *
  generalize (if j = 0 then x.1.val else x.2.val : ℕ) = a at *
  generalize (if j = 0 then x'.1.val else x'.2.val : ℕ) = a' at *
  obtain ⟨_, hoff, hfar⟩ := hmj
  constructor
  · intro hs hf
    rw [hs] at hc
    simp only [ite_true] at hc
    have hcc : g.coarse = g'.coarse := m.same_side hs
    have hrr : g.remainder = g'.remainder := by unfold Grid.remainder; rw [hf, hLL, hcc]
    have h1' := hp'.1
    rw [← hLL] at h1' hoff
    exact match_axis hsgn hp.1 h1' (by simpa [Grid.width] using hoff)
      (fun h => hfar (by tauto)) hrr hc
  · intro hs hr0
    have hsg : m.sign j = 1 := (m.cross hs).2 j
    rw [hs] at hc
    simp only [Bool.false_eq_true, ite_false] at hc
    obtain ⟨h2, h3⟩ := hfar (Or.inl hs)
    rw [ite_eq_left hsg] at hoff
    have hfine : g'.fine = g.L * g'.coarse := by
      have h5 := hg'.2.2.1
      unfold Grid.remainder at hr0
      rw [hLL]; omega
    rw [hsg, one_mul] at hc
    have hc' : (((Y' : ℤ)) : ZMod g'.coarse) = ((Y + m.shift j : ℤ) : ZMod g'.coarse) := by
      simpa using hc
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc'
    have h1' := hp'.1
    rw [← hLL] at h1' hoff
    have h8 : (a' : ℤ) = a - g.remainder - g.L * Y + g.L * Y' := by
      have h1 := hp.1
      have q1 : axisStart g.L g.remainder Y = g.L * Y + g.remainder := by
        unfold axisStart; rw [min_eq_right h2]
      have q2 : axisStart g.L g'.remainder Y' = g.L * Y' := by
        unfold axisStart; rw [hr0, Nat.min_zero, Nat.add_zero]
      rw [q1] at h1 hoff
      rw [q2] at h1' hoff
      have q3 : (g.L : ℤ) * Y = ((g.L * Y : ℕ) : ℤ) := by push_cast; rfl
      have q4 : (g.L : ℤ) * Y' = ((g.L * Y' : ℕ) : ℤ) := by push_cast; rfl
      rw [q3, q4]
      generalize g.L * Y = u at *
      generalize g.L * Y' = u' at *
      omega
    have goal : (((a' : ℤ)) : ZMod g'.fine) =
        ((a + g.L * m.shift j - g.remainder : ℤ) : ZMod g'.fine) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨k, ?_⟩
      rw [h8, hfine]
      push_cast
      linear_combination (g.L : ℤ) * hk
    simpa using goal

end SigmaModel
