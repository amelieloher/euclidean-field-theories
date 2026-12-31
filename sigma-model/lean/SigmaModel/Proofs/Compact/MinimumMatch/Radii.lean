module

public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The nested radii and fine/coarse margins in P2:L1057–1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- All three comparisons can use the same fine radius, inside three nested
coarse patches. -/
structure ComparisonRadii (L l s₀ : ℕ) (D τ : ℝ) : Prop where
  inner : l / 8 ≤ l / 4
  middle : l / 4 ≤ l / 2
  outer : l / 2 ≤ l
  margin₁ : L * (l / 32) + 4 * (L + 1) ≤ L * (l - l / 2)
  margin₂ : L * (l / 32) + 4 * (L + 1) ≤ L * (l / 2 - l / 4)
  margin₃ : L * (l / 32) + 4 * (L + 1) ≤ L * (l / 4 - l / 8)
  block : 4 * (L + 1) ≤ L * (l / 32)
  inc : s₀ ≤ L * (l / 32)
  hessian : D * (1 + |Real.log τ|) ≤ (L * (l / 32) : ℕ)
  radius : (L : ℝ) * l / 64 ≤ (L * (l / 32) : ℕ)

theorem comparison_radii (L l s₀ : ℕ) (D τ E : ℝ)
    (hL : 10 ≤ L) (_hD : 0 ≤ D) (hE : 1024 ≤ E) (hED : 64 * D ≤ E)
    (hm : E * (1 + |Real.log τ|) + 100 * (s₀ : ℝ) / L ≤ l) :
    ComparisonRadii L l s₀ D τ := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hl : 1024 ≤ l := by
    have he : E ≤ E * (1 + |Real.log τ|) :=
      le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg (Real.log τ)])
    have hs : 0 ≤ 100 * (s₀ : ℝ) / L := by positivity
    exact_mod_cast (show (1024 : ℝ) ≤ l by linarith)
  have hd : l ≤ 64 * (l / 32) := by omega
  have hrad : (L : ℝ) * l / 64 ≤ (L * (l / 32) : ℕ) := by
    have h := Nat.mul_le_mul_left L hd
    have h' : (L : ℝ) * l ≤ (L : ℝ) * (64 * ((l / 32 : ℕ) : ℝ)) := by
      exact_mod_cast h
    push_cast
    linarith
  have hlog : 1 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
  have hmargin : E * (1 + |Real.log τ|) ≤ l := by
    have hs : 0 ≤ 100 * (s₀ : ℝ) / L := by positivity
    linarith
  have hs : 100 * (s₀ : ℝ) / L ≤ l := by
    have he : 0 ≤ E * (1 + |Real.log τ|) := by positivity
    linarith
  have hs' := (div_le_iff₀ hLr).mp hs
  have hD' : D * (1 + |Real.log τ|) ≤ (l : ℝ) / 64 := by
    have h := mul_le_mul_of_nonneg_right hED (by linarith : 0 ≤ 1 + |Real.log τ|)
    linarith
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hmul : (l : ℝ) / 64 ≤ (L : ℝ) * l / 64 := by
    have h := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ (l : ℝ) by positivity)
    linarith
  have hblock : 4 * (L + 1) ≤ L * 5 := by omega
  have hmarginN (a : ℕ) (ha : l / 32 + 5 ≤ a) :
      L * (l / 32) + 4 * (L + 1) ≤ L * a := by
    calc
      _ ≤ L * (l / 32) + L * 5 := Nat.add_le_add_left hblock _
      _ = L * (l / 32 + 5) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left L ha
  refine ⟨by omega, by omega, by omega, hmarginN _ (by omega),
    hmarginN _ (by omega), hmarginN _ (by omega),
    hblock.trans (Nat.mul_le_mul_left L (by omega)), ?_, hD'.trans (hmul.trans hrad), hrad⟩
  have hsr : (s₀ : ℝ) ≤ (L * (l / 32) : ℕ) := by
    have hh : 0 ≤ (L : ℝ) * l := by positivity
    nlinarith
  exact_mod_cast hsr

theorem comparison_patch_size (g : Grid) (hg : g.Legal) (l : ℕ)
    (hl : 1 ≤ l) (hs : 10 * l ≤ g.coarse) :
    2 * (g.L * (2 * l + 1)) < g.fine := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have h := Nat.mul_lt_mul_of_pos_left (show 2 * (2 * l + 1) < g.coarse by omega) hL
  calc
    _ = g.L * (2 * (2 * l + 1)) := by ac_rfl
    _ < g.L * g.coarse := h
    _ ≤ g.fine := hg.2.2.1

end SigmaModel.CompactMinimumComparison
