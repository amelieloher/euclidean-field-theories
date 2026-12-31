module

public import SigmaModel.Statements.Excess.Count
public import Mathlib.Analysis.Convex.Slope

/-! Backward secant estimate for CountDoublingStep, L7257–L7263. -/

public section

namespace SigmaModel.CountDoublingTools

/-- The width estimate from convexity, axis symmetry and antitonicity per site. -/
theorem mesh_ratio_width (g : ℝ → ℕ → ℝ) (hg : CountMesh g)
    (k v : ℕ) (hk : 3 ≤ k) (hv : 2 * k ≤ v) (hv' : v ≤ 4 * k)
    (hJ : 0 ≤ 2 * g k (2 * k) - g (2 * k : ℕ) (2 * k)) :
    2 * g k v - g (2 * k : ℕ) v ≤ 3 * (2 * g k (2 * k) - g (2 * k : ℕ) (2 * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hb0 : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 0 < 2 * k)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hkv : (2 * (k : ℝ)) ≤ v := by exact_mod_cast hv
  have hkv' : (v : ℝ) ≤ 4 * k := by exact_mod_cast hv'
  rcases eq_or_lt_of_le hv with rfl | hlt
  · linarith
  have hm := hg.2.2 k hk (Set.mem_Ici.2 (by omega : 3 ≤ 2 * k))
    (Set.mem_Ici.2 (by omega : 3 ≤ v)) hv
  dsimp only at hm
  rw [div_le_div_iff₀ (mul_pos hk0 hv0) (mul_pos hk0 hb0)] at hm
  have hm' : (2 * (k : ℝ)) * g k v ≤ v * g k (2 * k) := by
    push_cast at hm
    exact le_of_mul_le_mul_left (by
      calc
        (k : ℝ) * (2 * (k : ℝ) * g k v) = g k v * (k * (2 * k)) := by ring
        _ ≤ _ := hm
        _ = k * (v * g k (2 * k)) := by ring) hk0
  have hsec := (hg.1 (2 * k) (by omega)).1.slope_mono_adjacent
    (Set.mem_Ici.2 (by exact_mod_cast (by omega : 2 ≤ k) : (2 : ℝ) ≤ k))
    (Set.mem_Ici.2 (by exact_mod_cast (by omega : 2 ≤ v) : (2 : ℝ) ≤ v))
    (show (k : ℝ) < ((2 * k : ℕ) : ℝ) by exact_mod_cast (by omega : k < 2 * k))
    (show (((2 * k : ℕ) : ℝ)) < v by exact_mod_cast hlt)
  rw [← hg.2.1 (2 * k) v (by omega) (by omega)] at hsec
  push_cast at hsec
  have hdiff : 0 < (v : ℝ) - 2 * k := by exact sub_pos.mpr (by exact_mod_cast hlt)
  have hsec' := (div_le_div_iff₀ (show 0 < 2 * (k : ℝ) - k by linarith) hdiff).1 hsec
  have hlast := mul_nonneg (sub_nonneg.mpr hkv') hJ
  push_cast at hJ hlast ⊢
  exact le_of_mul_le_mul_left (by nlinarith only [hm', hsec', hlast]) hk0

end SigmaModel.CountDoublingTools
