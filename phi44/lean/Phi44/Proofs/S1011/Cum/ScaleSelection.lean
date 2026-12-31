module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small coupling, early levels, and depth cutoff

The choices at paper lines 3688–3690 and 3722.
-/

public section

open Filter
open scoped Topology

namespace Phi44.Proofs.Cum

theorem admissibility_cutoff {b : ℕ} (hb : 1 < b) {c K B C ε : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ i ≥ m₁, ∀ u v : ℝ,
      u ≤ B * g → v ≤ B * g →
      K * Real.sqrt u ≤ ε ∧ K * Real.sqrt v + C * ((b : ℝ) ^ i) ^ (-c) ≤ ε := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hbase : 0 < (b : ℝ) ^ (-c) := Real.rpow_pos_of_pos (by linarith) _
  have hbase₁ : (b : ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb' (neg_neg_of_pos hc)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hbase.le hbase₁).const_mul C
  rw [mul_zero] at ht
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (ht.eventually_le_const (half_pos hε))
  refine ⟨m₁, ?_⟩
  have hs : ContinuousAt (fun g : ℝ => K * Real.sqrt (B * g)) 0 := by fun_prop
  have hs₀ := hs.tendsto
  simp only [mul_zero, Real.sqrt_zero] at hs₀
  filter_upwards [(hs₀.mono_left nhdsWithin_le_nhds).eventually_le_const (half_pos hε)] with g hg
  intro i hi u v hu hv
  have hI : C * ((b : ℝ) ^ i) ^ (-c) ≤ ε / 2 := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (b : ℝ)) i, mul_comm (i : ℝ) (-c),
      Real.rpow_mul (by positivity : 0 ≤ (b : ℝ)), Real.rpow_natCast]
    exact hm₁ i hi
  have hU := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hK).trans hg
  have hV := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hK).trans hg
  exact ⟨hU.trans (by linarith), by linarith only [hV, hI]⟩

theorem depth_cutoff_from_coupling {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (m : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, 2 * m + 1 < M ∧
      (1 / 2 : ℝ) ^ (M - 2 * m) ≤ c / (g⁻¹ + m) := by
  have hp : 0 < c / (g⁻¹ + (m : ℝ)) := by positivity
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually_le_const hp)
  refine ⟨2 * m + n + 2, fun M hM => ⟨by omega, hn _ (by omega)⟩⟩

theorem uniform_early_level_bound {A E : ℝ} {m m₁ : ℕ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hsmall : m < m₁) {R : ℝ} (hR : |R| ≤ A) :
    |R| ≤ (A * 2 ^ m₁) * (E + (1 / 2 : ℝ) ^ m) := by
  have hm : (1 / 2 : ℝ) ^ m₁ ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall.le
  calc
    _ ≤ A := hR
    _ = (A * 2 ^ m₁) * (1 / 2 : ℝ) ^ m₁ := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := by gcongr; exact hm.trans (le_add_of_nonneg_left hE)

end Phi44.Proofs.Cum
