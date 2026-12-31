module

public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S1314.TwoGrad.ScaleBounds
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform scale choices for Lemma 14.4

The deterministic lag (m/8) supplies all the exponential
smallness used at lines 5250, 5283 and 5319, while its product
with the squared coupling still tends to zero.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.TwoGrad

/-- All the coupling and scale comparisons are uniform in the
depth once the couplings satisfy the two-sided tuned bounds. -/
public theorem late_tuned_scales {b κ g c C : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      4 * k ≤ m ∧ 8 ≤ m ∧
      ∀ gm : ℝ, c / (g⁻¹ + m) ≤ gm → gm ≤ C / (g⁻¹ + m) →
        let q := m / 8
        let j := m - k
        let i := j - q
        let i' := j - 2 * q
        0 < gm ∧ gm ≤ min 1 ε ∧ (q : ℝ) * gm ^ 2 ≤ ε ∧
        b ^ (-(q : ℝ)) ≤ gm ^ 32 ∧ b ^ (-(κ * (q : ℝ))) ≤ gm ^ 16 ∧
        1 ≤ gm ^ 2 * b ^ j ∧
        (∀ l, i' ≤ l → C / (g⁻¹ + l) ≤ (2 * C / c) * gm) ∧
        C / (g⁻¹ + i) ≤ (b ^ (k + 1))⁻¹ ^ 2 ∧
        C / (g⁻¹ + j) ≤ (b ^ (k + 1))⁻¹ ^ 2 := by
  have hmin : 0 < min 1 ε := lt_min zero_lt_one hε
  obtain ⟨N,hN⟩ := exists_nat_ge (C / min 1 ε)
  have hcoup : ∀ᶠ m : ℕ in atTop, C / (g⁻¹ + m) ≤ min 1 ε := by
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ g⁻¹ + (m : ℝ) :=
      (by exact_mod_cast hm : (N : ℝ) ≤ m).trans (le_add_of_nonneg_left (inv_nonneg.mpr hg.le))
    exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hmin).mp (hN.trans hm') |>.trans_eq (mul_comm _ _))
  have hs : 0 < (b ^ (k + 1))⁻¹ ^ 2 := by positivity
  obtain ⟨N',hN'⟩ := exists_nat_ge (2 * C / (b ^ (k + 1))⁻¹ ^ 2)
  filter_upwards [eventually_ge_atTop (max 8 (max N' (4*k))), hcoup,
    late_lag_times_coupling_sq (C := C) hg ε hε,
    eventual_lag_small hb zero_lt_one hg hc 32, eventual_lag_small hb hκ hg hc 16,
    eventual_taper_width hb hg hc k]
    with m hm hcm hq he he' hwidth
  have hm₀ : 4*k ≤ m := (le_max_right N' (4*k)).trans ((le_max_right 8 _).trans hm)
  have hm₁ : 8 ≤ m := (le_max_left 8 _).trans hm
  refine ⟨hm₀,hm₁,?_⟩
  intro gm hlo hup q j i i'
  have hgₘ : 0 < gm := (div_pos hc (by positivity)).trans_le hlo
  have hsmall := (late_level_arithmetic hm₀ hm₁).2.1
  have htest (l : ℕ) (hl : m ≤ 2 * l) :
      C / (g⁻¹ + l) ≤ (b ^ (k + 1))⁻¹ ^ 2 := by
    have hn : (N' : ℝ) ≤ m := by exact_mod_cast (le_max_left N' (4*k)).trans ((le_max_right 8 _).trans hm)
    have hl' : (m : ℝ) ≤ 2 * l := by exact_mod_cast hl
    have hh := (div_le_iff₀ hs).mp (hN'.trans (hn.trans hl'))
    have hd : 0 < g⁻¹ + (l : ℝ) := by positivity
    exact (div_le_iff₀ hd).mpr (by nlinarith only [hh, mul_nonneg (inv_nonneg.mpr hg.le) hs.le])
  refine ⟨hgₘ,hup.trans hcm,hq gm hgₘ.le hup,?_,?_,hwidth gm hlo,?_,?_,?_⟩
  · have hh := he gm hlo
    simpa only [neg_mul, one_mul] using hh
  · have hh := he' gm hlo
    simpa only [neg_mul] using hh
  · intro l hl
    have hl' : m ≤ 2 * l := hsmall.trans (Nat.mul_le_mul_left _ hl)
    exact coupling_compare_of_two_le hc hC.le hg hl' hlo le_rfl
  · exact htest i (by dsimp only [i,j,q]; omega)
  · exact htest j (by dsimp only [j]; omega)

end Phi44.Proofs.TwoGrad
