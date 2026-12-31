module

public import Phi44.Defs.S9.TunedFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scale bounds for the fixed-coupling argument

The two-sided coupling bounds of Theorem 8.15 control all levels
comparable to `m`. The spectral parameter for the test remains in
a fixed positive interval when the lag `k` is fixed.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.TwoGrad

/-- Couplings on the interval used at paper line 5250 are comparable.
This bound only needs the two-sided estimates of Theorem 8.15. -/
public theorem coupling_compare_of_two_le {c C g : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hg : 0 < g)
    {m n : ℕ} (hmn : m ≤ 2 * n) {gm gn : ℝ} (hlo : c / (g⁻¹ + m) ≤ gm)
    (hup : gn ≤ C / (g⁻¹ + n)) :
    gn ≤ (2 * C / c) * gm := by
  have hm : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hn : 0 < g⁻¹ + (n : ℝ) := by positivity
  have hmn' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hmn
  have h := div_le_div_iff₀ hn hm |>.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hmn' hC, mul_nonneg hC (inv_nonneg.mpr hg.le)] :
      C * (g⁻¹ + m) ≤ (2 * C) * (g⁻¹ + n))
  calc
    gn ≤ C / (g⁻¹ + n) := hup
    _ ≤ (2 * C) / (g⁻¹ + m) := h
    _ = (2 * C / c) * (c / (g⁻¹ + m)) := by field_simp
    _ ≤ (2 * C / c) * gm := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- The spectral parameter lies between the values at the band endpoints. -/
public theorem band_sigma_bounds {b R : ℝ} (hb : 1 ≤ b) (m k : ℕ) (hk : k ≤ m)
    (hR : R ∈ Set.Icc (b ^ m) (b ^ (m + 1))) :
    (b ^ (k + 1))⁻¹ ^ 2 ≤ (b ^ (m - k)) ^ 2 / R ^ 2 ∧
      (b ^ (m - k)) ^ 2 / R ^ 2 ≤ (b ^ k)⁻¹ ^ 2 := by
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hR₀ : 0 < R := (pow_pos hb₀ m).trans_le hR.1
  have hm : b ^ m = b ^ (m - k) * b ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hm₁ : b ^ (m + 1) = b ^ (m - k) * b ^ (k + 1) := by
    rw [← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hk]
  rw [← div_pow]
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hb₀ _) hR₀, one_mul, ← hm₁]
    exact hR.2
  · apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ hR₀ (pow_pos hb₀ _), one_mul, ← hm]
    exact hR.1

/-- At fixed bare coupling and a fixed spectral lower bound, the
upper bound on the coupling at (m-k) eventually falls below it. -/
public theorem eventual_test_scale {g C δ : ℝ} (hg : 0 < g) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, C / (g⁻¹ + (m - k : ℕ)) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
  filter_upwards [eventually_ge_atTop (N + k)] with m hm
  have hmn : N ≤ m - k := by omega
  have hpos : 0 < g⁻¹ + ((m - k : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  calc
    C = (C / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ δ * (g⁻¹ + ((m - k : ℕ) : ℝ)) := by
      rw [mul_comm δ]
      apply mul_le_mul_of_nonneg_right _ hδ.le
      exact hN.trans ((by exact_mod_cast hmn : (N : ℝ) ≤ (m - k : ℕ)).trans
        (le_add_of_nonneg_left (inv_nonneg.mpr hg.le)))

/-- A deterministic lag (m/8) satisfies the exponential smallness
requirements of line 5250 uniformly in the torus depth. For a fixed
bare coupling, powers of the inverse coupling grow at most polynomially. -/
public theorem eventual_lag_small {b κ g c : ℝ} (hb : 1 < b) (hκ : 0 < κ)
    (hg : 0 < g) (hc : 0 < c) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℝ, c / (g⁻¹ + m) ≤ u →
      b ^ (-κ * ((m / 8 : ℕ) : ℝ)) ≤ u ^ p := by
  let r := b ^ (-κ)
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hb₀.le _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hκ)
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one p hr₀ hr₁
  let C := g⁻¹ + 16
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hlim (c ^ p / C ^ p) (by positivity))
  filter_upwards [eventually_ge_atTop (8 * max 1 N)] with m hm
  let q := m / 8
  have hq : max 1 N ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by omega)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast ((le_max_left 1 N).trans hq)
  have hqm : (m : ℝ) ≤ 16 * q := by
    exact_mod_cast (show m ≤ 16 * q by dsimp [q] at *; omega)
  have hpoly : g⁻¹ + (m : ℝ) ≤ C * q := by
    dsimp only [C]
    nlinarith only [hqm, mul_nonneg (inv_nonneg.mpr hg.le) (sub_nonneg.mpr hq₁)]
  have he := hN q ((le_max_right 1 N).trans hq)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ p * r ^ q)] at he
  intro u hu
  have hm₀ : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hu₀ : 0 < u := (div_pos hc hm₀).trans_le hu
  have hexp : b ^ (-κ * (q : ℝ)) = r ^ q := Real.rpow_mul_natCast hb₀.le _ _
  rw [hexp]
  calc
    _ ≤ (c / (g⁻¹ + m)) ^ p := by
      rw [div_pow, le_div_iff₀ (pow_pos hm₀ _), mul_comm]
      calc
        _ ≤ (C * q) ^ p * r ^ q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀.le hpoly _) (pow_nonneg hr₀ _)
        _ = C ^ p * ((q : ℝ) ^ p * r ^ q) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ (pow_pos hC _)).mp he.le
    _ ≤ u ^ p := pow_le_pow_left₀ (div_nonneg hc.le hm₀.le) hu _

/-- The two intermediate levels from the deterministic lag lie
between half the terminal band index and the testing level. -/
public theorem late_level_arithmetic {m k : ℕ} (hm : 4 * k ≤ m) (hm₁ : 8 ≤ m) :
    let q := m / 8
    let j := m - k
    let i := j - q
    let i' := j - 2 * q
    1 ≤ q ∧ m ≤ 2 * i' ∧ i' + q = i ∧ i + q = j ∧ i + 1 ≤ j ∧ q ≤ j := by
  intro q j i i'
  dsimp only [q, j, i, i']
  omega

/-- At fixed bare coupling, the loss from multiplying the squared
running coupling by the lag tends to zero uniformly in the torus
depth. This is the scale comparison used at line 5306. -/
public theorem late_lag_times_coupling_sq {g C : ℝ} (hg : 0 < g) :
    ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → u ≤ C / (g⁻¹ + m) → ((m / 8 : ℕ) : ℝ) * u ^ 2 ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (C ^ 2 / ε)
  filter_upwards [eventually_ge_atTop (max 1 N)] with m hm
  intro u hu hU
  have hd : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hm' : (m : ℝ) ≤ g⁻¹ + m := le_add_of_nonneg_left (inv_nonneg.mpr hg.le)
  have hq : ((m / 8 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 8
  calc
    _ ≤ (g⁻¹ + m) * (C / (g⁻¹ + m)) ^ 2 :=
      mul_le_mul (hq.trans hm') (pow_le_pow_left₀ hu hU 2) (sq_nonneg _) hd.le
    _ = C ^ 2 / (g⁻¹ + m) := by field_simp
    _ ≤ ε := by
      rw [div_le_iff₀ hd]
      have h := hN.trans ((by exact_mod_cast ((le_max_right 1 N).trans hm) : (N : ℝ) ≤ m).trans hm')
      exact (div_le_iff₀ hε).mp h |>.trans_eq (mul_comm _ _)

/-- The tapering width `g_m² ℓ_j` is eventually at least one.
The lag test against a polynomial lower coupling bound makes
the choice uniform in the torus depth. -/
public theorem eventual_taper_width {b g c : ℝ} (hb : 1 < b) (hg : 0 < g) (hc : 0 < c)
    (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ u : ℝ, c / (g⁻¹ + m) ≤ u →
      1 ≤ u ^ 2 * b ^ (m - k : ℕ) := by
  filter_upwards [eventual_lag_small hb zero_lt_one hg hc 2, eventually_ge_atTop (max 8 (4 * k))]
    with m hm hm'
  intro u hu
  have hq := (late_level_arithmetic ((le_max_right _ _).trans hm') ((le_max_left _ _).trans hm')).2.2.2.2.2
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hv := hm u hu
  rw [show -(1 : ℝ) * ((m / 8 : ℕ) : ℝ) = -((m / 8 : ℕ) : ℝ) by ring,
    Real.rpow_neg hb₀.le, Real.rpow_natCast] at hv
  have hp := ((pow_right_mono₀ hb.le) hq : b ^ (m / 8 : ℕ) ≤ b ^ (m - k : ℕ))
  rw [← div_le_iff₀ (pow_pos hb₀ _), one_div]
  exact (inv_anti₀ (pow_pos hb₀ _) hp).trans hv

end Phi44.Proofs.TwoGrad
