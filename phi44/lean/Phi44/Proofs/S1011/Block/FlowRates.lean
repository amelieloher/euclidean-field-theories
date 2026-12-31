module

public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The polynomial flow bounds used in the block argument

The estimates of Proposition 9.5 give comparable couplings at consecutive
levels, a quadratic upper bound for their increments, and the square tail
bound used at line 3799.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- All exponential errors can be absorbed into the cube of the flow
coupling eventually at fixed bare coupling, as at line 3773. -/
public theorem block_exp_eventually_le_cube {g c r : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hr : 0 ≤ r) (hr₁ : r < 1) {γ : ℕ → ℝ}
    (hγ : ∀ m : ℕ, c / (g⁻¹ + m) ≤ γ m) :
    ∀ᶠ m : ℕ in atTop, r ^ m ≤ γ m ^ 3 := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hr hr₁).const_mul ((g⁻¹ + 1) ^ 3)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const (show 0 < c ^ 3 by positivity), eventually_ge_atTop (1 : ℕ)]
    with m hm h1
  have hrm : 0 ≤ r ^ m := pow_nonneg hr m
  have hn : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have hpos : 0 < g⁻¹ + (m : ℝ) := by positivity
  have he : g⁻¹ + (m : ℝ) ≤ (g⁻¹ + 1) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hg.le)
    nlinarith only [this]
  have hpow := pow_le_pow_left₀ hpos.le he 3
  have hmul := mul_le_mul_of_nonneg_left hpow hrm
  have hlim : r ^ m * (g⁻¹ + (m : ℝ)) ^ 3 ≤ c ^ 3 := by
    refine hmul.trans ?_
    rw [mul_pow]
    linarith only [hm.le]
  have hsmall := (le_div_iff₀ (show 0 < (g⁻¹ + (m : ℝ)) ^ 3 by positivity)).mpr hlim
  rw [← div_pow] at hsmall
  exact hsmall.trans (pow_le_pow_left₀ (by positivity) (hγ m) 3)

/-- Flow estimates with a single constant independent of the bare coupling. -/
public theorem block_flow_rate_constant {b : ℕ} (hb : 3 ≤ b) {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ K ≥ (1 : ℝ), ∀ {g : ℝ}, 0 < g → g ≤ 1 → ∀ {γ v : ℕ → ℝ},
      (∀ m : ℕ, c / (g⁻¹ + m) ≤ γ m ∧ γ m ≤ A / (g⁻¹ + m) ∧ |v m - 1| ≤ 1 / 4) →
      (∀ m : ℕ, |γ (m + 1) - (γ m - betaStar b * γ m ^ 2)| ≤
        A * (γ m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * γ m ^ 2) ∧
        |v (m + 1) - v m * (1 + betaStar b * γ m ^ 2 / (48 * Real.pi ^ 2))| ≤
          A * (γ m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * γ m ^ 2)) →
      (∀ m : ℕ, |∑' i, γ (m + i) ^ 2 - γ m / betaStar b| ≤ A * γ m ^ 2) →
      (∀ m, 0 < γ m ∧ v m ∈ Set.Icc (1 / 2 : ℝ) 2) ∧
      Tendsto γ atTop (𝓝 0) ∧
      (∀ m j, m ≤ j → γ j ≤ K * γ m) ∧
      (∀ m, |γ (m + 1) - γ m| ≤ K * γ m ^ 2 ∧ |v (m + 1) - v m| ≤ K * γ m ^ 2) ∧
      ∀ m, (∑' i, γ (m + i) ^ 2) ≤ K * γ m := by
  let β := betaStar b
  let E := A * (A + 1)
  let W := (2 : ℝ) * |β| / (48 * Real.pi ^ 2)
  let K := 1 + A / c + E + |β| + W + (|β⁻¹| + A ^ 2)
  have hE : 0 ≤ E := by unfold E; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hR : 0 ≤ A / c := by positivity
  have hT : 0 ≤ |β⁻¹| + A ^ 2 := by positivity
  refine ⟨K, by unfold K; linarith only [hE, hW, hR, hT, abs_nonneg β], ?_⟩
  intro g hg hg₁ γ v hsize hrec htail
  have hden (m : ℕ) : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hγ (m : ℕ) : 0 < γ m := (div_pos hc (hden m)).trans_le (hsize m).1
  have hγA (m : ℕ) : γ m ≤ A := by
    refine (hsize m).2.1.trans (div_le_self hA.le ?_)
    exact (one_le_inv₀ hg).2 hg₁ |>.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hv (m : ℕ) : v m ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hsize m).2.2
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have ht : Tendsto γ atTop (𝓝 0) := by
    have hinfty : Tendsto (fun m : ℕ => g⁻¹ + (m : ℝ)) atTop atTop := by
      refine tendsto_atTop.2 fun R => ?_
      filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop (R - g⁻¹)] with m hM
      linarith only [hM]
    have hlim := (tendsto_inv_atTop_zero.comp hinfty).const_mul A
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun m => (hγ m).le) (Eventually.of_forall fun m => ?_)
    simpa only [Function.comp_apply, div_eq_mul_inv] using (hsize m).2.1
  refine ⟨fun m => ⟨hγ m, hv m⟩, ht, ?_, ?_, ?_⟩
  · intro m j hmj
    have hd : g⁻¹ + (m : ℝ) ≤ g⁻¹ + (j : ℝ) := add_le_add le_rfl (Nat.cast_le.mpr hmj)
    calc
      γ j ≤ A / (g⁻¹ + j) := (hsize j).2.1
      _ ≤ A / (g⁻¹ + m) := div_le_div_of_nonneg_left hA.le (hden m) hd
      _ = (A / c) * (c / (g⁻¹ + m)) := by field_simp
      _ ≤ K * γ m := mul_le_mul (by unfold K; linarith only [hE, hW, hT, abs_nonneg β])
        (hsize m).1 (by positivity) (by unfold K; positivity)
  · intro m
    have hr : ((b : ℝ) ^ m) ^ (-c) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))) (by linarith only [hc])
    have herr : A * (γ m ^ 3 + ((b : ℝ) ^ m) ^ (-c) * γ m ^ 2) ≤ E * γ m ^ 2 := by
      calc
        _ = A * ((γ m + ((b : ℝ) ^ m) ^ (-c)) * γ m ^ 2) := by ring
        _ ≤ A * ((A + 1) * γ m ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add (hγA m) hr)
            (sq_nonneg _)) hA.le
        _ = _ := by unfold E; ring
    have hvg : |v m * (betaStar b * γ m ^ 2 / (48 * Real.pi ^ 2))| ≤ W * γ m ^ 2 := by
      have hvnon : 0 ≤ v m := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hv m).1
      rw [abs_mul, abs_of_nonneg hvnon, abs_div, abs_of_nonneg (by positivity : 0 ≤ 48 * Real.pi ^ 2),
        abs_mul, abs_of_nonneg (sq_nonneg (γ m))]
      refine (mul_le_mul_of_nonneg_right (hv m).2 (by positivity)).trans_eq ?_
      unfold W β
      ring
    constructor
    · have he := abs_sub_le (γ (m + 1)) (γ m - betaStar b * γ m ^ 2) (γ m)
      rw [show γ m - betaStar b * γ m ^ 2 - γ m = -(betaStar b * γ m ^ 2) by ring, abs_neg,
        abs_mul, abs_of_nonneg (sq_nonneg (γ m))] at he
      refine he.trans ((add_le_add ((hrec m).1.trans herr) le_rfl).trans ?_)
      unfold K β
      nlinarith only [mul_nonneg hR (sq_nonneg (γ m)), mul_nonneg hW (sq_nonneg (γ m)),
        mul_nonneg hT (sq_nonneg (γ m)), sq_nonneg (γ m)]
    · have he := abs_sub_le (v (m + 1)) (v m * (1 + betaStar b * γ m ^ 2 / (48 * Real.pi ^ 2))) (v m)
      rw [show v m * (1 + betaStar b * γ m ^ 2 / (48 * Real.pi ^ 2)) - v m =
        v m * (betaStar b * γ m ^ 2 / (48 * Real.pi ^ 2)) by ring] at he
      refine he.trans ((add_le_add ((hrec m).2.trans herr) hvg).trans ?_)
      unfold K
      nlinarith only [mul_nonneg hR (sq_nonneg (γ m)), mul_nonneg (abs_nonneg β) (sq_nonneg (γ m)),
        mul_nonneg hT (sq_nonneg (γ m)), sq_nonneg (γ m)]
  · intro m
    have hh := (abs_le.mp (htail m)).2
    have hq : γ m / betaStar b ≤ |β⁻¹| * γ m := by
      rw [div_eq_mul_inv, mul_comm, ← show β = betaStar b from rfl]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hγ m).le
    have hg2 : A * γ m ^ 2 ≤ A ^ 2 * γ m := by
      nlinarith only [mul_le_mul_of_nonneg_right (hγA m) (mul_nonneg hA.le (hγ m).le)]
    unfold K
    nlinarith only [hh, hq, hg2, (hγ m).le, mul_nonneg hR (hγ m).le, mul_nonneg hE (hγ m).le,
      mul_nonneg hW (hγ m).le, mul_nonneg (abs_nonneg β) (hγ m).le]

end Phi44.Proofs
