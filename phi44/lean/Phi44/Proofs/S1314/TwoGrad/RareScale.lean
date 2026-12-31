module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Uniform scale of the clipping error

At fixed width of the response band, use the upper coupling
envelope in the probability threshold. This threshold is
independent of the final torus depth.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.TwoGrad

/-- The probability threshold tends to zero with a gain after
multiplication by the inverse coupling in line 5266. -/
public theorem late_rare_threshold {g c C K σ₀ : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hC : 0 < C) (hK : 0 < K) (hσ₀ : 0 < σ₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      let γ := 4 * K ^ 2 * (C / (g⁻¹ + m)) ^ 12 / σ₀
      γ ∈ Set.Ioc (0 : ℝ) 1 ∧
        ∀ {u σ : ℝ}, c / (g⁻¹ + m) ≤ u → u ≤ C / (g⁻¹ + m) → σ₀ ≤ σ →
          4 * K ^ 2 * u ^ 12 / σ ≤ γ ∧ u⁻¹ * γ ^ (1 / 10 : ℝ) ≤ δ := by
  let A := 4 * K ^ 2 * C ^ 12 / σ₀
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < A ^ (1 / 10 : ℝ) / c := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((max 1 A) + max 1 ((A ^ (1 / 10 : ℝ) / c) / δ) ^ 5)
  filter_upwards [eventually_ge_atTop N] with m hm
  let t := g⁻¹ + (m : ℝ)
  let γ := 4 * K ^ 2 * (C / t) ^ 12 / σ₀
  have ht : 0 < t := by dsimp only [t]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hNt : (N : ℝ) ≤ t :=
    (by exact_mod_cast hm : (N : ℝ) ≤ m).trans (le_add_of_nonneg_left (inv_nonneg.mpr hg.le))
  have hAt : max 1 A ≤ t := (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans (hN.trans hNt)
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans hAt
  have hγ' : γ = A / t ^ 12 := by dsimp only [γ,A]; rw [div_pow]; ring
  refine ⟨⟨hγ, ?_⟩, ?_⟩
  · change γ ≤ 1
    rw [hγ', div_le_one (pow_pos ht _)]
    exact (le_max_right _ _).trans (hAt.trans (le_self_pow₀ ht₁ (by decide)))
  intro u σ hu hU hσ
  have hu₀ : 0 < u := (div_pos hc ht).trans_le hu
  have hs : 0 < σ := hσ₀.trans_le hσ
  constructor
  · exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀.le hU 12) (by positivity)) hσ₀ hσ
  have hInv : u⁻¹ ≤ t / c := by
    simpa only [inv_div] using inv_anti₀ (div_pos hc ht) hu
  let B := A ^ (1 / 10 : ℝ) / c
  have hBt : max 1 (B / δ) ^ 5 ≤ t := (le_add_of_nonneg_left
    (zero_le_one.trans (le_max_left _ _))).trans (hN.trans hNt)
  have hpow : t ^ (1 / 5 : ℝ) ≥ B / δ := by
    refine (le_max_right (1 : ℝ) (B / δ)).trans ?_
    have h := Real.rpow_le_rpow (pow_nonneg (by positivity) 5) hBt (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ max 1 (B / δ))] at h
    norm_num at h
    exact max_le h.1 h.2
  have htPow : 0 < t ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos ht _
  calc
    _ ≤ (t / c) * γ ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hγ.le _)
    _ = B / t ^ (1 / 5 : ℝ) := by
      rw [hγ', Real.div_rpow hA.le (pow_nonneg ht.le _), ← Real.rpow_natCast t 12,
        ← Real.rpow_mul ht.le, show ((12 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 + 1 / 5 by norm_num,
        Real.rpow_add ht, Real.rpow_one]
      dsimp only [B]
      field_simp
    _ ≤ δ := (div_le_iff₀ htPow).mpr ((div_le_iff₀' hδ).mp hpow)

end Phi44.Proofs.TwoGrad
