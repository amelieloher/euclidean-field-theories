module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.S8a.Symbols
import Phi44.Proofs.S8b.Coef.RowMassMoments
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement moments of two localized rows

The coarse displacement is the sum of two centered displacements and the
rescaled fine displacement. The two centered terms can be absorbed in
the exponential decay of the rows (paper line 2150).
-/

open Real

namespace Phi44.Proofs

/-- A bound for the absolute displacement moments of two coarse rows,
uniform in their fine centers and their block side. -/
public theorem coef_two_row_weight_bound {a : ℝ} (ha : 0 < a) (p : ℕ) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) [NeZero L] (x y : Site)
      (F G : Site → ℝ) (W : Site × Site → ℝ) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ u, |F u| ≤ A * exp (-a * (siteNorm (x - (L : ℤ) • u) / L))) →
      (∀ v, |G v| ≤ B * exp (-a * (siteNorm (y - (L : ℤ) • v) / L))) →
      (∀ uv, |W uv| ≤ |((uv.2 0 : ℤ) : ℝ) - (uv.1 0 : ℝ)| ^ p) →
      let f (uv : Site × Site) := F uv.1 * G uv.2 * W uv
      Summable f ∧ ∑' uv, |f uv| ≤ C * A * B * (1 + siteNorm (x - y) / L) ^ p := by
  obtain ⟨U, hU, hrow⟩ := coef_mesh_exp_sum (half_pos ha)
  let c := (p.factorial : ℝ) / (a / 2) ^ p * exp (a / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * U ^ 2, by positivity, ?_⟩
  intro L _ x y F G W A B hA hB hF hG hW f
  let d (z u : Site) := siteNorm (z - (L : ℤ) • u) / L
  let δ := siteNorm (x - y) / L
  let E (z u : Site) := exp (-(a / 2) * d z u)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hd (z u : Site) : 0 ≤ d z u := div_nonneg (sqrt_nonneg _) hL.le
  have hδ : 0 ≤ δ := div_nonneg (sqrt_nonneg _) hL.le
  have he (z : Site) : Summable (E z) ∧ ∑' u, E z u ≤ U := hrow L z
  have hEs := (he x).1.mul_of_nonneg (he y).1 (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)
  let M := c * A * B * (1 + δ) ^ p
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdom (uv : Site × Site) : |f uv| ≤ M * (E x uv.1 * E y uv.2) := by
    obtain ⟨u, v⟩ := uv
    have hpath : siteNorm (v - u) ≤ d x u + δ + d y v := by
      have h₁ := refZ4_siteNorm_sub_le ((L : ℤ) • v) y ((L : ℤ) • u)
      have h₂ := refZ4_siteNorm_sub_le y x ((L : ℤ) • u)
      rw [← smul_sub, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm ((L : ℤ) • v) y] at h₁
      rw [refZ4_siteNorm_sub_comm y x] at h₂
      dsimp only [d, δ]
      rw [← add_div, ← add_div]
      exact (le_div_iff₀ hL).mpr (by nlinarith only [h₁, h₂])
    have hcoord : |(v 0 : ℝ) - (u 0 : ℝ)| ≤ (1 + δ) * (1 + (d x u + d y v)) := by
      have h := refZ4_abs_le_siteNorm (v - u) 0
      simp only [Pi.sub_apply, Int.cast_sub] at h
      nlinarith only [h, hpath, mul_nonneg hδ (add_nonneg (hd x u) (hd y v))]
    have hpow : (1 + (d x u + d y v)) ^ p ≤ c * exp ((a / 2) * (d x u + d y v)) := by
      have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
      have h := pow_div_factorial_le_exp ((a / 2) * (1 + (d x u + d y v)))
        (mul_nonneg (half_pos ha).le (add_nonneg zero_le_one (add_nonneg (hd x u) (hd y v)))) p
      have hh := (div_le_iff₀ hfac).mp h
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (half_pos ha) _),
        mul_comm _ ((a / 2) ^ p), ← mul_pow, mul_assoc, ← exp_add]
      simpa only [mul_add, mul_one, mul_comm (p.factorial : ℝ)] using hh
    have hW' : |W (u,v)| ≤ (1 + δ) ^ p * (c * exp ((a / 2) * (d x u + d y v))) := by
      refine ((hW (u,v)).trans (pow_le_pow_left₀ (abs_nonneg _) hcoord _)).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    dsimp only [f]
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul (hF u) (hG v) (abs_nonneg _) (by positivity)) hW'
      (abs_nonneg _) (by positivity)).trans_eq ?_
    change (A * exp (-a * d x u)) * (B * exp (-a * d y v)) *
      ((1 + δ) ^ p * (c * exp ((a / 2) * (d x u + d y v)))) =
        M * (E x u * E y v)
    calc
      _ = M * exp (-a * d x u + -a * d y v + (a / 2) * (d x u + d y v)) := by
        dsimp only [M]
        simp only [exp_add]
        ring
      _ = _ := by
        rw [show -a * d x u + -a * d y v + (a / 2) * (d x u + d y v) =
          -(a / 2) * d x u + -(a / 2) * d y v by ring, exp_add]
  have hf : Summable f := (hEs.mul_left M).of_norm_bounded fun uv => by
    simpa only [Real.norm_eq_abs] using hdom uv
  refine ⟨hf, (hf.abs.tsum_le_tsum hdom (hEs.mul_left M)).trans ?_⟩
  rw [tsum_mul_left, ((he x).1.hasSum.mul (he y).1.hasSum hEs).tsum_eq]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (he x).2 (he y).2
    (tsum_nonneg fun _ => exp_nonneg _) hU.le) hM).trans_eq (by dsimp only [M, δ]; ring)

end Phi44.Proofs
