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
# Localized lattice sandwiches

The two conditional means and the conditioned covariance form a path
from one fine site to the other. The path bounds the fine displacement
and the two row sums are uniform (paper line 2164).
-/

open Real

namespace Phi44.Proofs

/-- Summing a product of the two lattice rows and the short line retains
half of its exponential decay between the fine endpoints. -/
public theorem coef_short_sandwich_bound {a : ℝ} (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) [NeZero L] (F G : Site → ℝ)
      (A : Site → Site → ℝ) (x y : Site) {B₁ B₂ B₃ : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ →
      (∀ u, |F u| ≤ B₁ * exp (-a * (siteNorm (x - (L : ℤ) • u) / L))) →
      (∀ v, |G v| ≤ B₂ * exp (-a * (siteNorm (y - (L : ℤ) • v) / L))) →
      (∀ u v, |A u v| ≤ B₃ * exp (-a * siteNorm (u - v))) →
      let f := fun uv : Site × Site => F uv.1 * A uv.1 uv.2 * G uv.2
      Summable f ∧ ∑' uv, |f uv| ≤
        C * (B₁ * B₂ * B₃) * exp (-(a / 2) * (siteNorm (x - y) / L)) := by
  obtain ⟨U, hU, hrow⟩ := coef_mesh_exp_sum (a := a / 2) (half_pos ha)
  refine ⟨U ^ 2, by positivity, ?_⟩
  intro L _ F G A x y B₁ B₂ B₃ hB₁ hB₂ hB₃ hF hG hA f
  let d (z u : Site) := siteNorm (z - (L : ℤ) • u) / L
  let E (z u : Site) := exp (-(a / 2) * d z u)
  let c := B₁ * B₂ * B₃ * exp (-(a / 2) * (siteNorm (x - y) / L))
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he (z : Site) : Summable (E z) ∧ ∑' u, E z u ≤ U := hrow L z
  have hs : Summable fun uv : Site × Site => E x uv.1 * E y uv.2 :=
    (he x).1.mul_of_nonneg (he y).1 (fun _ => exp_nonneg _) (fun _ => exp_nonneg _)
  have hpoint (uv : Site × Site) : |f uv| ≤ c * (E x uv.1 * E y uv.2) := by
    obtain ⟨u, v⟩ := uv
    have hxy : siteNorm (x - y) / L ≤ d x u + siteNorm (u - v) + d y v := by
      have h₁ := refZ4_siteNorm_sub_le x ((L : ℤ) • u) y
      have h₂ := refZ4_siteNorm_sub_le ((L : ℤ) • u) ((L : ℤ) • v) y
      rw [← smul_sub, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm ((L : ℤ) • u) y] at h₂
      rw [refZ4_siteNorm_sub_comm ((L : ℤ) • v) y] at h₂
      rw [refZ4_siteNorm_sub_comm ((L : ℤ) • u) y] at h₁
      dsimp only [d]
      calc
        _ ≤ (siteNorm (x - (L : ℤ) • u) + (L : ℝ) * siteNorm (u - v) +
              siteNorm (y - (L : ℤ) • v)) / L :=
          (div_le_div_iff_of_pos_right hL).mpr (by linarith only [h₁, h₂])
        _ = _ := by field_simp
    dsimp only [f]
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul (hF u) (hA u v) (abs_nonneg _) (by positivity))
      (hG v) (abs_nonneg _) (by positivity)).trans ?_
    have harg : -a * d x u + -a * siteNorm (u - v) + -a * d y v ≤
        -(a / 2) * (siteNorm (x - y) / L) + (-(a / 2) * d x u + -(a / 2) * d y v) := by
      nlinarith only [mul_le_mul_of_nonneg_left hxy ha.le, mul_nonneg ha.le (refZ4_siteNorm_nonneg (u - v))]
    change (B₁ * exp (-a * d x u)) * (B₃ * exp (-a * siteNorm (u - v))) *
      (B₂ * exp (-a * d y v)) ≤ _
    calc
      _ = (B₁ * B₂ * B₃) * exp (-a * d x u + -a * siteNorm (u - v) + -a * d y v) := by
        simp only [exp_add]
        ring
      _ ≤ (B₁ * B₂ * B₃) * exp (-(a / 2) * (siteNorm (x - y) / L) +
          (-(a / 2) * d x u + -(a / 2) * d y v)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr harg) (by positivity)
      _ = _ := by simp only [c, E, exp_add, mul_assoc]
  have hf : Summable f := (hs.mul_left c).of_norm_bounded fun uv => by
    simpa only [Real.norm_eq_abs] using hpoint uv
  refine ⟨hf, (hf.abs.tsum_le_tsum hpoint (hs.mul_left c)).trans ?_⟩
  rw [tsum_mul_left, ((he x).1.hasSum.mul (he y).1.hasSum hs).tsum_eq]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (he x).2 (he y).2 (tsum_nonneg fun _ => exp_nonneg _) hU.le) hc).trans_eq (by
      dsimp only [c]
      ring)

end Phi44.Proofs
