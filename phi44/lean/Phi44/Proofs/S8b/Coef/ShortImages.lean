module

public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Images of a short line on the torus

Shortest representatives minimize the lattice distance. Every noncentral
periodic image also carries an exponential cost in the torus side divided by
the scale of the line (paper line 2164).
-/

open Real

namespace Phi44.Proofs

private theorem coef_short_image_min {N : ℕ} [NeZero N] (z : TorusSite N) (w : Site) :
    siteNorm (torusLift z) ≤ siteNorm (torusLift z + (N : ℤ) • w) := by
  unfold siteNorm
  apply sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  let k := (torusLift z + (N : ℤ) • w) i
  have he : (k : ZMod N) = z i := by
    simp only [k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, torusLift, ZMod.coe_valMinAbs]
  have h := ZMod.natAbs_min_of_le_div_two N ((z i).valMinAbs) k
    (by rw [ZMod.coe_valMinAbs, he]) (ZMod.natAbs_valMinAbs_le _)
  have hn : |((z i).valMinAbs : ℝ)| ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  change ((z i).valMinAbs : ℝ) ^ 2 ≤ (k : ℝ) ^ 2
  rw [← sq_abs ((z i).valMinAbs : ℝ), ← sq_abs (k : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) hn _

private theorem coef_short_image_nonzero (w : Site) (hw : w ≠ 0) : 1 ≤ siteNorm w := by
  have hi : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨i, hi⟩ := hi
  have h : (1 : ℤ) ≤ |w i| := by
    have := abs_pos.mpr hi
    omega
  have hh : (1 : ℝ) ≤ |(w i : ℝ)| := by exact_mod_cast h
  exact hh.trans (refZ4_abs_le_siteNorm w i)

/-- The periodized short kernel differs from its central image by an
exponentially localized tail of order at most scale over side. -/
public theorem coef_short_image_tail {a : ℝ} (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (L : ℝ), 0 < L → L ≤ N →
      ∀ (z : TorusSite N) (K : Site → ℝ) {B : ℝ}, 0 ≤ B →
      (∀ w, |K w| ≤ B * exp (-a * (siteNorm w / L))) →
      let f := fun w : Site => K (torusLift z + (N : ℤ) • w)
      Summable f ∧
        |(∑' w : Site, f w) - K (torusLift z)| ≤
          C * B * (L / N) * exp (-(a / 3) * (siteNorm (torusLift z) / L)) := by
  let E (w : Site) := exp (-(a / 6) * siteNorm w)
  have hE : Summable E := by
    simpa only [sub_zero, E] using refZ4_exp_summable (show 0 < a / 6 by positivity) 0
  let C := (6 / a) * (∑' w, E w)
  have hC : 0 < C := by
    have ht := hE.le_tsum (0 : Site) (fun _ _ => exp_nonneg _)
    exact mul_pos (by positivity) ((exp_pos _).trans_le ht)
  refine ⟨C, hC, ?_⟩
  intro N _ L hL hLN z K B hB hK f
  let d (w : Site) := siteNorm (torusLift z + (N : ℤ) • w) / L
  let d₀ := siteNorm (torusLift z) / L
  have hN : (0 : ℝ) < N := hL.trans_le hLN
  have hNL : 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hLN)
  have hd₀ (w : Site) : d₀ ≤ d w :=
    div_le_div_of_nonneg_right (coef_short_image_min z w) hL.le
  have hd (w : Site) : (N : ℝ) / L * siteNorm w ≤ 2 * d w := by
    have hh := refZ4_siteNorm_sub_le (torusLift z + (N : ℤ) • w) 0 (torusLift z)
    rw [add_sub_cancel_left, refZ4_siteNorm_smul, sub_zero, zero_sub, refZ4_siteNorm_neg] at hh
    have hh' := coef_short_image_min z w
    have h := div_le_div_of_nonneg_right (show (N : ℝ) * siteNorm w ≤
      2 * siteNorm (torusLift z + (N : ℤ) • w) by linarith only [hh, hh']) hL.le
    dsimp only [d]
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h
  have hfit (w : Site) : |f w| ≤ B * E w := by
    refine (hK _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB)
    change -a * d w ≤ -(a / 6) * siteNorm w
    have h := (le_mul_of_one_le_left (refZ4_siteNorm_nonneg w) hNL).trans (hd w)
    have h₀ : 0 ≤ d w := div_nonneg (refZ4_siteNorm_nonneg _) hL.le
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le, mul_nonneg ha.le h₀]
  have hf : Summable f := (hE.mul_left B).of_norm_bounded fun w => by
    simpa only [Real.norm_eq_abs] using hfit w
  let T (w : Site) := if w = 0 then 0 else f w
  have hT : Summable T := (hE.mul_left B).of_norm_bounded fun w => by
    rw [Real.norm_eq_abs]
    dsimp only [T]
    split_ifs
    · rw [abs_zero]
      exact mul_nonneg hB (exp_nonneg _)
    · exact hfit w
  have hdecay (w : Site) : |T w| ≤
      (B * exp (-(a / 3) * d₀) * exp (-(a / 6) * ((N : ℝ) / L))) * E w := by
    dsimp only [T]
    split_ifs with hw
    · rw [abs_zero]
      positivity
    refine (hK _).trans ?_
    have h₁ := (le_mul_of_one_le_right (show 0 ≤ (N : ℝ) / L by positivity)
      (coef_short_image_nonzero _ hw)).trans (hd w)
    have h₂ := (le_mul_of_one_le_left (refZ4_siteNorm_nonneg w) hNL).trans (hd w)
    rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
    change -a * d w ≤ -(a / 3) * d₀ + (-(a / 6) * ((N : ℝ) / L) + -(a / 6) * siteNorm w)
    nlinarith only [mul_le_mul_of_nonneg_left (hd₀ w) ha.le,
      mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₂ ha.le]
  have hEq : (∑' w, f w) - K (torusLift z) = ∑' w, T w := by
    rw [← hf.sum_add_tsum_subtype_compl (s := {0}), Finset.sum_singleton]
    have h₀ : f 0 = K (torusLift z) := by simp [f]
    rw [h₀, add_sub_cancel_left, ← hT.sum_add_tsum_subtype_compl (s := {0}),
      Finset.sum_singleton, show T 0 = 0 by simp [T], zero_add]
    exact tsum_congr fun w => by simp [T, show w.1 ≠ 0 by simpa using w.2]
  have hex : exp (-(a / 6) * ((N : ℝ) / L)) ≤ (6 / a) * (L / N) := by
    let r := a / 6 * ((N : ℝ) / L)
    have hr : 0 < r := by dsimp [r]; positivity
    have hr' : r ≤ exp r := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp r)
    rw [show -(a / 6) * ((N : ℝ) / L) = -r by dsimp [r]; ring, exp_neg]
    calc
      _ ≤ r⁻¹ := inv_anti₀ hr hr'
      _ = _ := by dsimp [r]; field_simp
  refine ⟨hf, ?_⟩
  rw [hEq]
  have hn := norm_tsum_le_tsum_norm (f := T) hT.norm
  simp only [Real.norm_eq_abs] at hn
  refine hn.trans ((hT.abs.tsum_le_tsum hdecay (hE.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (by positivity))
    (tsum_nonneg fun _ => exp_nonneg _)).trans_eq (by dsimp only [C, d₀]; ring)

end Phi44.Proofs
