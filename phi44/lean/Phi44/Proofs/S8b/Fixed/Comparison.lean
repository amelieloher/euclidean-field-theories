module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shooting interval and fitted stiffness comparisons

The shooting margin in `p.fixed`, line 2430, gives a neighbourhood of
uniform radius in the bare mass. The fitted slope in line 2444 bounds
the difference of the two stiffnesses by the discrepancy of the fits.
-/

open Set

namespace Phi44.Proofs.Fixed

/-- Step 3 of `p.fixed`: a point with half the wall margin is away from both ends
of the shooting interval by the wall margin divided by twice the derivative bound. -/
public theorem mem_shooting_interval_of_margin {r : ℝ → ℝ} {a b d K l l' : ℝ}
    (hl : l ∈ Icc a b) (hK : 0 < K) (hr : StrictMonoOn r (Icc a b))
    (himage : r '' Icc a b = Icc (-d) d)
    (hdiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ r x)
    (hder : ∀ x ∈ Icc a b, |deriv r x| ≤ K)
    (hm : |r l| ≤ d / 2) (hclose : |l - l'| ≤ d / (2 * K)) :
    l' ∈ Icc a b := by
  have hab := hl.1.trans hl.2
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hd : 0 ≤ d := by linarith only [hm, abs_nonneg (r l)]
  have hleft : r a = -d := by
    have hmem : r a ∈ Icc (-d) d := himage ▸ mem_image_of_mem r ha
    obtain ⟨x, hx, hxe⟩ : -d ∈ r '' Icc a b :=
      himage.symm ▸ left_mem_Icc.mpr (by linarith only [hd])
    exact hmem.1.antisymm' (hxe ▸ hr.monotoneOn ha hx hx.1)
  have hright : r b = d := by
    have hmem : r b ∈ Icc (-d) d := himage ▸ mem_image_of_mem r hb
    obtain ⟨x, hx, hxe⟩ : d ∈ r '' Icc a b :=
      himage.symm ▸ right_mem_Icc.mpr (by linarith only [hd])
    exact hmem.2.antisymm (hxe ▸ hr.monotoneOn hx hb hx.2)
  have hdleft : d / 2 ≤ K * (l - a) := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x hx => by rw [Real.norm_eq_abs]; exact hder x hx) (convex_Icc a b) ha hl
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl.1), hleft] at h
    linarith only [h, le_abs_self (r l - -d), (abs_le.mp hm).1]
  have hdright : d / 2 ≤ K * (b - l) := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun x hx => by rw [Real.norm_eq_abs]; exact hder x hx) (convex_Icc a b) hl hb
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl.2), hright] at h
    linarith only [h, le_abs_self (d - r l), (abs_le.mp hm).2]
  have hscaled := (le_div_iff₀ (mul_pos two_pos hK)).1 hclose
  have hbound : K * |l - l'| ≤ d / 2 := by linarith only [hscaled]
  have ha' := (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hdleft)
  have hb' := (div_le_iff₀ hK).2 (by simpa only [mul_comm] using hdright)
  have hh := (le_div_iff₀ hK).2 (by simpa only [mul_comm] using hbound)
  exact ⟨by linarith only [ha', hh.trans' (le_abs_self (l - l'))],
    by linarith only [hb', hh.trans' (neg_le_abs (l - l'))]⟩

/-- Step 5 of `p.fixed`: compare two zeros using the positive fitted slope
of the first function on the admissible stiffness interval. -/
public theorem fitted_zero_distance_le {Ψ Ψ' D : ℝ → ℝ} {a b ν ν' : ℝ}
    (hν : ν ∈ Icc a b) (hν' : ν' ∈ Icc a b)
    (hzero : Ψ ν = 0) (hzero' : Ψ' ν' = 0)
    (hD : ∀ x ∈ Icc a b, HasDerivWithinAt Ψ (D x) (Icc a b) x)
    (hbound : ∀ x ∈ Icc a b, 1 / 2 ≤ D x) :
    |ν - ν'| ≤ 2 * |Ψ ν' - Ψ' ν'| := by
  have hshift (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => Ψ y - y / 2) (D x - 1 / 2) (Icc a b) x :=
    (hD x hx).sub (((hasDerivAt_id x).div_const 2).hasDerivWithinAt)
  have hmono : MonotoneOn (fun x => Ψ x - x / 2) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx => (hshift x hx).continuousWithinAt)
      (fun x hx => (hshift x (interior_subset hx)).mono interior_subset)
      (fun x hx => sub_nonneg.mpr (hbound x (interior_subset hx)))
  rw [hzero', sub_zero]
  rcases le_total ν ν' with h | h
  · have hm := hmono hν hν' h
    dsimp only at hm
    rw [hzero] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hm, le_abs_self (Ψ ν')]
  · have hm := hmono hν' hν h
    dsimp only at hm
    rw [hzero] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hm, neg_le_abs (Ψ ν')]

end Phi44.Proofs.Fixed
