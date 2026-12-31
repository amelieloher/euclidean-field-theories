module

public import KPZ.Proofs.Sec09a.ForecastTwo.Crossing
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Separated residue classes of forecast squares

For Step 3 of the proof of Lemma 9.11, split the dyadic lattice by residues in both
coordinates. Centres of distinct squares in one class are separated by
at least the residue period times the mesh.
-/

open Filter MeasureTheory Set

namespace KPZ

/-- Colour the planar integer lattice by the two coordinate residues. -/
@[expose] public def forecastTwo_color (M : ℕ) (hM : 0 < M) (l : Fin 2 → ℤ) : Fin 2 → Fin M :=
  fun i => ⟨(l i % (M : ℤ)).toNat, by
    have hm : (0 : ℤ) < M := by exact_mod_cast hM
    have hp := Int.emod_nonneg (l i) hm.ne'
    exact_mod_cast (show (((l i % (M : ℤ)).toNat : ℕ) : ℤ) < M by
      rw [Int.toNat_of_nonneg hp]
      exact Int.emod_lt_of_pos _ hm)⟩

/-- Equal colours of different indices force the stated Euclidean separation. -/
public theorem forecastTwo_color_sep (i M : ℕ) (hM : 0 < M)
    {l l' : Fin 2 → ℤ} (hne : l ≠ l') (heq : forecastTwo_color M hM l = forecastTwo_color M hM l') :
    (M : ℝ) * (2 : ℝ) ^ i ≤ dist (forecastTwo_center i l) (forecastTwo_center i l') := by
  classical
  have hm : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hres := congrArg (fun c : Fin 2 → Fin M => ((c j).val : ℤ)) heq
  change (((l j % (M : ℤ)).toNat : ℕ) : ℤ) = (((l' j % (M : ℤ)).toNat : ℕ) : ℤ) at hres
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')] at hres
  obtain ⟨q, hq⟩ := (show (l' j - l j) % (M : ℤ) = 0 by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hres.symm) |> Int.dvd_iff_emod_eq_zero.mpr
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hq
    exact hj (sub_eq_zero.mp hq).symm
  have hqr : (1 : ℝ) ≤ |(q : ℝ)| := by
    have hin : (1 : ℤ) ≤ |q| := by
      have := abs_pos.mpr hq0
      omega
    exact_mod_cast hin
  let r := (2 : ℝ) ^ i
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcoord : (forecastTwo_center i l' - forecastTwo_center i l) j =
      r * ((l' j : ℝ) - l j) := by
    change r * ((l' j : ℝ) + 1 / 2) - r * ((l j : ℝ) + 1 / 2) = _
    ring
  have hq' : ((l' j : ℝ) - l j) = (M : ℝ) * q := by exact_mod_cast hq
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ r * ((M : ℝ) * |(q : ℝ)|) := by
      calc
        _ = r * ((M : ℝ) * 1) := by simp [r, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqr (by positivity)) hr
    _ = ‖(forecastTwo_center i l' - forecastTwo_center i l) j‖ := by
      rw [hcoord, hq', Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hr, abs_of_nonneg (by positivity : 0 ≤ (M : ℝ))]
    _ ≤ _ := PiLp.norm_apply_le _ _

/-- The enlarged disks are disjoint within each nontrivial residue class. -/
public theorem forecastTwo_disjoint_disks (i M : ℕ) (hM : 0 < M)
    {R d : ℝ} (hd : d ≤ 1) (hm : 2 * R + 1 < (M : ℝ))
    {l l' : Fin 2 → ℤ} (hne : l ≠ l') (heq : forecastTwo_color M hM l = forecastTwo_color M hM l') :
    Disjoint (Metric.closedBall (forecastTwo_center i l) (R * (2 : ℝ) ^ i + d / 8))
      (Metric.closedBall (forecastTwo_center i l') (R * (2 : ℝ) ^ i + d / 8)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hsep := forecastTwo_color_sep i M hM hne heq
  have hr : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have ht := dist_triangle (forecastTwo_center i l) x (forecastTwo_center i l')
  have hx1 := Metric.mem_closedBall.mp hx
  have hx2 := Metric.mem_closedBall.mp hx'
  rw [dist_comm x (forecastTwo_center i l)] at hx1
  have H := mul_lt_mul_of_pos_right hm (show 0 < (2 : ℝ) ^ i by positivity)
  linarith only [hsep, ht, hx1, hx2, H, hr, hd]

end KPZ
