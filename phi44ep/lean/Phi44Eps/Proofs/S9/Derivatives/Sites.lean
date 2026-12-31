module

public import Phi44Eps.Statements.S9.Amplitude
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.Sources.Test
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp

/-!
# Numbers of sites, and sums over cells

Paper `paper/phi44eps.tex`, lines 2785–2890 (proofs of Propositions 9.3 and 9.4).

* `card_le_of_ball`: a ball of radius `ρ ≥ 1` contains at most `27 ρ³` sites.
* `cell R z`: the index `m ∈ ℤ³` of the cell of mesh `R/2` that contains the site `z`; its corner `cellPoint R m = (R/2) m` is at a distance of at most `R` from `z`.
* `exists_cell_sum`: `∑_m e^{-c|y_m - x|/R} ≤ C`, uniformly in `x ∈ ℝ³` and `R > 0`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

theorem abs_coord_le (v : Space) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

/-- A ball of radius `ρ ≥ 1` around a point of `ℝ³` contains at most `27 ρ³` sites. -/
theorem card_le_of_ball {ρ : ℝ} (hρ : 1 ≤ ρ) (x : Space) (F : Finset Site) (hF : ∀ z ∈ F, ‖siteToSpace z - x‖ ≤ ρ) : (#F : ℝ) ≤ 27 * ρ ^ 3 := by
  have h1 : F ⊆ Fintype.piFinset fun k => Finset.Icc ⌈x k - ρ⌉ ⌊x k + ρ⌋ := fun z hz => by
    refine Fintype.mem_piFinset.2 fun k => ?_
    have h2 := abs_le.1 ((abs_coord_le (siteToSpace z - x) k).trans (hF z hz))
    have h3 : (siteToSpace z - x) k = z k - x k := by simp [siteToSpace]
    rw [h3] at h2
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have h4 (k : Fin 3) : (#(Finset.Icc ⌈x k - ρ⌉ ⌊x k + ρ⌋) : ℝ) ≤ 3 * ρ := by
    rw [Int.card_Icc]
    have h5 := Int.floor_le (x k + ρ)
    have h6 := Int.le_ceil (x k - ρ)
    have h7 : (((⌊x k + ρ⌋ + 1 - ⌈x k - ρ⌉).toNat : ℤ) : ℝ) = ((max (⌊x k + ρ⌋ + 1 - ⌈x k - ρ⌉) 0 : ℤ) : ℝ) := by rw [Int.toNat_eq_max]
    rw [← Int.cast_natCast, h7, Int.cast_max]
    push_cast
    exact max_le (by linarith) (by linarith)
  calc (#F : ℝ) ≤ #(Fintype.piFinset fun k => Finset.Icc ⌈x k - ρ⌉ ⌊x k + ρ⌋) := by exact_mod_cast card_le_card h1
    _ = ∏ k, (#(Finset.Icc ⌈x k - ρ⌉ ⌊x k + ρ⌋) : ℝ) := by rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ _k : Fin 3, (3 * ρ) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun k _ => h4 k
    _ = 27 * ρ ^ 3 := by rw [prod_const, card_univ, Fintype.card_fin]; ring

/-! ### Cells -/

/-- The index of the cell of mesh `R/2` that contains the site `z`. -/
noncomputable def cell (R : ℝ) (z : Site) : Site := fun k => ⌊2 * (z k : ℝ) / R⌋

/-- The corner of the cell with the index `m`. -/
noncomputable def cellPoint (R : ℝ) (m : Site) : Space := (R / 2) • siteToSpace m

private theorem norm_le_of_coord {v : Space} {a : ℝ} (ha : 0 ≤ a) (h : ∀ k, |v k| ≤ a) : ‖v‖ ≤ 2 * a := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 (k : Fin 3) : ‖v k‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  rw [Fin.sum_univ_three]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg a]

theorem norm_sub_cellPoint_le {R : ℝ} (hR : 0 < R) (z : Site) : ‖siteToSpace z - cellPoint R (cell R z)‖ ≤ R := by
  refine (norm_le_of_coord (a := R / 2) (by positivity) fun k => ?_).trans_eq (by ring)
  have h1 := Int.floor_le (2 * (z k : ℝ) / R)
  have h2 := Int.lt_floor_add_one (2 * (z k : ℝ) / R)
  have h3 : (siteToSpace z - cellPoint R (cell R z)) k = R / 2 * (2 * (z k : ℝ) / R - ⌊2 * (z k : ℝ) / R⌋) := by
    simp only [siteToSpace, cellPoint, cell, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  rw [h3, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The sum over the cells of an exponential of the distance is bounded, uniformly in the point and in `R`. -/
theorem exists_cell_sum {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ (x : Space) (F : Finset Site),
    ∑ m ∈ F, Real.exp (-(c * ‖cellPoint R m - x‖ / R)) ≤ C := by
  have hs : Summable fun y : Site => Real.exp (-(c / 2 * siteNorm y)) :=
    (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top (show 0 < c / 2 by positivity)).ne).congr fun y => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨Real.exp c * ∑' y : Site, Real.exp (-(c / 2 * siteNorm y)), mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le),
    fun R hR x F => ?_⟩
  set m₀ : Site := fun k => ⌊2 * x k / R⌋ with hm₀
  have h0 : ‖x - cellPoint R m₀‖ ≤ R := by
    refine (norm_le_of_coord (a := R / 2) (by positivity) fun k => ?_).trans_eq (by ring)
    have h1 := Int.floor_le (2 * x k / R)
    have h2 := Int.lt_floor_add_one (2 * x k / R)
    have h3 : (x - cellPoint R m₀) k = R / 2 * (2 * x k / R - ⌊2 * x k / R⌋) := by
      simp only [siteToSpace, cellPoint, hm₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 (m : Site) : Real.exp (-(c * ‖cellPoint R m - x‖ / R)) ≤ Real.exp c * Real.exp (-(c / 2 * siteNorm (m - m₀))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : cellPoint R m - cellPoint R m₀ = (R / 2) • siteToSpace (m - m₀) := by rw [cellPoint, cellPoint, siteToSpace_sub, smul_sub]
    have h3 : R / 2 * siteNorm (m - m₀) ≤ ‖cellPoint R m - x‖ + R := by
      calc R / 2 * siteNorm (m - m₀) = ‖cellPoint R m - cellPoint R m₀‖ := by rw [h2, norm_smul, Real.norm_of_nonneg (by positivity), siteNorm]
        _ ≤ ‖cellPoint R m - x‖ + ‖x - cellPoint R m₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith
    have h4 : siteNorm (m - m₀) / 2 ≤ ‖cellPoint R m - x‖ / R + 1 := by
      rw [div_add_one hR.ne', le_div_iff₀ hR]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hc.le
    rw [mul_div_assoc]
    linarith
  refine (sum_le_sum fun m _ => h1 m).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← (Equiv.subRight m₀).tsum_eq]
  exact ((Equiv.subRight m₀).summable_iff.2 hs).sum_le_tsum F fun _ _ => (Real.exp_pos _).le

/-- For a family of points at least one distance is the diameter, or larger. -/
theorem exists_configDiam_le {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → Space) : ∃ i j, configDiam x ≤ ‖x i - x j‖ := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : ι × ι => ‖x p.1 - x p.2‖
  refine ⟨p.1, p.2, Metric.diam_le_of_forall_dist_le (norm_nonneg _) ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm]
  exact hp (i, j)

theorem norm_sub_le_configDiam {ι : Type*} [Finite ι] (x : ι → Space) (i j : ι) : ‖x i - x j‖ ≤ configDiam x := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩

theorem configDiam_nonneg {ι : Type*} (x : ι → Space) : 0 ≤ configDiam x := Metric.diam_nonneg

end Phi44Eps.Proofs.Derivatives
