module

public import SigmaModel.Proofs.Field.Paths.Cells
public import SigmaModel.Statements.Bg.Paths.BesselLocal
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! A square with room for the cell averages in `FieldCutoffPaths` (L8245–L8246, L8280). -/

public section

open Set
open scoped SchwartzMap

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev Bg.PeriodicFourier

theorem cell_dist_bound {a x y : Amb 2} {L : ℝ} {l : ℕ} (hL : 0 < L)
    {i : CellIndex l} (hx : x ∈ dyadicCell a L l i) (hy : y ∈ dyadicCell a L l i) :
    dist x y ≤ 2 * cellSide L l := by
  rw [mem_cell_iff] at hx hy
  have hd := cellSide_pos hL l
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have hk (j : Fin 2) : ‖(x - y) j‖ ^ 2 ≤ cellSide L l ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖x j - y j‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hy j).2, (hx j).1], by linarith [(hx j).2, (hy j).1]⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hk j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith only [h, sq_nonneg (cellSide L l)]

theorem cutoff_geometry (χ : Amb 2 → ℝ) (hc : HasCompactSupport χ) :
    ∃ (ρ : ℝ) (a : Amb 2) (L : ℝ) (ψ : 𝓢(Amb 2, ℂ)),
      0 < ρ ∧ 0 < L ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ fourierSquareInterior a L ∧
      (∀ x, ρ < ‖x‖ → χ x = 0) ∧ Metric.closedBall 0 ρ ⊆ fourierSquare a L ∧
      ∀ l (i : CellIndex (l + 3)) x y, x ∈ dyadicCell a L (l + 3) i →
        y ∈ dyadicCell a L (l + 3) i → χ x ≠ 0 → ψ y = 1 := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : Amb 2)
  let ρ := max 1 r
  have hρ : 0 < ρ := zero_lt_one.trans_le (le_max_left _ _)
  let a : Amb 2 := WithLp.toLp 2 (fun _ => -4 * ρ)
  let L := 8 * ρ
  have hL : 0 < L := by dsimp [L]; positivity
  let b : ContDiffBump (0 : Amb 2) := ⟨3 * ρ, 7 * ρ / 2, by positivity, by linarith⟩
  have hcomp : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let ψ : 𝓢(Amb 2, ℂ) := hcomp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hψ (x : Amb 2) : ψ x = (b x : ℂ) := rfl
  have hsupport : tsupport ψ ⊆ Metric.closedBall 0 (7 * ρ / 2) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    have hb : x ∈ Function.support b := fun hz => hx (by simp [hψ, hz])
    exact b.tsupport_eq ▸ subset_closure hb
  have hinner {x : Amb 2} (hx : x ∈ Metric.closedBall 0 (7 * ρ / 2)) :
      x ∈ fourierSquareInterior a L := by
    intro j
    have hj := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at hj
    have hxa := abs_le.mp (hj.trans (mem_closedBall_zero_iff.mp hx))
    change -4 * ρ < x j ∧ x j < -4 * ρ + 8 * ρ
    constructor <;> linarith [hxa.1, hxa.2]
  have hχbound {x : Amb 2} (hx : χ x ≠ 0) : ‖x‖ ≤ ρ :=
    (mem_closedBall_zero_iff.mp (hr (subset_closure hx))).trans (le_max_right _ _)
  refine ⟨ρ, a, L, ψ, hρ, hL, hcomp, fun x hx => hinner (hsupport hx), ?_, ?_, ?_⟩
  · intro x hx
    exact not_not.mp (fun hn => not_lt_of_ge (hχbound hn) hx)
  · intro x hx
    rw [square_eq_box]
    have hs := hinner (show x ∈ Metric.closedBall 0 (7 * ρ / 2) from
      Metric.closedBall_subset_closedBall (by linarith) hx)
    exact fun j => ⟨(hs j).1.le, (hs j).2⟩
  · intro l i x y hx hy hχ
    have hside : cellSide L (l + 3) ≤ ρ := by
      dsimp [cellSide, L]
      rw [pow_add]
      apply (div_le_iff₀ (by positivity)).2
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := l)
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 8 * ρ by positivity)]
    have hdist := cell_dist_bound hL (i := i) hy hx
    rw [dist_eq_norm] at hdist
    have hynorm : ‖y‖ ≤ 3 * ρ := by
      calc
        _ = ‖y - x + x‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith [hχbound hχ]
    rw [hψ, b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hynorm), Complex.ofReal_one]

end SigmaModel.FieldPaths
