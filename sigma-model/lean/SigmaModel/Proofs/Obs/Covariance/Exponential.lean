module

public import SigmaModel.Proofs.Drift.Schur.Resolvent
public import SigmaModel.Proofs.Obs.Energy.Geometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Grid.Geometry

/-! Exponential row and column bounds used for Covariance, L867. -/

public section

namespace SigmaModel.ObsCovariance

/-- A pointwise exponential bound on a plane kernel implies weighted absolute row and
column sums at half the rate. -/
theorem kernelLe_of_pointwise_exp {K : Lattice → Lattice → ℝ} {r M : ℝ}
    (hr : 0 < r)
    (hK : ∀ x y, |K x y| ≤ M * Real.exp (-r * euclNorm (x - y))) :
    KernelLe (fun x y => euclNorm (x - y)) (r / 2) K
      (M * ∑' z : Lattice, Real.exp (-(r / 2) * euclNorm z))
      (M * ∑' z : Lattice, Real.exp (-(r / 2) * euclNorm z)) := by
  let b z := M * Real.exp (-(r / 2) * euclNorm z)
  have hb : Summable b := (DriftSchur.latticeExpSummable (r / 2) (half_pos hr)).mul_left M
  have hle (x y : Lattice) :
      Real.exp (r / 2 * euclNorm (x - y)) * ‖K x y‖ ≤ b (x - y) := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hK x y) (Real.exp_pos _).le).trans_eq ?_
    unfold b
    rw [mul_comm _ (M * _), mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← tsum_mul_left]
  constructor
  · intro x
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft x)
    have he (y : Lattice) : e y = x - y := by simp [e, sub_eq_add_neg]
    have hcomp : (fun y => b (x - y)) = b ∘ e :=
      funext fun y => congrArg b (he y).symm
    have hsum : Summable (fun y => b (x - y)) := hcomp ▸ e.summable_iff.mpr hb
    have h := hsum.of_nonneg_of_le (fun _ => by positivity) (hle x)
    refine ⟨h, (h.tsum_le_tsum (hle x) hsum).trans_eq ?_⟩
    rw [hcomp]
    exact e.tsum_eq b
  · intro y
    let e := Equiv.subRight y
    have hsum : Summable (fun x => b (x - y)) := e.summable_iff.mpr hb
    have h := hsum.of_nonneg_of_le (fun _ => by positivity) (fun x => hle x y)
    refine ⟨h, (h.tsum_le_tsum (fun x => hle x y) hsum).trans_eq ?_⟩
    exact e.tsum_eq b

open scoped Matrix

open ObsEnergy

private theorem same_block_distance {g : StepGrid} (hg : g.IsLawful) {x y : Lattice}
    (hxy : g.index x = g.index y) : euclNorm (x - y) ≤ 4 * g.side := by
  let k := x - g.mat *ᵥ g.index x
  let j := y - g.mat *ᵥ g.index y
  have hk := block_diameter hg ((ObsGrid.mem_block_iff_index hg k).mp (offset_mem hg x))
  have hj := block_diameter hg ((ObsGrid.mem_block_iff_index hg j).mp (offset_mem hg y))
  have he : x - y = k + -j := by dsimp [k,j]; rw [hxy]; abel
  rw [he]
  have h := euclNorm_add_le k (-j)
  rw [euclNorm_neg] at h
  linarith

private theorem weight_le_one {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (x : Lattice) : g.weight x ≤ 1 := by
  by_cases hx : x ∈ g.block
  · have hm := grid_weight_sum hg
    rw [Finset.sum_coe_sort g.block g.weight] at hm
    have hb : g.weight x ≤ ∑ j ∈ g.block, g.weight j :=
      Finset.single_le_sum (fun j _ => grid_weight_nonneg hg j) hx
    rw [hm] at hb
    exact hb
  · have hi : g.index x ≠ 0 := fun h => hx ((ObsGrid.mem_block_iff_index hg.lawful x).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]

/-- Pointwise exponential bound on the precision, uniform for a fixed block side. -/
theorem precision_pointwise {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ) (x y : Lattice) :
    |g.precision κ x y| ≤ (max F.upper 0 + Real.exp (F.rate * (4 * g.side))) *
      Real.exp (-F.rate * euclNorm (x - y)) := by
  let d := euclNorm (x - y)
  have hdec := hκ.decay {y - x}
  have hk : |κ (y - x)| ≤ max F.upper 0 * Real.exp (-F.rate * d) := by
    have hd : euclNorm (y - x) = d := by
      rw [show y - x = -(x - y) by abel, euclNorm_neg]
    rw [Finset.sum_singleton, hd] at hdec
    have h := mul_le_mul_of_nonneg_right (hdec.trans (le_max_left F.upper (0 : ℝ)))
      (Real.exp_pos (-F.rate * d)).le
    calc
      _ = (Real.exp (F.rate * d) * |κ (y - x)|) * Real.exp (-F.rate * d) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        simp [d]
      _ ≤ _ := h
  let Q := if g.index x = g.index y then g.avg (g.index x) x * g.avg (g.index x) y else 0
  have hQ : |Q| ≤ Real.exp (F.rate * (4 * g.side)) * Real.exp (-F.rate * d) := by
    by_cases he : g.index x = g.index y
    · rw [show Q = _ from ite_eq_left he]
      unfold StepGrid.avg
      rw [abs_mul, abs_of_nonneg (grid_weight_nonneg hg _),
        abs_of_nonneg (grid_weight_nonneg hg _)]
      refine (mul_le_mul (weight_le_one hg _) (weight_le_one hg _)
        (grid_weight_nonneg hg _) zero_le_one).trans ?_
      rw [one_mul, ← Real.exp_add]
      apply Real.one_le_exp
      have hd := mul_le_mul_of_nonneg_left (same_block_distance hg.lawful he) F.rate_pos.le
      change 0 ≤ F.rate * (4 * g.side) + -F.rate * euclNorm (x - y)
      linarith only [hd]
    · rw [show Q = 0 from ite_eq_right he, abs_zero]
      positivity
  change |κ (y - x) + Q| ≤ _
  calc
    _ ≤ |κ (y - x)| + |Q| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hk hQ

/-- A uniform second exponential moment of the precision for a fixed side. -/
theorem precision_moment {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} (hg : g.IsRegular A) (hκ : IsForm F κ) (x : Lattice)
    (S : Finset Lattice) :
    let a := F.rate / 4
    let M := max F.upper 0 + Real.exp (F.rate * (4 * g.side))
    ∑ y ∈ S, euclNorm (x - y) ^ 2 * Real.exp (a * euclNorm (x - y)) *
      |g.precision κ x y| ≤ (2 / a ^ 2) *
        (M * ∑' z : Lattice, Real.exp (-(F.rate / 2) * euclNorm z)) := by
  intro a M
  have ha : 0 < a := div_pos F.rate_pos (by norm_num)
  have hb := kernelLe_of_pointwise_exp F.rate_pos (precision_pointwise hg hκ)
  have hrow := hb.1 x
  have hpoint (y : Lattice) :
      euclNorm (x - y) ^ 2 * Real.exp (a * euclNorm (x - y)) *
        |g.precision κ x y| ≤
      (2 / a ^ 2) * (Real.exp (F.rate / 2 * euclNorm (x - y)) *
        ‖g.precision κ x y‖) := by
    let d := euclNorm (x - y)
    have h := Real.pow_div_factorial_le_exp (a * d)
      (mul_nonneg ha.le (Real.sqrt_nonneg _)) 2
    norm_num at h
    have hd : d ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * d) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
      nlinarith only [h]
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ((2 / a ^ 2) * Real.exp (a * d)) * Real.exp (a * d) *
          |g.precision κ x y| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le) (abs_nonneg _)
      _ = _ := by
        rw [mul_assoc (2 / a ^ 2), ← Real.exp_add]
        have he : a * d + a * d = F.rate / 2 * d := by dsimp [a]; ring
        rw [he]
        ring
  refine (Finset.sum_le_sum fun y _ => hpoint y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((hrow.1.sum_le_tsum S (fun _ _ => by positivity)).trans hrow.2) (by positivity)

end SigmaModel.ObsCovariance
