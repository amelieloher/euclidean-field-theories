module

public import SigmaModel.Proofs.Spin.VarianceBelow.Geometry
public import SigmaModel.Proofs.Spin.Covariance.LeadingDecay
public import Mathlib.Algebra.Order.Chebyshev

/-! Array estimates for `SpinVarianceAccumulation`, L3662 and L3774–L3778.
The absolute mass and ancestor calculation use no external library code.
-/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory ObsFold SpinCovarianceProof

noncomputable section

/-- Absolute mass of a finitely supported real array. -/
@[expose] def mass (u : Lattice →₀ ℝ) : ℝ := u.sum fun _ t => |t|

theorem mass_nonneg (u : Lattice →₀ ℝ) : 0 ≤ mass u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_sq (L j : ℕ) (u : Lattice →₀ ℝ)
    (hu : u.support ⊆ spinDescendants (L^j) 0 none) :
    mass u ^ 2 ≤ spinArraySizeSq L j u := by
  have h : mass u ^ 2 ≤ (u.support.card : ℝ) * ∑ x ∈ u.support, |u x| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (SpinVarianceProof.support_card_le hu) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Quadratic form of a kernel bounded by a constant on the array support. -/
theorem quadratic_bound (u : Lattice →₀ ℝ) (V : Lattice → Lattice → ℝ) (K : ℝ)
    (hV : ∀ x ∈ u.support, ∀ y ∈ u.support, |V x y| ≤ K) :
    |spinQuadratic V u| ≤ mass u ^ 2 * K := by
  unfold spinQuadratic Finsupp.sum
  calc
    _ ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, |u x| * |u y| * K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hV x hx y hy) (by positivity)
    _ = _ := by
      rw [mass, Finsupp.sum, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]

theorem index_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) :
    (ordinaryGrid φ L).index x = fun μ => x μ / L := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs : ∀ μ, (ordinaryGrid φ L).slope x μ + ((ordinaryGrid φ L).side : ℤ) ^ 2 =
      L * (2 * x μ + 1) := by
    intro μ
    obtain ⟨a0, a1⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases μ
    · refine (congrArg (· + _) a0).trans ?_; simp [ordinaryGrid]; ring
    · refine (congrArg (· + _) a1).trans ?_; simp [ordinaryGrid]; ring
  funext μ
  have : (2 * (((ordinaryGrid φ L).side : ℕ) : ℤ) ^ 2) = L * (2 * L) := by
    simp [ordinaryGrid]; ring
  simp only [StepGrid.index, hs, this]
  rw [Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

theorem ancestor_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (m : ℕ) :
    ancestor (fun _ => ordinaryGrid φ L) 0 x m = fun μ => x μ / (L : ℤ) ^ m := by
  induction m with
  | zero => simp [ancestor]
  | succ m ih =>
    rw [ancestor, ih, index_ordinary φ hL]
    funext μ
    rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ]

theorem ancestor_cell (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (j : ℕ) {x : Lattice}
    (hx : x ∈ spinDescendants (L ^ j) 0 none) (m : ℕ) (hm : j ≤ m) :
    ancestor (fun _ => ordinaryGrid φ L) 0 x m = 0 := by
  rw [ancestor_ordinary φ hL]
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  funext μ
  have h1 : ((k μ : ℕ) : ℤ) < (L : ℤ) ^ j := by exact_mod_cast (k μ).2
  have h2 : (L : ℤ) ^ j ≤ (L : ℤ) ^ m := pow_le_pow_right₀ (by exact_mod_cast hL) hm
  simp only [Pi.zero_apply, mul_zero, zero_add]
  exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast h1.trans_le h2)

theorem zero_mem_cell (d : ℕ) (hd : 0 < d) : (0 : Lattice) ∈ spinDescendants d 0 none :=
  Finset.mem_image.mpr ⟨fun _ => ⟨0, hd⟩, by simp [spinCellOffsets], by funext μ; simp⟩

end

end SigmaModel.SpinAccumulation
