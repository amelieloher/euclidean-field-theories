module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Cyclic lengths and exponential sums on an interval

General facts used for `GapOverlapTails` (P2:L6084–6094): the length of a displacement shorter
than the period, and the bound of `∑ exp (-c |v - z|)` uniformly in the length of the interval and
in the centre `z`.
-/

public section

namespace SigmaModel.GapOverlapTails

/-- Cyclic length of an integer displacement. -/
@[expose] def cyc (w : ℕ) (z : ℤ) : ℕ := (z : ZMod w).valMinAbs.natAbs

theorem cyc_neg (w : ℕ) (z : ℤ) : cyc w (-z) = cyc w z := by
  unfold cyc
  rw [Int.cast_neg, ZMod.natAbs_valMinAbs_neg]

theorem cyc_cases {w : ℕ} [NeZero w] {z : ℤ} (h1 : -(w : ℤ) < z) (h2 : z < w) :
    (cyc w z : ℤ) = |z| ∨ (cyc w z : ℤ) = w - |z| := by
  have hr : ((z : ZMod w).valMinAbs : ZMod w) = (z : ZMod w) := ZMod.coe_valMinAbs _
  have hd : (w : ℤ) ∣ z - (z : ZMod w).valMinAbs :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hr
  have hle : (z : ZMod w).valMinAbs.natAbs ≤ w / 2 := ZMod.natAbs_valMinAbs_le _
  unfold cyc
  generalize (z : ZMod w).valMinAbs = r at hd hle ⊢
  obtain ⟨k, hk⟩ := hd
  have hw : (0 : ℤ) < w := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w)
  have k1 : -2 < k := by
    refine lt_of_mul_lt_mul_left ?_ hw.le
    omega
  have k2 : k < 2 := by
    refine lt_of_mul_lt_mul_left ?_ hw.le
    omega
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have := abs_cases z
  rcases ‹k = -1 ∨ k = 0 ∨ k = 1› with rfl | rfl | rfl <;> omega

theorem eq_of_cyc_eq_zero {w v v' : ℕ} (hv : v < w) (hv' : v' < w)
    (h : cyc w ((v : ℤ) - v') = 0) : v = v' := by
  unfold cyc at h
  rw [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- Exponential weight centred at `z`. -/
@[expose] noncomputable def peak (c : ℝ) (z : ℤ) (v : ℕ) : ℝ :=
  Real.exp (-(c * ((|(v : ℤ) - z| : ℤ) : ℝ)))

theorem peak_nonneg (c : ℝ) (z : ℤ) (v : ℕ) : 0 ≤ peak c z v := (Real.exp_pos _).le

theorem sum_peak {c : ℝ} (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ ∀ (n : ℕ) (z : ℤ), ∑ v ∈ Finset.range n, peak c z v ≤ S := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-c) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ (Real.exp_pos _).le
  have hr1 : r < 1 := hr ▸ Real.exp_lt_one_iff.2 (by linarith)
  have hpos : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
  have key : ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f s → ∑ v ∈ s, r ^ f v ≤ (1 - r)⁻¹ := by
    intro s f hf
    rw [← Finset.sum_image (f := fun i => r ^ i) hf, ← tsum_geometric_of_lt_one hr0 hr1]
    exact Summable.sum_le_tsum _ (fun i _ => pow_nonneg hr0 i)
      (summable_geometric_of_lt_one hr0 hr1)
  refine ⟨(1 - r)⁻¹ + (1 - r)⁻¹, by linarith, fun n z => ?_⟩
  have hp : ∀ v : ℕ, peak c z v = r ^ ((v : ℤ) - z).natAbs := by
    intro v
    rw [peak, hr, ← Real.exp_nat_mul, Nat.cast_natAbs]
    congr 1
    ring
  simp only [hp]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun v : ℕ => z ≤ (v : ℤ))]
  refine add_le_add (key _ _ ?_) (key _ _ ?_)
  all_goals
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb hab
    omega

end SigmaModel.GapOverlapTails
