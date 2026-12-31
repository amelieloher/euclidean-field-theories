module

public import SigmaModel.Statements.Gap.SeamParts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `GapSeamCount`

P2:L5825–5828: at most `O(h)` places of a square of side `h` lie at each depth, so the sum of the
exponentials of the depths is `O(h)`. The depth is a minimum of eight numbers, each of which reads
one coordinate of the place injectively. The sum over that coordinate is at most a geometric
series, and the other coordinate takes `h` values.
-/

public section

namespace SigmaModel.GapSeamCount

open Gap

/-- Exponentials of distinct natural numbers add up to at most the geometric series. -/
private theorem sum_exp_le {c : ℝ} (hc : 0 < c) {h : ℕ} (φ : Fin h → ℕ)
    (hφ : Function.Injective φ) :
    ∑ a, Real.exp (-c * φ a) ≤ (1 - Real.exp (-c))⁻¹ := by
  have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hpow : ∀ k : ℕ, Real.exp (-c * k) = Real.exp (-c) ^ k := fun k => by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
  simp only [hpow]
  rw [← Finset.sum_image (f := fun k => Real.exp (-c) ^ k) hφ.injOn]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le h1).sum_le_tsum _
    fun _ _ => by positivity

/-- The two distances of a coordinate to the ends `0` and `N - 1`. -/
private theorem sum_exp_ends_le {c : ℝ} (hc : 0 < c) {h N : ℕ} (φ : Fin h → ℕ)
    (hφ : Function.Injective φ) (hN : ∀ a, φ a < N) :
    ∑ a, Real.exp (-c * (min (φ a) (N - 1 - φ a) : ℕ)) ≤ 2 * (1 - Real.exp (-c))⁻¹ := by
  have hψ : Function.Injective fun a => N - 1 - φ a := fun a b hab => by
    have := hN a
    have := hN b
    have hab : N - 1 - φ a = N - 1 - φ b := hab
    exact hφ (by omega)
  have hmin : ∀ a, Real.exp (-c * (min (φ a) (N - 1 - φ a) : ℕ)) ≤
      Real.exp (-c * φ a) + Real.exp (-c * (N - 1 - φ a : ℕ)) := by
    intro a
    rcases min_choice (φ a) (N - 1 - φ a) with e | e <;> rw [e]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun a _ => hmin a).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (sum_exp_le hc φ hφ) (sum_exp_le hc _ hψ)

/-- The coordinate on the period of the places of a side of length `h ≤ w`. -/
private theorem injective_val_add {w h : ℕ} [NeZero w] (hh : h ≤ w) (o : ZMod w) :
    Function.Injective fun a : Fin h => (o + (a.val : ZMod w)).val := by
  intro a b hab
  have h1 := add_left_cancel (ZMod.val_injective w hab)
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (a.isLt.trans_le hh),
    ZMod.val_natCast_of_lt (b.isLt.trans_le hh)] at h2
  exact Fin.ext h2

private theorem exp_min_le (c : ℝ) (a b : ℕ) :
    Real.exp (-c * (min a b : ℕ)) ≤ Real.exp (-c * a) + Real.exp (-c * b) := by
  rcases min_choice a b with e | e <;> rw [e]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

end SigmaModel.GapSeamCount

namespace SigmaModel

open Gap GapSeamCount

theorem GapSeamCount.proof : GapSeamCount.Stmt := by
  intro c hc
  have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hK : 0 < (1 - Real.exp (-c))⁻¹ := inv_pos.mpr (sub_pos.mpr h1)
  refine ⟨8 * (1 - Real.exp (-c))⁻¹, by positivity, fun w _ _ o h hh => ?_⟩
  set K := (1 - Real.exp (-c))⁻¹
  -- the four one-coordinate functions
  let side : Fin h → ℝ := fun a => Real.exp (-c * (min a.val (h - 1 - a.val) : ℕ))
  let cut : ZMod w → Fin h → ℝ := fun p a =>
    Real.exp (-c * (min (p + (a.val : ZMod w)).val (w - 1 - (p + (a.val : ZMod w)).val) : ℕ))
  have hside : ∑ a, side a ≤ 2 * K :=
    sum_exp_ends_le hc (fun a : Fin h => a.val) Fin.val_injective fun a => a.isLt
  have hcut : ∀ p, ∑ a, cut p a ≤ 2 * K := fun p =>
    sum_exp_ends_le hc _ (injective_val_add hh p) fun _ => ZMod.val_lt _
  have hle : ∀ i : Fin h × Fin h, Real.exp (-c * seamDepth o i) ≤
      (side i.1 + side i.2) + (cut o.1 i.1 + cut o.2 i.2) := fun i => by
    refine (exp_min_le c _ _).trans (add_le_add ?_ ?_)
    · exact exp_min_le c _ _
    · exact exp_min_le c _ _
  refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have a1 := mul_le_mul_of_nonneg_left hside hh0
  have a2 := mul_le_mul_of_nonneg_left (hcut o.1) hh0
  have a3 := mul_le_mul_of_nonneg_left (hcut o.2) hh0
  linarith

end SigmaModel
