module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# The number of forced attempt indices is a polylogarithm (P2:L1910–1914)

Used by `HistorySiteOmission` and `HistoryFinalOmission`: the bound `K` of
`HistoryForcedLast` can be chosen below `B (1 + log b) ^ Q`, with `B` and `Q` depending only
on the constants of `RuleProperties`.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistorySiteOmission

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
/-- A test label meets polylogarithmically many labels (P2:L1910–1912). -/
theorem card_neighbours_le (hd : RuleProperties d C P c₀ cPath) (j : J) :
    ((neighbours d.rules j).card : ℝ) ≤
      C * (4 * (Nat.ceil (logarithmic C P d.b) : ℝ) + 1) ^ 2 + 1 := by
  classical
  set r := Nat.ceil (logarithmic C P d.b) with hr
  have hC : 0 ≤ C := zero_le_one.trans hd.positive.1
  have hsub : neighbours d.rules j ⊆ insert j
      ((ball (d.rules j).centre (2 * r)).biUnion fun y =>
        Finset.univ.filter fun k => (d.rules k).centre = y) := by
    intro k hk
    unfold neighbours at hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨(d.rules k).centre, ?_, by simp⟩)
    have hadj : adjacent d.rules j k := (Finset.mem_filter.mp hk).2
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hadj
    rw [Finset.mem_inter] at hx
    have h1 := (CompactPass.mem_ball_iff _ _ _).mp (hd.patch j hx.1)
    have h2 := (CompactPass.mem_ball_iff _ _ _).mp (hd.patch k hx.2)
    have h3 := ScreenChains.maxDist_triangle (d.rules j).centre x (d.rules k).centre
    rw [ScreenChains.maxDist_comm x] at h3
    exact (CompactPass.mem_ball_iff _ _ _).mpr (by omega)
  have hball : (ball (d.rules j).centre (2 * r)).card ≤ (4 * r + 1) ^ 2 := by
    unfold ball square
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, sq]
    ring
  have hfib : (((ball (d.rules j).centre (2 * r)).biUnion fun y =>
      Finset.univ.filter fun k => (d.rules k).centre = y).card : ℝ) ≤
      C * (4 * (r : ℝ) + 1) ^ 2 := by
    calc _ ≤ ∑ y ∈ ball (d.rules j).centre (2 * r),
          ((Finset.univ.filter fun k => (d.rules k).centre = y).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ ball (d.rules j).centre (2 * r), C :=
          Finset.sum_le_sum fun y _ => hd.labelsAt y
      _ = (ball (d.rules j).centre (2 * r)).card * C := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (r : ℝ) + 1) ^ 2 * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC
          exact_mod_cast hball
      _ = _ := mul_comm _ _
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h' : ((neighbours d.rules j).card : ℝ) ≤ _ := Nat.cast_le.mpr h
  push_cast at h'
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- The index bound of `HistoryForcedLast` is at most `84 C⁵ (1 + log b) ^ (2P)`
(P2:L1900–1901, L1910–1912). -/
theorem exists_index_bound (hd : RuleProperties d C P c₀ cPath) :
    ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ logarithmic (84 * C ^ 5) (2 * P) d.b ∧
      ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K := by
  have hC : 1 ≤ C := hd.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set L := logarithmic C P d.b with hL
  have hlog : 1 ≤ (1 + Real.log d.b) := by
    have := Real.log_nonneg hd.positive.2.1
    linarith
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hlog)
  set r := Nat.ceil L with hr
  have hr1 : (r : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hL1)
    rw [← hr] at this
    linarith
  set W := C ^ 3 * L ^ 2 with hW
  have hW1 : 1 ≤ W :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hL1)
  have hsum : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤
      83 * W := by
    intro j
    have hN : ((neighbours d.rules j).card : ℝ) ≤ 82 * C * L ^ 2 := by
      refine (card_neighbours_le hd j).trans ?_
      rw [← hL, ← hr]
      have h9 : 4 * (r : ℝ) + 1 ≤ 9 * L := by linarith
      have hsq : (4 * (r : ℝ) + 1) ^ 2 ≤ (9 * L) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h9 2
      have h1 : 1 ≤ C * L ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL1)
      nlinarith [mul_le_mul_of_nonneg_left hsq hC0]
    have hs : ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤
        (neighbours d.rules j).card * C := by
      refine (Finset.sum_le_sum fun k _ => (hd.moving k).2).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ 82 * W := by
      calc _ ≤ C * (82 * C * L ^ 2 * C) :=
            mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hN hC0)) hC0
        _ = 82 * W := by rw [hW]; ring
    linarith
  refine ⟨Nat.ceil (83 * W), Nat.one_le_ceil_iff.mpr (by positivity), ?_,
    fun j => (hsum j).trans (Nat.le_ceil _)⟩
  have h := Nat.ceil_lt_add_one (show 0 ≤ 83 * W by positivity)
  have he : logarithmic (84 * C ^ 5) (2 * P) d.b = 84 * W := by
    rw [hW, hL]
    unfold logarithmic
    rw [mul_comm 2 P, pow_mul]
    ring
  rw [he]
  linarith

end SigmaModel.HistorySiteOmission
