module

public import SigmaModel.Proofs.Stiff.PredictionComparison.Blocks
public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Compact.GridFacts.Lift
import SigmaModel.Proofs.Pred.Prediction.Average
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # One-dimensional block weights and their change with the interval, for
`GridPredictionComparison`, P2:L2918–2921. The lifted averaging weights of a cut grid are
products of the two one-dimensional weights at the lifted corner of the block, and moving the
corner by `l` sites or changing the width by one costs `(1+l)/L²`. -/

public section

namespace SigmaModel.GridPredictionComparison

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff CompactGridFacts

/-- The unnormalised weight of the offset `k` in an interval of `w` sites. -/
@[expose] noncomputable def num (φ : ℝ → ℝ) (w : ℕ) (k : ℤ) : ℝ :=
  φ (((k : ℝ) - ((w : ℝ) - 1) / 2) / w)

/-- The one-dimensional normaliser. -/
@[expose] noncomputable def mass (φ : ℝ → ℝ) (w : ℕ) : ℝ :=
  ∑ k ∈ Finset.range w, num φ w k

/-- The one-dimensional block weight. -/
@[expose] noncomputable def bw (φ : ℝ → ℝ) (w : ℕ) (k : ℤ) : ℝ := num φ w k / mass φ w

variable {φ : ℝ → ℝ}

private theorem num_eq_zero (hφ : IsBump φ) {w : ℕ} (hw : 1 ≤ w) {k : ℤ}
    (h : k < 0 ∨ (w : ℤ) ≤ k) : num φ w k = 0 := by
  apply hφ.support
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  rw [abs_div, abs_of_pos hw0, lt_div_iff₀ hw0]
  rcases h with h | h
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have hk : (w : ℝ) ≤ k := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

private theorem bump_lip (hφ : IsBump φ) :
    ∃ Λ : ℝ, 0 < Λ ∧ (∀ a b, |φ a - φ b| ≤ Λ * |a - b|) ∧ ∀ a, φ a ≤ 2 * Λ := by
  have hs : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_Icc (a := (-0.14 : ℝ)) (b := 0.14)) fun x hx => by
      apply hφ.support
      by_contra h
      exact hx (abs_le.1 (not_lt.1 h))
  obtain ⟨C, hC⟩ :=
    (hφ.smooth.of_le (by exact_mod_cast le_top)).lipschitzWith_of_hasCompactSupport hs
      (one_ne_zero)
  have hlip (a b : ℝ) : |φ a - φ b| ≤ (C + 1) * |a - b| := by
    have h := hC.dist_le_mul a b
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine ⟨C + 1, by positivity, hlip, fun a => ?_⟩
  by_cases ha : |a| ≤ 1
  · have h1 : φ 1 = 0 := hφ.support 1 (by norm_num)
    have h := hlip a 1
    rw [h1, sub_zero] at h
    have h2 : |a - 1| ≤ 2 := by
      have := abs_sub a 1
      rw [abs_one] at this
      linarith
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ C + 1 by positivity)
    linarith [le_abs_self (φ a)]
  · rw [hφ.support a (by linarith [lt_of_not_ge ha])]
    positivity

private theorem mass_lower (hφ : IsBump φ) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : ℕ, 80 ≤ w → m * w ≤ mass φ w := by
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc (a := (-0.1 : ℝ)) (b := 0.1)).exists_isMinOn
    ⟨0, by norm_num⟩ hφ.smooth.continuous.continuousOn
  have hm := hφ.pos a (abs_le.mpr ha)
  refine ⟨φ a / 80, by positivity, fun w hw => ?_⟩
  let f (j : ℕ) := (w - 1) / 2 + j
  have hsub : (Finset.range (w / 40)).image f ⊆ Finset.range w := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hj ⊢
    dsimp [f]
    omega
  have hterm (j : ℕ) (hj : j ∈ Finset.range (w / 40)) : φ a ≤ num φ w (f j) := by
    rw [Finset.mem_range] at hj
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hlo : (w : ℝ) - 2 ≤ 2 * (((w - 1) / 2 : ℕ) : ℝ) := by
      have h : (w : ℝ) ≤ 2 * (((w - 1) / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show w ≤ 2 * ((w - 1) / 2) + 2 by omega)
      linarith
    have hhi : 2 * (((w - 1) / 2 : ℕ) : ℝ) + 1 ≤ w := by
      exact_mod_cast (show 2 * ((w - 1) / 2) + 1 ≤ w by omega)
    have hj' : (40 : ℝ) * j ≤ w := by exact_mod_cast (show 40 * j ≤ w by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hw80 : (80 : ℝ) ≤ w := by exact_mod_cast hw
    apply hmin
    apply abs_le.1
    rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0, Int.cast_natCast]
    dsimp only [f]
    rw [Nat.cast_add]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn f (Finset.range (w / 40)) := fun x _ y _ h => by
    dsimp [f] at h; omega
  have hcount : (w : ℝ) / 80 ≤ ((w / 40 : ℕ) : ℝ) := by
    have h : (w : ℝ) ≤ 80 * ((w / 40 : ℕ) : ℝ) := by
      exact_mod_cast (show w ≤ 80 * (w / 40) by omega)
    linarith
  calc
    φ a / 80 * w = (w : ℝ) / 80 * φ a := by ring
    _ ≤ ((w / 40 : ℕ) : ℝ) * φ a := mul_le_mul_of_nonneg_right hcount hm.le
    _ = ∑ _j ∈ Finset.range (w / 40), φ a := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range (w / 40), num φ w (f j) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.range (w / 40)).image f, num φ w k := by
      rw [Finset.sum_image hinj]
    _ ≤ mass φ w := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hφ.nonneg _

private theorem abs_le_of_num_ne (hφ : IsBump φ) {w : ℕ} (hw : 1 ≤ w) {c : ℝ}
    (h : φ ((c - ((w : ℝ) - 1) / 2) / w) ≠ 0) : |c + 1 / 2| ≤ w := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  have hh : |(c - ((w : ℝ) - 1) / 2) / w| ≤ 0.14 := by
    by_contra hn
    exact h (hφ.support _ (not_le.1 hn))
  rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0] at hh
  have hb := abs_le.1 hh
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The unnormalised weight changes by at most `(1+l)/L` under a shift by `l` sites and a
change of the width by one. -/
private theorem num_diff (hφ : IsBump φ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ a b, |φ a - φ b| ≤ Λ * |a - b|) {L w : ℕ} (hL : 1 ≤ L) (hw : L ≤ w)
    (hw' : w ≤ L + 1) (k k' : ℤ) (l : ℕ) (h : |k - k'| ≤ l) :
    |num φ w k - num φ L k'| ≤ Λ * (1 + l) / L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hwL : (L : ℝ) ≤ w := by exact_mod_cast hw
  have hwL' : (w : ℝ) ≤ L + 1 := by exact_mod_cast hw'
  have hk : |(k : ℝ) - k'| ≤ l := by exact_mod_cast h
  have hrhs : 0 ≤ Λ * (1 + l) / L := by positivity
  let c : ℝ := ((k : ℝ) - ((w : ℝ) - 1) / 2) / w
  let c' : ℝ := ((k' : ℝ) - ((L : ℝ) - 1) / 2) / L
  have hc : c - c' = ((k : ℝ) + 1 / 2) / w - ((k' : ℝ) + 1 / 2) / L := by
    dsimp [c, c']
    field_simp
    ring
  have main : |c - c'| ≤ (1 + l) / L → |num φ w k - num φ L k'| ≤ Λ * (1 + l) / L := by
    intro hcc
    refine (hlip c c').trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcc hΛ
  have hgap : 0 ≤ (w : ℝ) - L ∧ (w : ℝ) - L ≤ 1 := ⟨by linarith, by linarith⟩
  by_cases h1 : φ c = 0
  · by_cases h2 : φ c' = 0
    · change |φ c - φ c'| ≤ _
      rw [h1, h2, sub_zero, abs_zero]
      exact hrhs
    · apply main
      have hb := abs_le_of_num_ne hφ hL h2
      have he : c - c' = ((k' : ℝ) + 1 / 2) * (-((w : ℝ) - L) / (w * L)) +
          ((k : ℝ) - k') / w := by
        rw [hc]; field_simp; ring
      have h₁ : |((k' : ℝ) + 1 / 2) * (-((w : ℝ) - L) / (w * L))| ≤ 1 / L := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hgap.1,
          abs_of_pos (mul_pos hw0 hL0)]
        calc
          _ ≤ (L : ℝ) * (1 / (w * L)) := by
            apply mul_le_mul hb _ (by positivity) hL0.le
            exact div_le_div_of_nonneg_right hgap.2 (by positivity)
          _ = 1 / w := by field_simp
          _ ≤ 1 / L := one_div_le_one_div_of_le hL0 hwL
      have h₂ : |((k : ℝ) - k') / w| ≤ l / L := by
        rw [abs_div, abs_of_pos hw0]
        exact div_le_div₀ (by positivity) hk hL0 hwL
      rw [he, add_div]
      exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  · apply main
    have hb := abs_le_of_num_ne hφ (hL.trans hw) h1
    have he : c - c' = ((k : ℝ) + 1 / 2) * (-((w : ℝ) - L) / (w * L)) +
        ((k : ℝ) - k') / L := by
      rw [hc]; field_simp; ring
    have h₁ : |((k : ℝ) + 1 / 2) * (-((w : ℝ) - L) / (w * L))| ≤ 1 / L := by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hgap.1,
        abs_of_pos (mul_pos hw0 hL0)]
      calc
        _ ≤ (w : ℝ) * (1 / (w * L)) := by
          apply mul_le_mul hb _ (by positivity) hw0.le
          exact div_le_div_of_nonneg_right hgap.2 (by positivity)
        _ = 1 / L := by field_simp
    have h₂ : |((k : ℝ) - k') / L| ≤ l / L := by
      rw [abs_div, abs_of_pos hL0]
      exact div_le_div_of_nonneg_right hk hL0.le
    rw [he, add_div]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private theorem mass_diff (hφ : IsBump φ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : ∀ a b, |φ a - φ b| ≤ Λ * |a - b|) (hM : ∀ a, φ a ≤ 2 * Λ) {L w : ℕ}
    (hL : 1 ≤ L) (hw : L ≤ w) (hw' : w ≤ L + 1) :
    |mass φ w - mass φ L| ≤ 3 * Λ := by
  rcases (show w = L ∨ w = L + 1 by omega) with rfl | rfl
  · rw [sub_self, abs_zero]; positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hterm (k : ℕ) (_ : k ∈ Finset.range L) :
      |num φ (L + 1) k - num φ L k| ≤ Λ * (1 + (0 : ℕ)) / L :=
    num_diff hφ hΛ hlip hL hw hw' k k 0 (by simp)
  have hs : |∑ k ∈ Finset.range L, (num φ (L + 1) k - num φ L k)| ≤ Λ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, add_zero, mul_one,
      mul_div_cancel₀ _ hL0.ne']
  have hlast : |num φ (L + 1) (L : ℕ)| ≤ 2 * Λ := by
    unfold num
    rw [abs_of_nonneg (hφ.nonneg _)]
    exact hM _
  have he : mass φ (L + 1) - mass φ L =
      (∑ k ∈ Finset.range L, (num φ (L + 1) k - num φ L k)) + num φ (L + 1) (L : ℕ) := by
    unfold mass
    rw [Finset.sum_range_succ, Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

/-- Size and change of the one-dimensional weights; `K` depends on the bump only. -/
theorem bw_estimates (hφ : IsBump φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ L w : ℕ, 80 ≤ L → L ≤ w → w ≤ L + 1 →
      (∀ k, 0 ≤ bw φ w k ∧ bw φ w k ≤ K / L) ∧
      ∀ (k k' : ℤ) (l : ℕ), |k - k'| ≤ l →
        |bw φ w k - bw φ L k'| ≤ K * (1 + l) / (L : ℝ) ^ 2 := by
  obtain ⟨Λ, hΛ, hlip, hM⟩ := bump_lip hφ
  obtain ⟨m, hm, hmass⟩ := mass_lower hφ
  refine ⟨2 * Λ / m + (Λ / m + 6 * Λ ^ 2 / m ^ 2), by positivity, ?_⟩
  intro L w hL hw hw'
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hwL : (L : ℝ) ≤ w := by exact_mod_cast hw
  have hmw : m * L ≤ mass φ w :=
    (mul_le_mul_of_nonneg_left hwL hm.le).trans (hmass w (hL.trans hw))
  have hmL : m * L ≤ mass φ L := hmass L hL
  have hmp : 0 < m * (L : ℝ) := mul_pos hm hL0
  have hwp := hmp.trans_le hmw
  have hLp := hmp.trans_le hmL
  constructor
  · intro k
    refine ⟨div_nonneg (hφ.nonneg _) hwp.le, ?_⟩
    refine (div_le_div₀ (by positivity) (hM _) hmp hmw).trans ?_
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hL0.le
    exact le_add_of_nonneg_right (by positivity)
  · intro k k' l hk
    have h₁ := num_diff hφ hΛ.le hlip (show 1 ≤ L by omega) hw hw' k k' l hk
    have h₂ := mass_diff hφ hΛ.le hlip hM (show 1 ≤ L by omega) hw hw'
    have he : bw φ w k - bw φ L k' = (num φ w k - num φ L k') / mass φ w +
        num φ L k' * (mass φ L - mass φ w) / (mass φ w * mass φ L) := by
      unfold bw
      field_simp [hwp.ne', hLp.ne']
      ring
    have hA : |(num φ w k - num φ L k') / mass φ w| ≤ Λ / m * (1 + l) / (L : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos hwp]
      refine (div_le_div₀ (by positivity) h₁ hmp hmw).trans (le_of_eq ?_)
      field_simp
    have hB : |num φ L k' * (mass φ L - mass φ w) / (mass φ w * mass φ L)| ≤
        6 * Λ ^ 2 / m ^ 2 * (1 + l) / (L : ℝ) ^ 2 := by
      have hn : |num φ L k'| ≤ 2 * Λ := by
        unfold num
        rw [abs_of_nonneg (hφ.nonneg _)]
        exact hM _
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hwp hLp), abs_sub_comm (mass φ L)]
      have hstep : |num φ L k'| * |mass φ w - mass φ L| / (mass φ w * mass φ L) ≤
          (2 * Λ) * (3 * Λ) / ((m * L) * (m * L)) :=
        div_le_div₀ (by positivity) (mul_le_mul hn h₂ (abs_nonneg _) (by positivity))
          (mul_pos hmp hmp) (mul_le_mul hmw hmL hmp.le hwp.le)
      refine hstep.trans ?_
      have hl : (1 : ℝ) ≤ 1 + l := le_add_of_nonneg_right (Nat.cast_nonneg _)
      have he' : (2 * Λ) * (3 * Λ) / ((m * L) * (m * L)) =
          6 * Λ ^ 2 / m ^ 2 * 1 / (L : ℝ) ^ 2 := by field_simp; ring
      rw [he']
      gcongr
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add hA hB).trans ?_)
    rw [← add_div, ← add_mul]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_left (by positivity)

/-- The normaliser of a block is the product of the one-dimensional normalisers. -/
private theorem raw_sum (g : Grid) (hg : g.Legal) (Y : g.Y) :
    ∑ x, g.raw φ Y x =
      mass φ (g.width Y.1.val) * mass φ (g.width Y.2.val) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  let e (k : ℕ × ℕ) : g.X :=
    (((axisStart g.L g.remainder Y.1.val + k.1 : ℕ) : ZMod g.fine),
      ((axisStart g.L g.remainder Y.2.val + k.2 : ℕ) : ZMod g.fine))
  let s := Finset.range (g.width Y.1.val) ×ˢ Finset.range (g.width Y.2.val)
  have hlt (t : ZMod g.coarse) (k : ℕ) (hk : k < g.width t.val) :
      axisStart g.L g.remainder t.val + k < g.fine := by
    have h : t.val + 1 ≤ g.coarse := ZMod.val_lt t
    have hs := (start_strict (r := g.remainder) hL).monotone h
    rw [axisStart_end hg, start_succ] at hs
    omega
  have hidx (t : ZMod g.coarse) (k : ℕ) (hk : k < g.width t.val) :
      (axisIndex g.L g.remainder (axisStart g.L g.remainder t.val + k) : ZMod g.coarse) = t := by
    rw [axisIndex_eq hL (Nat.le_add_right _ _) (by rw [start_succ]; omega),
      ZMod.natCast_zmod_val]
  have hraw (k : ℕ × ℕ) (hk : k ∈ s) :
      g.raw φ Y (e k) = num φ (g.width Y.1.val) k.1 * num φ (g.width Y.2.val) k.2 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hk
    rw [Finset.mem_range] at h₁ h₂
    have hi : g.index (e k) = Y := by
      simp only [Grid.index, e, ZMod.val_natCast_of_lt (hlt _ _ h₁),
        ZMod.val_natCast_of_lt (hlt _ _ h₂), hidx _ _ h₁, hidx _ _ h₂, Prod.mk.eta]
    have hv₁ : (e k).1.val = axisStart g.L g.remainder Y.1.val + k.1 :=
      ZMod.val_natCast_of_lt (hlt _ _ h₁)
    have hv₂ : (e k).2.val = axisStart g.L g.remainder Y.2.val + k.2 :=
      ZMod.val_natCast_of_lt (hlt _ _ h₂)
    have hco (y o : ℕ) : g.coord y (axisStart g.L g.remainder y + o) =
        (((o : ℤ) : ℝ) - ((g.width y : ℝ) - 1) / 2) / g.width y := by
      unfold Grid.coord
      rw [Nat.cast_add, Int.cast_natCast, add_sub_cancel_left]
    rw [Grid.raw, ite_eq_left hi, hv₁, hv₂, hco, hco]
    rfl
  have hinj : Set.InjOn e s := by
    intro a ha b hb hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.1 ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.1 hb
    rw [Finset.mem_range] at ha₁ ha₂ hb₁ hb₂
    have h₁ := congrArg (fun x : g.X => x.1.val) hab
    have h₂ := congrArg (fun x : g.X => x.2.val) hab
    simp only [e, ZMod.val_natCast_of_lt (hlt _ _ ha₁),
      ZMod.val_natCast_of_lt (hlt _ _ hb₁)] at h₁
    simp only [e, ZMod.val_natCast_of_lt (hlt _ _ ha₂),
      ZMod.val_natCast_of_lt (hlt _ _ hb₂)] at h₂
    exact Prod.ext (by omega) (by omega)
  have hsupp : ∀ x ∈ Finset.univ, x ∉ s.image e → g.raw φ Y x = 0 := by
    intro x _ hx
    by_contra hne
    have hi : g.index x = Y := by
      by_contra hn
      exact hne (ite_eq_right hn)
    have h₀ := partition_index g hg x 0
    have h₁ := partition_index g hg x 1
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, hi] at h₀ h₁
    rw [start_succ] at h₀ h₁
    apply hx
    refine Finset.mem_image.2 ⟨(x.1.val - axisStart g.L g.remainder Y.1.val,
      x.2.val - axisStart g.L g.remainder Y.2.val), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    · simp only [e, Nat.add_sub_cancel' h₀.1, Nat.add_sub_cancel' h₁.1,
        ZMod.natCast_zmod_val, Prod.mk.eta]
  rw [← Finset.sum_subset (Finset.subset_univ (s.image e)) hsupp, Finset.sum_image hinj,
    Finset.sum_congr rfl hraw]
  unfold mass
  rw [Finset.sum_mul_sum, ← Finset.sum_product']

/-- The lifted averaging weight is the product of the one-dimensional weights at the
lifted corner of the block; this holds at every site of the plane. -/
theorem liftQ_eq (g : Grid) (hg : g.Legal) (hφ : IsBump φ) (X z : Lattice) :
    g.liftQ φ X z =
      bw φ (wid g (X 0)) (z 0 - start g (X 0)) *
        bw φ (wid g (X 1)) (z 1 - start g (X 1)) := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hw (j : Fin 2) : 1 ≤ wid g (X j) := hL.trans_le (le_wid g _)
  by_cases h : g.liftIndex z = X
  · have hm (j : Fin 2) : start g (X j) ≤ z j ∧ z j < start g (X j) + wid g (X j) := by
      have hh := liftAxis_mem g hg (z j)
      have he : g.liftAxis (z j) = X j := congrFun h j
      rwa [he] at hh
    have hi : g.index ((Periods.square g.fine g.fine).proj z) =
        (Periods.square g.coarse g.coarse).proj X := by
      rw [← SigmaModel.Pred.Prediction.liftIndex_proj, h]
    have hc := coarse_pos' g
    have hval (j : Fin 2) : ((X j : ZMod g.coarse)).val = (X j % (g.coarse : ℤ)).toNat := by
      have h := ZMod.val_intCast (n := g.coarse) (X j)
      omega
    have hwid (j : Fin 2) : g.width ((X j : ZMod g.coarse)).val = wid g (X j) := by
      rw [hval]; rfl
    have hx (j : Fin 2) : g.coord ((X j : ZMod g.coarse)).val ((z j : ZMod g.fine)).val =
        (((z j - start g (X j) : ℤ) : ℝ) - ((wid g (X j) : ℝ) - 1) / 2) / wid g (X j) := by
      set t := ((X j : ZMod g.coarse)).val with ht
      have htc : t < g.coarse := ZMod.val_lt _
      have hstart : start g (X j) =
          (X j / (g.coarse : ℤ)) * g.fine + axisStart g.L g.remainder t := by
        rw [← blockStart_apply g hg X j]
        simp only [blockStart, ht, hval]
      set k := z j - start g (X j) with hk
      have hk0 : 0 ≤ k := by have := (hm j).1; omega
      have hkw : k < g.width t := by rw [hwid]; have := (hm j).2; omega
      have hlt : axisStart g.L g.remainder t + k.toNat < g.fine := by
        have hs := (start_strict (r := g.remainder) hL).monotone (Nat.succ_le_of_lt htc)
        rw [axisStart_end hg, start_succ] at hs
        omega
      have hv : ((z j : ZMod g.fine)).val = axisStart g.L g.remainder t + k.toNat := by
        have he : z j = (axisStart g.L g.remainder t + k.toNat : ℕ) +
            (g.fine : ℤ) * (X j / (g.coarse : ℤ)) := by
          have h1 := Int.toNat_of_nonneg hk0
          push_cast
          rw [mul_comm (g.fine : ℤ)]
          omega
        have hz : ((z j : ZMod g.fine)) =
            ((axisStart g.L g.remainder t + k.toNat : ℕ) : ZMod g.fine) := by
          conv_lhs => rw [he]
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast g.fine, ZMod.natCast_self,
            zero_mul, add_zero, Int.cast_natCast]
        rw [hz, ZMod.val_natCast_of_lt hlt]
      have hkr : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [Grid.coord, hv, hwid, Nat.cast_add, hkr]
      ring
    have hp : (Periods.square g.coarse g.coarse).proj X =
        ((X 0 : ZMod g.coarse), (X 1 : ZMod g.coarse)) := rfl
    have hq : (Periods.square g.fine g.fine).proj z =
        ((z 0 : ZMod g.fine), (z 1 : ZMod g.fine)) := rfl
    rw [hp, hq] at hi
    rw [Grid.liftQ, ite_eq_left h, Grid.Q, raw_sum g hg, Grid.raw, ite_eq_left hi]
    simp only [hx, hwid]
    unfold bw num
    rw [div_mul_div_comm]
  · have hz : ∃ j : Fin 2, z j - start g (X j) < 0 ∨
        (wid g (X j) : ℤ) ≤ z j - start g (X j) := by
      by_contra! hn
      apply h
      funext j
      exact liftAxis_eq g hg (z j) (X j) (by have := (hn j).1; omega)
        (by have := (hn j).2; omega)
    rw [SigmaModel.Pred.Prediction.liftQ_eq_zero g φ h]
    obtain ⟨j, hj⟩ := hz
    have h0 : bw φ (wid g (X j)) (z j - start g (X j)) = 0 := by
      rw [bw, num_eq_zero hφ (hw j) hj, zero_div]
    fin_cases j
    · simp only [Fin.zero_eta] at h0
      rw [h0, zero_mul]
    · simp only [Fin.mk_one] at h0
      rw [h0, mul_zero]

end SigmaModel.GridPredictionComparison
