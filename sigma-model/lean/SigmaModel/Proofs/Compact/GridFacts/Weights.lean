module
public import SigmaModel.Defs.Compact.Grid
import SigmaModel.Proofs.Compact.GridFacts.Intervals

/-! Block probabilities for P2:L887–889 and L2355–2379.
The central-square count adapts Obs/Grid/Mass.lean in this repository. -/

public section

namespace SigmaModel.CompactGridFacts
open Compact

theorem raw_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    0 ≤ g.raw φ Y x := by
  unfold Grid.raw
  split
  · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
  · exact le_rfl

private theorem width_ge (g : Grid) (y : ℕ) : g.L ≤ g.width y := by
  unfold Grid.width
  omega

private theorem point_lt {g : Grid} (hg : g.Legal) (y : ZMod g.coarse)
    {k : ℕ} (hk : k < g.width y.val) : axisStart g.L g.remainder y.val + k < g.fine := by
  have h : y.val + 1 ≤ g.coarse := ZMod.val_lt y
  have hs := (start_strict (r := g.remainder) (L := g.L) (by have := hg.2.1; omega)).monotone h
  rw [axisStart_end hg, start_succ] at hs
  omega

private theorem point_index {g : Grid} (hg : g.Legal) (y : ZMod g.coarse)
    {k : ℕ} (hk : k < g.width y.val) :
    (axisIndex g.L g.remainder (axisStart g.L g.remainder y.val + k) : ZMod g.coarse) = y := by
  rw [axisIndex_eq (by have := hg.2.1; omega) (Nat.le_add_right _ _)
    (by rw [start_succ]; omega), ZMod.natCast_zmod_val]

private theorem middle_lt {w : ℕ} (hw : 10 ≤ w) {k : ℕ} (hk : k ≤ w / 40) :
    (w - 1) / 2 + k < w := by omega

private theorem middle_coord {w : ℕ} (hw : 10 ≤ w) {k : ℕ} (hk : k ≤ w / 40) :
    |(((w - 1) / 2 + k : ℕ) - ((w : ℝ) - 1) / 2) / w| ≤ 0.1 := by
  have hw' : (10 : ℝ) ≤ w := by exact_mod_cast hw
  have hk' : 40 * k ≤ w := by omega
  have hlow' : (w : ℝ) - 1 ≤ 2 * (((w - 1) / 2 : ℕ) : ℝ) + 1 := by
    have h : (w : ℝ) ≤ 2 * (((w - 1) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show w ≤ 2 * ((w - 1) / 2) + 2 by omega)
    linarith
  have hhi' : 2 * (((w - 1) / 2 : ℕ) : ℝ) + 1 ≤ w := by exact_mod_cast (by omega :
    2 * ((w - 1) / 2) + 1 ≤ w)
  have hk'' : (40 : ℝ) * k ≤ w := by exact_mod_cast hk'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [Nat.cast_add, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w),
    div_le_iff₀ (by positivity : (0 : ℝ) < w)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def central (g : Grid) (Y : g.Y) (p : ℕ × ℕ) : g.X :=
  ((axisStart g.L g.remainder Y.1.val + (g.width Y.1.val - 1) / 2 + p.1 : ℕ),
   (axisStart g.L g.remainder Y.2.val + (g.width Y.2.val - 1) / 2 + p.2 : ℕ))

private theorem central_facts {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (Y : g.Y) (p : ℕ × ℕ) (hp₁ : p.1 ≤ g.L / 40) (hp₂ : p.2 ≤ g.L / 40) :
    g.index (central g Y p) = Y ∧
      |g.coord Y.1.val (central g Y p).1.val| ≤ 0.1 ∧
      |g.coord Y.2.val (central g Y p).2.val| ≤ 0.1 := by
  have H (y : ZMod g.coarse) (k : ℕ) (hk : k ≤ g.L / 40) :
      let a := axisStart g.L g.remainder y.val + ((g.width y.val - 1) / 2 + k)
      (a : ZMod g.fine).val = a ∧
        (axisIndex g.L g.remainder a : ZMod g.coarse) = y ∧ |g.coord y.val a| ≤ 0.1 := by
    dsimp only
    have hw := hL.trans (width_ge g y.val)
    have hk' : k ≤ g.width y.val / 40 := hk.trans (Nat.div_le_div_right (width_ge g _))
    have hlt := middle_lt hw hk'
    refine ⟨ZMod.val_natCast_of_lt (point_lt hg y hlt), point_index hg y hlt, ?_⟩
    rw [Grid.coord, Nat.cast_add]
    convert middle_coord hw hk' using 2; ring
  obtain ⟨hv₁, hi₁, hc₁⟩ := H Y.1 p.1 hp₁
  obtain ⟨hv₂, hi₂, hc₂⟩ := H Y.2 p.2 hp₂
  simp only [central, Nat.add_assoc, Grid.index, hv₁, hv₂, hi₁, hi₂, hc₁, hc₂,
    Prod.mk.eta, and_self]

theorem raw_sum_pos {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) (Y : g.Y) : 0 < ∑ x, g.raw φ Y x := by
  obtain ⟨hi, hc₁, hc₂⟩ := central_facts hg hL Y (0, 0) (Nat.zero_le _) (Nat.zero_le _)
  refine Finset.sum_pos' (fun x _ => raw_nonneg hφ g Y x)
    ⟨central g Y (0, 0), Finset.mem_univ _, ?_⟩
  rw [Grid.raw, ite_eq_left hi]
  exact mul_pos (hφ.pos _ hc₁) (hφ.pos _ hc₂)

theorem Q_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    0 ≤ g.Q φ Y x :=
  div_nonneg (raw_nonneg hφ g Y x) (Finset.sum_nonneg fun z _ => raw_nonneg hφ g Y z)

theorem Q_sum {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 10 ≤ g.L) (Y : g.Y) : ∑ x, g.Q φ Y x = 1 := by
  simp only [Grid.Q, ← Finset.sum_div]
  exact div_self (raw_sum_pos hφ hg hL Y).ne'

private theorem bump_bounds {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ (∀ a, |a| ≤ 0.1 → m ≤ φ a) ∧ ∀ a, φ a ≤ M := by
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc (a := (-0.1 : ℝ)) (b := 0.1)).exists_isMinOn
    ⟨0, by norm_num⟩ hφ.smooth.continuous.continuousOn
  obtain ⟨b, hb, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ hφ.smooth.continuous.continuousOn
  have hm := hφ.pos a (abs_le.mpr ha)
  have hM : 0 < φ b := (hφ.pos 0 (by norm_num)).trans_le (hmax (by norm_num))
  refine ⟨φ a, φ b, hm, hM, fun x hx => hmin (abs_le.mp hx), fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · exact hmax (abs_le.mp hx)
  · rw [hφ.support x (by linarith [lt_of_not_ge hx])]
    exact hM.le

private theorem central_inj {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L)
    (Y : g.Y) (p q : ℕ × ℕ)
    (hp₁ : p.1 ≤ g.L / 40) (hp₂ : p.2 ≤ g.L / 40)
    (hq₁ : q.1 ≤ g.L / 40) (hq₂ : q.2 ≤ g.L / 40)
    (he : central g Y p = central g Y q) : p = q := by
  have H (y : ZMod g.coarse) (k : ℕ) (hk : k ≤ g.L / 40) :
      ( (axisStart g.L g.remainder y.val + ((g.width y.val - 1) / 2 + k) : ℕ) :
        ZMod g.fine).val = axisStart g.L g.remainder y.val +
          ((g.width y.val - 1) / 2 + k) :=
    ZMod.val_natCast_of_lt (point_lt hg y (middle_lt (hL.trans (width_ge g _))
      (hk.trans (Nat.div_le_div_right (width_ge g _)))))
  have he₁ := congrArg (fun x : g.X => x.1.val) he
  have he₂ := congrArg (fun x : g.X => x.2.val) he
  simp only [central, Nat.add_assoc, H _ _ hp₁, H _ _ hq₁] at he₁
  simp only [central, Nat.add_assoc, H _ _ hp₂, H _ _ hq₂] at he₂
  exact Prod.ext (by omega) (by omega)

private theorem central_mass {φ : ℝ → ℝ} (hφ : IsBump φ) {g : Grid} (hg : g.Legal)
    (hL : 80 ≤ g.L) (Y : g.Y) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ a, |a| ≤ 0.1 → m ≤ φ a) :
    m ^ 2 / 6400 * (g.L : ℝ) ^ 2 ≤ ∑ x, g.raw φ Y x := by
  classical
  let s := Finset.range (g.L / 40)
  let t := (s ×ˢ s).image (central g Y)
  have ht (x : g.X) (hx : x ∈ t) : m ^ 2 ≤ g.raw φ Y x := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hi, hc₁, hc₂⟩ := central_facts hg (by omega : 10 ≤ g.L) Y p
      (Finset.mem_range.mp hp₁).le (Finset.mem_range.mp hp₂).le
    rw [Grid.raw, ite_eq_left hi, pow_two]
    exact mul_le_mul (hmin _ hc₁) (hmin _ hc₂) hm.le ((hφ.nonneg _))
  have hcard : t.card = (g.L / 40) ^ 2 := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, pow_two]
    intro p hp q hq he
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    exact central_inj hg (by omega) Y p q (Finset.mem_range.mp hp₁).le
      (Finset.mem_range.mp hp₂).le (Finset.mem_range.mp hq₁).le
      (Finset.mem_range.mp hq₂).le he
  have hsize : (g.L : ℝ) / 80 ≤ ((g.L / 40 : ℕ) : ℝ) := by
    have hc : (g.L : ℝ) ≤ 80 * ((g.L / 40 : ℕ) : ℝ) := by
      exact_mod_cast (show g.L ≤ 80 * (g.L / 40) by omega)
    linarith
  have hsq : ((g.L : ℝ) / 80) ^ 2 ≤ ((g.L / 40 : ℕ) : ℝ) ^ 2 := by gcongr
  calc
    _ = ((g.L : ℝ) / 80) ^ 2 * m ^ 2 := by ring
    _ ≤ ((g.L / 40 : ℕ) : ℝ) ^ 2 * m ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = ∑ _ ∈ t, m ^ 2 := by simp [hcard]
    _ ≤ ∑ x ∈ t, g.raw φ Y x := Finset.sum_le_sum ht
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => raw_nonneg hφ g Y x)

theorem Q_uniform {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Grid, g.Legal → 80 ≤ g.L →
      ∀ Y x, g.Q φ Y x ≤ B / (g.L : ℝ) ^ 2 := by
  obtain ⟨m, M, hm, hM, hmin, hmax⟩ := bump_bounds hφ
  refine ⟨M ^ 2 / (m ^ 2 / 6400), by positivity, fun g hg hL Y x => ?_⟩
  have hr : g.raw φ Y x ≤ M ^ 2 := by
    unfold Grid.raw
    split
    · rw [pow_two]
      exact mul_le_mul (hmax _) (hmax _) (hφ.nonneg _) hM.le
    · positivity
  have hd := central_mass hφ hg hL Y hm hmin
  have hpos := raw_sum_pos hφ hg (by omega) Y
  have hl : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  unfold Grid.Q
  calc
    _ ≤ M ^ 2 / ∑ z, g.raw φ Y z := div_le_div_of_nonneg_right hr hpos.le
    _ ≤ M ^ 2 / (m ^ 2 / 6400 * (g.L : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd
    _ = _ := by rw [div_div]

end SigmaModel.CompactGridFacts
