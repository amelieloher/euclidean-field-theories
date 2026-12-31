module

public import SigmaModel.Proofs.Mob.ConditionalLower.Profiles
public import SigmaModel.Proofs.Tools.SphereBasics.Box

/-! Cutoff edge weights for MobWaveScore (L5573–L5575, L5593–L5596). -/

public section

namespace SigmaModel.MobWaveScore

open MobLower FormCalc

variable {R : ℕ} [NeZero R]

private theorem mem_of_val {a x : Site R R} {s : ℕ}
    (h₁ : (x-a).1.val < s) (h₂ : (x-a).2.val < s) : x ∈ square a s := by
  apply CostTuples.mem_square_coords.mpr
  refine ⟨_, h₁, _, h₂, ?_⟩
  simp only [CostTuples.squareCorner, ZMod.natCast_zmod_val]
  change x = a + (x - a)
  abel

omit [NeZero R] in
private theorem offset_plus {a x : Site R R} {s : ℕ} (hs : s < R)
    (hx : x ∈ square a s) (i : Fin 2) :
    ((x + step R R i - a).1.val : ℝ) =
      ((x-a).1.val : ℝ) + (if i = 0 then 1 else 0) ∧
    ((x + step R R i - a).2.val : ℝ) =
      ((x-a).2.val : ℝ) + (if i = 1 then 1 else 0) := by
  obtain ⟨j, hj, k, hk, rfl⟩ := CostTuples.mem_square_coords.mp hx
  have hj' : j + 1 < R := by omega
  have hk' : k + 1 < R := by omega
  have he (b : Site R R) : CostTuples.squareCorner a j k + b - a =
      ((j : ZMod R), (k : ZMod R)) + b := by
    unfold CostTuples.squareCorner
    abel
  have he' : CostTuples.squareCorner a j k - a = ((j : ZMod R), (k : ZMod R)) := by
    unfold CostTuples.squareCorner
    abel
  rw [he, he']
  fin_cases i
  · change (↑((j : ZMod R) + 1).val : ℝ) = ↑(j : ZMod R).val + 1 ∧
      (↑((k : ZMod R) + 0).val : ℝ) = ↑(k : ZMod R).val + 0
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt hj', add_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs)]
    norm_num
  · change (↑((j : ZMod R) + 0).val : ℝ) = ↑(j : ZMod R).val + 0 ∧
      (↑((k : ZMod R) + 1).val : ℝ) = ↑(k : ZMod R).val + 1
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt hk', add_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs)]
    norm_num

omit [NeZero R] in
private theorem offset_minus {a x : Site R R} {s : ℕ} (hs : s < R)
    (hx : x ∈ square a s) (i : Fin 2) (h₁ : 0 < (x-a).1.val)
    (h₂ : 0 < (x-a).2.val) :
    ((x - step R R i - a).1.val : ℝ) =
      ((x-a).1.val : ℝ) - (if i = 0 then 1 else 0) ∧
    ((x - step R R i - a).2.val : ℝ) =
      ((x-a).2.val : ℝ) - (if i = 1 then 1 else 0) := by
  obtain ⟨j, hj, k, hk, rfl⟩ := CostTuples.mem_square_coords.mp hx
  have he : CostTuples.squareCorner a j k - a = ((j : ZMod R), (k : ZMod R)) := by
    unfold CostTuples.squareCorner
    abel
  rw [he] at h₁ h₂
  change 0 < (j : ZMod R).val at h₁
  change 0 < (k : ZMod R).val at h₂
  rw [ZMod.val_natCast_of_lt (hj.trans hs)] at h₁
  rw [ZMod.val_natCast_of_lt (hk.trans hs)] at h₂
  have he' (b : Site R R) : CostTuples.squareCorner a j k - b - a =
      ((j : ZMod R), (k : ZMod R)) - b := by
    unfold CostTuples.squareCorner
    abel
  rw [he', he]
  fin_cases i
  · change (↑((j : ZMod R) - 1).val : ℝ) = ↑(j : ZMod R).val - 1 ∧
      (↑((k : ZMod R) - 0).val : ℝ) = ↑(k : ZMod R).val - 0
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ j),
      ZMod.val_natCast_of_lt (by omega : j-1 < R), sub_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs),
      Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  · change (↑((j : ZMod R) - 0).val : ℝ) = ↑(j : ZMod R).val - 0 ∧
      (↑((k : ZMod R) - 1).val : ℝ) = ↑(k : ZMod R).val - 1
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k),
      ZMod.val_natCast_of_lt (by omega : k-1 < R), sub_zero,
      ZMod.val_natCast_of_lt (hj.trans hs), ZMod.val_natCast_of_lt (hk.trans hs),
      Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num

/-- The strip of sites in the score estimate, L5586. -/
@[expose] def strip {a : Site R R} {s : ℕ} (r : ℝ) (x : square a s) : Prop :=
  ((x.val-a).1.val : ℝ) + 1 ≤ 8*r ∨
  (s : ℝ) - (x.val-a).1.val ≤ 8*r ∨
  ((x.val-a).2.val : ℝ) + 1 ≤ 8*r ∨
  (s : ℝ) - (x.val-a).2.val ≤ 8*r

private theorem cutoff_one {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {a x : Site R R} {s : ℕ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ square a s)
    (h₁ : 6*r ≤ ((x-a).1.val : ℝ)+1) (h₂ : 6*r ≤ (s : ℝ)-(x-a).1.val)
    (h₃ : 6*r ≤ ((x-a).2.val : ℝ)+1) (h₄ : 6*r ≤ (s : ℝ)-(x-a).2.val) :
    mobWaveCutoff ζ a s r x = 1 := by
  simp only [mobWaveCutoff, hx, ite_true]
  rw [hζ.2.2.2 _ ((le_div_iff₀ hr).mpr h₁),
    hζ.2.2.2 _ ((le_div_iff₀ hr).mpr (by linarith)),
    hζ.2.2.2 _ ((le_div_iff₀ hr).mpr h₃),
    hζ.2.2.2 _ ((le_div_iff₀ hr).mpr (by linarith))]
  norm_num

/-- A nonzero cutoff has all nearest neighbours in the square, L5573. -/
theorem cutoff_zero_boundary {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {a : Site R R} {s : ℕ} (hs : s < R) {r : ℝ} (hr : 1 ≤ r)
    (x : square a s) (hx : x.val ∈ screenInnerBoundary (square a s)) :
    mobWaveCutoff ζ a s r x.val = 0 := by
  by_contra hn
  have hr0 : 0 < r := by linarith
  have hcut (v : ℝ) (hv : ζ (v/r) ≠ 0) : 2*r < v := by
    by_contra! hv'
    exact hv (hζ.2.2.1 _ ((div_le_iff₀ hr0).mpr hv'))
  simp only [mobWaveCutoff, x.property, ite_true, mul_ne_zero_iff] at hn
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hn
  have h₁ := hcut _ h₁
  have h₂ := hcut _ h₂
  have h₃ := hcut _ h₃
  have h₄ := hcut _ h₄
  have ha : 0 < (x.val-a).1.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at h₁
    linarith
  have hb : 0 < (x.val-a).2.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at h₃
    linarith
  obtain ⟨_, i, hi⟩ := hx
  rcases hi with hi | hi
  · obtain ⟨hp,hq⟩ := offset_plus hs x.property i
    apply hi (mem_of_val ?_ ?_)
    all_goals first | exact_mod_cast (show ((x.val + step R R i-a).1.val : ℝ) < s by
                                      rw [hp]; split <;> linarith)
                    | exact_mod_cast (show ((x.val + step R R i-a).2.val : ℝ) < s by
                                      rw [hq]; split <;> linarith)
  · obtain ⟨hp,hq⟩ := offset_minus hs x.property i ha hb
    apply hi (mem_of_val ?_ ?_)
    all_goals first | exact_mod_cast (show ((x.val - step R R i-a).1.val : ℝ) < s by
                                      rw [hp]; split <;> linarith)
                    | exact_mod_cast (show ((x.val - step R R i-a).2.val : ℝ) < s by
                                      rw [hq]; split <;> linarith)

/-- In the complement of the strip both the base and its neighbours in the box
have cutoff one. -/
theorem cutoff_bulk {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {a : Site R R} {s : ℕ} (hs : s < R) {r : ℝ} (hr : 1 ≤ r)
    (x : square a s) (hx : ¬ strip r x) :
    mobWaveCutoff ζ a s r x.val = 1 ∧
    ∀ y : square a s, ∀ i : Fin 2,
      (y.val = x.val + step R R i ∨ y.val = x.val - step R R i) →
      mobWaveCutoff ζ a s r y.val = 1 := by
  have hr0 : 0 < r := by linarith
  simp only [strip, not_or, not_le] at hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx
  refine ⟨cutoff_one hζ hr0 x.property (by linarith) (by linarith)
    (by linarith) (by linarith), ?_⟩
  have ha : 0 < (x.val-a).1.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at h₁
    linarith
  have hb : 0 < (x.val-a).2.val := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at h₃
    linarith
  intro y i hy
  refine cutoff_one hζ hr0 y.property ?_ ?_ ?_ ?_
  all_goals rcases hy with h | h
  all_goals first
    | rw [h, (offset_plus hs x.property i).1]; split <;> linarith
    | rw [h, (offset_plus hs x.property i).2]; split <;> linarith
    | rw [h, (offset_minus hs x.property i ha hb).1]; split <;> linarith
    | rw [h, (offset_minus hs x.property i ha hb).2]; split <;> linarith

end SigmaModel.MobWaveScore

