module

public import SigmaModel.Proofs.Moves.Potential.Geometry

/-! The origins that meet a move, and the origins with a full interior margin,
P2:L1241–1243. -/

public section

namespace SigmaModel.MovePotential

open Compact CostTuples

/-- All square origins whose square can meet a radius-k move. -/
def outerOrigins {R : ℕ} (y : Site R R) (k m : ℕ) : Finset (Site R R) :=
  square (y - (((m + k : ℕ) : ZMod R), ((m + k : ℕ) : ZMod R))) (m + 2 * k + 1)

/-- Origins with a full margin w around the move, for side m=t+2(k+w). -/
def innerOrigins {R : ℕ} (y : Site R R) (k w t : ℕ) : Finset (Site R R) :=
  square (y - (((t + k + w : ℕ) : ZMod R), ((t + k + w : ℕ) : ZMod R))) (t + 1)

theorem outerOrigins_of_intersection {R : ℕ} {y a z : Site R R} {k m : ℕ}
    (hz : z ∈ ball y k) (ha : z ∈ square a (m + 1)) :
    a ∈ outerOrigins y k m := by
  obtain ⟨i, hi, j, hj, h₁⟩ := mem_square_coords.mp hz
  obtain ⟨u, hu, v, hv, h₂⟩ := mem_square_coords.mp ha
  refine mem_square_coords.mpr ⟨m - u + i, by omega, m - v + j, by omega, ?_⟩
  have e := h₁.symm.trans h₂
  apply Prod.ext
  · have e₁ := congrArg Prod.fst e
    simp only [squareCorner, Prod.fst_add, Prod.fst_sub] at e₁ ⊢
    push_cast [Nat.cast_sub (show u ≤ m by omega)]
    linear_combination -e₁
  · have e₂ := congrArg Prod.snd e
    simp only [squareCorner, Prod.snd_add, Prod.snd_sub] at e₂ ⊢
    push_cast [Nat.cast_sub (show v ≤ m by omega)]
    linear_combination -e₂

theorem innerOrigins_subset {R : ℕ} (y : Site R R) (k w t : ℕ) :
    innerOrigins y k w t ⊆ outerOrigins y k (t + 2 * (k + w)) := by
  intro a ha
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp ha
  refine mem_square_coords.mpr ⟨i + 2 * k + w, by omega, j + 2 * k + w, by omega, ?_⟩
  apply Prod.ext <;> simp only [squareCorner, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring

theorem innerOrigins_core {R : ℕ} {y a : Site R R} {k w t : ℕ}
    (ha : a ∈ innerOrigins y k w t) :
    ball y k ⊆ squareCore a (t + 2 * (k + w)) w := by
  intro z hz
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp ha
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_square_coords.mp hz
  unfold squareCore
  refine mem_square_coords.mpr ⟨t - i + u, by omega, t - j + v, by omega, ?_⟩
  apply Prod.ext <;> simp [squareCorner, Nat.cast_sub (show i ≤ t by omega),
    Nat.cast_sub (show j ≤ t by omega)] <;> ring

theorem innerOrigins_card {R : ℕ} (y : Site R R) (k w t : ℕ)
    (hR : t + 1 ≤ R) : (innerOrigins y k w t).card = (t + 1) ^ 2 := by
  unfold innerOrigins
  exact square_card _ hR

theorem outerOrigins_card {R : ℕ} (y : Site R R) (k m : ℕ)
    (hR : m + 2 * k + 1 ≤ R) : (outerOrigins y k m).card = (m + 2 * k + 1) ^ 2 := by
  unfold outerOrigins
  exact square_card _ hR

theorem outerOrigins_dist {R : ℕ} {y a : Site R R} {k m : ℕ}
    (ha : a ∈ outerOrigins y k m) : siteDist a y ≤ 2 * (m + k) :=
  offset_square_dist y a (m + k) (m + 2 * k + 1) (m + k) le_rfl (by omega) ha

private theorem held_range {R : ℕ} (a : ZMod R) (m : ℕ) :
    ∃ j ≤ m, held a m = a + (j : ZMod R) := by
  unfold held
  split
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · exact ⟨m, le_rfl, rfl⟩

private theorem reflectedAxis_range {R : ℕ} (a : ZMod R) (m : ℕ)
    (b : Bool) (x : ZMod R) :
    ∃ j ≤ m, reflectedAxis a m b x = a + (j : ZMod R) := by
  unfold reflectedAxis
  dsimp only
  split
  · exact held_range a m
  · rename_i hk
    split
    · refine ⟨min (x - doubleStart a m b).val (2 * m - (x - doubleStart a m b).val),
        ?_, rfl⟩
      omega
    · exact ⟨_, Nat.sub_le _ _, rfl⟩

private theorem agree_read {R n : ℕ} {a : Site R R} {m : ℕ}
    {q q' : Config (Site R R) n} (h : ∀ z ∈ square a (m + 1), q' z = q z)
    {x y : ZMod R} (hx : ∃ i ≤ m, x = a.1 + (i : ZMod R))
    (hy : ∃ j ≤ m, y = a.2 + (j : ZMod R)) : q' (x,y) = q (x,y) := by
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  exact h _ (mem_square_coords.mpr ⟨i, by omega, j, by omega, rfl⟩)

/-- Reflected energies read only the points of the original square. -/
theorem centeredReflection_agree {R n : ℕ} (G : Config (Site R R) n → ℝ)
    (a : Site R R) (m : ℕ) (q q' : Config (Site R R) n)
    (h : ∀ z ∈ square a (m + 1), q' z = q z) :
    centeredReflection G q' a m = centeredReflection G q a m := by
  unfold centeredReflection reflectedEnergy
  apply Finset.sum_congr rfl
  intro S _
  let p₁ := reflectedAxis a.1 m (decide (0 ∈ S))
  let p₂ := reflectedAxis a.2 m (decide (1 ∈ S))
  let h₁ := held a.1 m
  let h₂ := held a.2 m
  have e₀ : q' (h₁,h₂) = q (h₁,h₂) :=
    agree_read h (held_range _ _) (held_range _ _)
  have e₁ : (fun x : Site R R => q' (p₁ x.1, p₂ x.2)) =
      fun x => q (p₁ x.1, p₂ x.2) :=
    funext fun _ => agree_read h (reflectedAxis_range ..) (reflectedAxis_range ..)
  have e₂ : (fun x : Site R R => q' (p₁ x.1, h₂)) = fun x => q (p₁ x.1, h₂) :=
    funext fun _ => agree_read h (reflectedAxis_range ..) (held_range ..)
  have e₃ : (fun x : Site R R => q' (h₁, p₂ x.2)) = fun x => q (h₁, p₂ x.2) :=
    funext fun _ => agree_read h (held_range ..) (reflectedAxis_range ..)
  unfold reflectionTerm
  dsimp only
  simp only [← show p₁ = reflectedAxis a.1 m (decide (0 ∈ S)) from rfl,
    ← show p₂ = reflectedAxis a.2 m (decide (1 ∈ S)) from rfl,
    ← show h₁ = held a.1 m from rfl, ← show h₂ = held a.2 m from rfl,
    e₀, e₁, e₂, e₃]

end SigmaModel.MovePotential
