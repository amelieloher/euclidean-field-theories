module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity

/-!
# Geometry of the two torus cuts

The row partition and the crossing bonds used in `ReflectionTorusSite` and
`ReflectionTorusBond` at L6599.
-/

public section

namespace SigmaModel.Bg.TorusReflectionProof

open ReflectionPositivity

variable {t w : ℕ}

theorem reflect_involutive (c : ZMod t) (k : ℕ) :
    Function.Involutive (torusReflect (w := w) c k) := by
  intro x
  ext <;> simp [torusReflect]

private theorem relativeRow_reflect (c : ZMod t) (k : ℕ) (x : Site t w) :
    (torusReflect c k x).1 - c = -(k : ZMod t) - (x.1 - c) := by
  simp only [torusReflect]
  ring

variable [NeZero t]

private theorem site_row (c : ZMod t) (x : Site t w) :
    ((torusReflect c 0 x).1 - c).val =
      if (x.1 - c).val = 0 then 0 else t - (x.1 - c).val := by
  rw [relativeRow_reflect]
  simp only [Nat.cast_zero, neg_zero, zero_sub, ZMod.neg_val, ZMod.val_eq_zero]

private theorem bond_row (c : ZMod t) (x : Site t w) :
    ((torusReflect c 1 x).1 - c).val = t - 1 - (x.1 - c).val := by
  have h : (-1 : ZMod t).val = t - 1 := by
    cases t with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ t => simpa only [Nat.add_sub_cancel] using ZMod.val_neg_one t
  have ha : (x.1 - c).val ≤ (-1 : ZMod t).val := by
    rw [h]
    have := ZMod.val_lt (x.1 - c)
    omega
  rw [relativeRow_reflect, Nat.cast_one, ZMod.val_sub ha, h]

private theorem row_succ (ht : 4 ≤ t) (c : ZMod t) (x : Site t w) :
    ((x + step t w 0).1 - c).val = ((x.1 - c).val + 1) % t := by
  have h : (x + step t w 0).1 - c = (x.1 - c) + 1 := by
    simp [step, add_sub_right_comm]
  rw [h, ZMod.val_add, ZMod.val_one'' (by omega)]

private theorem eq_of_relativeRow (c : ZMod t) {x y : Site t w}
    (h : (x.1 - c).val = (y.1 - c).val) (hy : x.2 = y.2) : x = y := by
  exact Prod.ext (sub_left_injective (ZMod.val_injective t h)) hy

theorem half_cover (he : Even t) (c : ZMod t) {k : ℕ} (hk : k ≤ 1)
    (x : Site t w) : x ∈ torusHalf t w c k ∨ torusReflect c k x ∈ torusHalf t w c k := by
  obtain ⟨m, hm⟩ := he
  have hx := ZMod.val_lt (x.1 - c)
  change (x.1 - c).val < t / 2 + (1 - k) ∨
    ((torusReflect c k x).1 - c).val < t / 2 + (1 - k)
  interval_cases k
  · rw [site_row]
    split <;> omega
  · rw [bond_row]
    omega

theorem fixed_iff_both (he : Even t) (c : ZMod t) {k : ℕ} (hk : k ≤ 1)
    (x : Site t w) :
    torusReflect c k x = x ↔ x ∈ torusHalf t w c k ∧
      torusReflect c k x ∈ torusHalf t w c k := by
  obtain ⟨m, hm⟩ := he
  have hx := ZMod.val_lt (x.1 - c)
  have hrow : torusReflect c k x = x ↔
      ((torusReflect c k x).1 - c).val = (x.1 - c).val :=
    ⟨fun h => by rw [h], fun h => eq_of_relativeRow c h rfl⟩
  rw [hrow]
  change _ ↔ (x.1 - c).val < t / 2 + (1 - k) ∧
    ((torusReflect c k x).1 - c).val < t / 2 + (1 - k)
  interval_cases k
  · rw [site_row]
    split <;> omega
  · rw [bond_row]
    omega

theorem crossing_reflect (ht : 4 ≤ t) (he : Even t) (c : ZMod t) {k : ℕ} (hk : k ≤ 1)
    (i : Fin 2) (x : Site t w)
    (hpos : ¬ (x ∈ torusHalf t w c k ∧ x + step t w i ∈ torusHalf t w c k))
    (hneg : ¬ (torusReflect c k x ∈ torusHalf t w c k ∧
      torusReflect c k (x + step t w i) ∈ torusHalf t w c k)) :
    x + step t w i = torusReflect c k x := by
  obtain ⟨m, hm⟩ := he
  have hx := ZMod.val_lt (x.1 - c)
  change ¬ ((x.1 - c).val < t / 2 + (1 - k) ∧
    ((x + step t w i).1 - c).val < t / 2 + (1 - k)) at hpos
  change ¬ (((torusReflect c k x).1 - c).val < t / 2 + (1 - k) ∧
    ((torusReflect c k (x + step t w i)).1 - c).val < t / 2 + (1 - k)) at hneg
  fin_cases i
  · change x + step t w 0 = torusReflect c k x
    change ¬ ((x.1 - c).val < t / 2 + (1 - k) ∧
      ((x + step t w 0).1 - c).val < t / 2 + (1 - k)) at hpos
    change ¬ (((torusReflect c k x).1 - c).val < t / 2 + (1 - k) ∧
      ((torusReflect c k (x + step t w 0)).1 - c).val < t / 2 + (1 - k)) at hneg
    have hs := row_succ ht c x
    have hy := ZMod.val_lt ((x + step t w 0).1 - c)
    have hwrap : ((x + step t w 0).1 - c).val = (x.1 - c).val + 1 ∨
        (((x + step t w 0).1 - c).val = 0 ∧ (x.1 - c).val + 1 = t) := by
      by_cases h : (x.1 - c).val + 1 < t
      · exact Or.inl (hs.trans (Nat.mod_eq_of_lt h))
      · have hh : (x.1 - c).val + 1 = t := by omega
        exact Or.inr ⟨by rw [hs, hh, Nat.mod_self], hh⟩
    interval_cases k
    · rw [site_row, site_row] at hneg
      rcases hwrap with hwrap | hwrap
      · split at hneg <;> split at hneg <;> omega
      · rw [ite_eq_left hwrap.1] at hneg
        split at hneg <;> omega
    · rw [bond_row, bond_row] at hneg
      refine eq_of_relativeRow c ?_ (by simp [step, torusReflect])
      rw [bond_row]
      rcases hwrap with hwrap | hwrap
      · omega
      · obtain ⟨hy0, hxlast⟩ := hwrap
        omega
  · change ¬ ((x.1 - c).val < t / 2 + (1 - k) ∧
      ((x + step t w 1).1 - c).val < t / 2 + (1 - k)) at hpos
    change ¬ (((torusReflect c k x).1 - c).val < t / 2 + (1 - k) ∧
      ((torusReflect c k (x + step t w 1)).1 - c).val < t / 2 + (1 - k)) at hneg
    have hx' : (x + step t w 1).1 = x.1 := by simp [step]
    have hr' : (torusReflect c k (x + step t w 1)).1 = (torusReflect c k x).1 := by
      simp [torusReflect, hx']
    rw [hx', and_self] at hpos
    rw [hr', and_self] at hneg
    exact ((half_cover ⟨m, hm⟩ c hk x).elim hpos hneg).elim

end SigmaModel.Bg.TorusReflectionProof
