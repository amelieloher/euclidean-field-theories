module

public import Phi44.Defs.S7.Torus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Bond reflections on an even periodic torus -/

public section

namespace Phi44.Proofs.Infrared

private theorem val_neg_one_sub {n : ℕ} [NeZero n] (x : ZMod n) :
    (-1 - x).val = n - 1 - x.val := by
  have hx := ZMod.val_lt x
  have hn : 0 < n := NeZero.pos n
  have hc : ((n - 1 - x.val : ℕ) : ZMod n) = -1 - x := by
    have hnat : n - 1 - x.val + (1 + x.val) = n := by omega
    have hcast := congrArg (fun a : ℕ => (a : ZMod n)) hnat
    push_cast at hcast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at hcast
    calc
      ((n - 1 - x.val : ℕ) : ZMod n) =
          ((n - 1 - x.val : ℕ) : ZMod n) + (1 + x) - (1 + x) := by abel
      _ = -1 - x := by rw [hcast]; abel
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

private theorem cyclic_half_flip {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n) :
    (-1 - x).val < n / 2 ↔ ¬ x.val < n / 2 := by
  rw [val_neg_one_sub]
  have hx := ZMod.val_lt x
  obtain ⟨m, hm⟩ := hn
  omega

private theorem cyclic_cross_eq {n : ℕ} [NeZero n] (hn : Even n) (x : ZMod n)
    (hx : ¬ (x.val < n / 2 ↔ (x + 1).val < n / 2)) :
    -1 - x = x + 1 := by
  have hn0 : 0 < n := NeZero.pos n
  have hxlt := ZMod.val_lt x
  have hnone : n ≠ 1 := by obtain ⟨m, hm⟩ := hn; omega
  have hval : (1 : ZMod n).val = 1 := ZMod.val_one'' hnone
  have hadd : (x + 1).val = (x.val + 1) % n := by rw [ZMod.val_add, hval]
  suffices he : (-1 - x).val = (x + 1).val by
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod n)) he
  rw [val_neg_one_sub, hadd]
  rw [hadd] at hx
  obtain ⟨m, hm⟩ := hn
  by_cases h : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hx ⊢
    omega
  · have he : x.val + 1 = n := by omega
    rw [he, Nat.mod_self]
    omega

variable {N : ℕ}

/-- A positive nearest-neighbour label. Both labels are kept at side two. -/
abbrev Bond (N : ℕ) := TorusSite N × Fin 4

@[expose] def Bond.gradient (v : TorusField N) (b : Bond N) : ℝ :=
  v (b.1 + unitSite b.2) - v b.1

/-- Reflection across the bond plane between levels a-1 and a. -/
@[expose] def reflectSite (i : Fin 4) (a : ZMod N) (x : TorusSite N) : TorusSite N :=
  Function.update x i (a + (-1 - (x i - a)))

/-- The consecutive half of the torus beginning at level a. -/
@[expose] def inPositiveHalf (i : Fin 4) (a : ZMod N) (x : TorusSite N) : Prop :=
  (x i - a).val < N / 2

instance (i : Fin 4) (a : ZMod N) (x : TorusSite N) :
    Decidable (inPositiveHalf i a x) := inferInstanceAs (Decidable (_ < _))

@[simp] theorem reflectSite_involutive (i : Fin 4) (a : ZMod N) (x : TorusSite N) :
    reflectSite i a (reflectSite i a x) = x := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [reflectSite, Function.update_self]
    abel
  · simp [reflectSite, Function.update_of_ne h]

theorem inPositiveHalf_reflectSite [NeZero N] (i : Fin 4) (a : ZMod N)
    (hi : Even N) (x : TorusSite N) :
    inPositiveHalf i a (reflectSite i a x) ↔ ¬ inPositiveHalf i a x := by
  simpa only [inPositiveHalf, reflectSite, Function.update_self, add_sub_cancel_left] using
    cyclic_half_flip hi (x i - a)

private theorem reflectSite_add_step_same (i : Fin 4) (a : ZMod N) (x : TorusSite N) :
    reflectSite i a (x + unitSite i) = reflectSite i a x - unitSite i := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [reflectSite, Function.update_self, Pi.add_apply, Pi.sub_apply,
      unitSite, Pi.single_eq_same]
    abel
  · simp [reflectSite, Function.update_of_ne h, unitSite, Pi.single_eq_of_ne h]

private theorem reflectSite_add_step_other (i j : Fin 4) (hij : i ≠ j)
    (a : ZMod N) (x : TorusSite N) :
    reflectSite i a (x + unitSite j) = reflectSite i a x + unitSite j := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [reflectSite, unitSite, Pi.single_eq_of_ne hij]
  · simp [reflectSite, Function.update_of_ne hk]

/-- The permutation of positive labels induced by reflection. A reflected
bond in axis i has its endpoints reversed. -/
@[expose] def reflectBond (i : Fin 4) (a : ZMod N) (b : Bond N) :
    Bond N :=
  (if b.2 = i then reflectSite i a (b.1 + unitSite b.2) else reflectSite i a b.1, b.2)

@[simp] theorem reflectBond_involutive (i : Fin 4) (a : ZMod N) (b : Bond N) :
    reflectBond i a (reflectBond i a b) = b := by
  obtain ⟨x, j⟩ := b
  by_cases h : j = i
  · subst j
    simp only [reflectBond, ite_true, reflectSite_add_step_same, sub_add_cancel,
      reflectSite_involutive]
  · simp [reflectBond, h]

/-- A crossing bond has endpoints interchanged by reflection, including either
of the period-two labels. -/
theorem reflectSite_eq_head_of_cross [NeZero N]
    (i : Fin 4) (a : ZMod N) (hi : Even N) (x : TorusSite N) (j : Fin 4)
    (hx : ¬ (inPositiveHalf i a x ↔ inPositiveHalf i a (x + unitSite j))) :
    j = i ∧ reflectSite i a x = x + unitSite j := by
  have hji : j = i := by
    by_contra h
    apply hx
    simp [inPositiveHalf, unitSite, Pi.single_eq_of_ne (Ne.symm h)]
  subst j
  refine ⟨rfl, ?_⟩
  have hc := cyclic_cross_eq hi (x i - a) (by
    simpa [inPositiveHalf, unitSite, add_right_comm (x i) 1 (-a), sub_eq_add_neg]
      using hx)
  ext k
  by_cases hk : k = i
  · subst k
    simp only [reflectSite, Function.update_self, Pi.add_apply, unitSite,
      Pi.single_eq_same]
    rw [hc]
    abel
  · simp [reflectSite, Function.update_of_ne hk, unitSite, Pi.single_eq_of_ne hk]

/-- A cut can be positioned through any given positive bond. -/
theorem exists_cross_cut [NeZero N] (x : TorusSite N) (i : Fin 4) (hi : Even N) :
    ∃ a : ZMod N, ¬ (inPositiveHalf i a x ↔ inPositiveHalf i a (x + unitSite i)) := by
  refine ⟨x i + 1, ?_⟩
  have hn : 0 < N := NeZero.pos _
  have hhalf : 0 < N / 2 := by obtain ⟨m, hm⟩ := hi; omega
  have hlast : (-1 : ZMod N).val = N - 1 := by
    simpa only [sub_zero, ZMod.val_zero, Nat.sub_zero] using val_neg_one_sub (0 : ZMod N)
  simp only [inPositiveHalf, Pi.add_apply, unitSite, Pi.single_eq_same,
    sub_self, ZMod.val_zero, hhalf, iff_true]
  rw [show x i - (x i + 1) = -1 by abel, hlast]
  omega

/-- The positive terminal endpoint of a physical bond. -/
abbrev bondHead (b : Bond N) : TorusSite N := b.1 + unitSite b.2

theorem reflectBond_endpoints (i : Fin 4) (a : ZMod N) (b : Bond N) :
    ((reflectBond i a b).1, bondHead (reflectBond i a b)) =
      if b.2 = i then (reflectSite i a (bondHead b), reflectSite i a b.1)
      else (reflectSite i a b.1, reflectSite i a (bondHead b)) := by
  obtain ⟨x, j⟩ := b
  by_cases h : j = i
  · subst j
    simp [reflectBond, bondHead, reflectSite_add_step_same]
  · simp [reflectBond, bondHead, h, reflectSite_add_step_other i j (Ne.symm h) a]

/-- Reflection reverses the orientation of exactly the labels in its own axis. -/
@[expose] def reflectSign (i : Fin 4) (b : Bond N) : ℝ :=
  if b.2 = i then -1 else 1

@[simp] theorem reflectSign_reflectBond (i : Fin 4) (a : ZMod N)
    (b : Bond N) : reflectSign i (reflectBond i a b) = reflectSign i b := rfl

theorem reflectSign_sq (i : Fin 4) (b : Bond N) :
    reflectSign i b ^ 2 = 1 := by
  unfold reflectSign
  split <;> norm_num

theorem reflectSign_ne_zero (i : Fin 4) (b : Bond N) : reflectSign i b ≠ 0 := by
  intro h
  have hs := reflectSign_sq i b
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact zero_ne_one hs

theorem gradient_reflectBond (i : Fin 4) (a : ZMod N) (v : TorusField N)
    (b : Bond N) :
    Bond.gradient v (reflectBond i a b) =
      reflectSign i b * Bond.gradient (v ∘ reflectSite i a) b := by
  have h := reflectBond_endpoints i a b
  change v (bondHead (reflectBond i a b)) - v (reflectBond i a b).1 =
    reflectSign i b * (v (reflectSite i a (bondHead b)) - v (reflectSite i a b.1))
  unfold reflectSign
  by_cases he : b.2 = i
  · rw [ite_eq_left he] at h ⊢
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    dsimp only at hf hs
    rw [hs, hf, neg_one_mul, neg_sub]
  · rw [ite_eq_right he] at h ⊢
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    dsimp only at hf hs
    rw [hs, hf, one_mul]

end Phi44.Proofs.Infrared
