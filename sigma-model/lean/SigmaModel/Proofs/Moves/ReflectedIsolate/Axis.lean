module

public import SigmaModel.Statements.Moves.Reflection
public import Mathlib.Tactic.Ring

/-!
# Axis maps for CompactReflectedIsolate (P2:L1188–1207)

The two affine traversals are indexed by the original interval coordinate.
-/

@[expose] public section

namespace SigmaModel.ReflectedIsolate

open Compact

variable {R : ℕ}

/-- Offset of the start of an affine traversal in the doubled interval. -/
def copyOffset (m : ℕ) (right returning : Bool) : ℕ :=
  if returning then (if right then 2 * m else m) else (if right then 0 else m)

/-- The affine extension of a traversal, parametrized by the original interval offset. -/
def axisCopy (a : ZMod R) (m : ℕ) (shifted returning : Bool) (j : ZMod R) : ZMod R :=
  doubleStart a m shifted + (copyOffset m (returnRight a m) returning : ZMod R) +
    if returning then -j else j

theorem axisCopy_original (a : ZMod R) (m : ℕ) (j : ZMod R) :
    axisCopy a m false false j = a + j := by
  cases h : returnRight a m <;> simp [axisCopy, doubleStart, copyOffset, h]

theorem axisCopy_injective (a : ZMod R) (m : ℕ) (S I : Bool) :
    Function.Injective (axisCopy a m S I) := by
  intro x y h
  cases I <;> simp [axisCopy] at h <;> exact h

theorem axisCopy_nat (a : ZMod R) (m : ℕ) (S I : Bool) (j : ℕ) (hj : j ≤ m) :
    axisCopy a m S I (j : ZMod R) =
      doubleStart a m S +
        ((if I then copyOffset m (returnRight a m) I - j
          else copyOffset m (returnRight a m) I + j : ℕ) : ZMod R) := by
  cases I <;> cases h : returnRight a m <;>
    simp [axisCopy, copyOffset, h, Nat.cast_sub (by omega : j ≤ m),
      Nat.cast_sub (by omega : j ≤ 2 * m)] <;> ring

theorem reflectedAxis_copy (a : ZMod R) (m : ℕ) (hR : 2 * m < R)
    (S I : Bool) (j : ℕ) (hj : j ≤ m) :
    reflectedAxis a m S (axisCopy a m S I (j : ZMod R)) = a + (j : ZMod R) := by
  rw [axisCopy_nat _ _ _ _ _ hj]
  unfold reflectedAxis
  rw [add_sub_cancel_left]
  let k := if I then copyOffset m (returnRight a m) I - j
    else copyOffset m (returnRight a m) I + j
  have hk : k ≤ 2 * m := by
    cases I <;> cases h : returnRight a m <;> simp [k, copyOffset, h] <;> omega
  rw [ZMod.val_natCast_of_lt (show k < R by omega), ite_eq_right (by omega : ¬ 2*m < k)]
  have he : (if returnRight a m then min k (2*m-k) else m-min k (2*m-k)) = j := by
    cases I <;> cases h : returnRight a m <;> simp [k, copyOffset, h] <;> omega
  dsimp only
  rw [he]

/-- The unsigned offset of either half stays away from both its endpoints
whenever the input offset does. -/
theorem axisCopy_relative_val (a : ZMod R) (m : ℕ) (hR : 2*m < R)
    (S I : Bool) (j : ℕ) (hj : j ≤ m) :
    (axisCopy a m S I (j : ZMod R) - doubleStart a m S).val =
      if I then copyOffset m (returnRight a m) I - j
      else copyOffset m (returnRight a m) I + j := by
  rw [axisCopy_nat _ _ _ _ _ hj, add_sub_cancel_left, ZMod.val_natCast_of_lt]
  cases I <;> cases returnRight a m <;> simp [copyOffset] <;> omega

theorem axisCopy_separate (a : ZMod R) (m : ℕ) (hR : 2*m < R) (S : Bool)
    (I J : Bool) (hIJ : I ≠ J) (j k : ℕ) (hj : 0 < j ∧ j < m)
    (hk : 0 < k ∧ k < m) :
    axisCopy a m S I (j : ZMod R) ≠ axisCopy a m S J (k : ZMod R) := by
  intro he
  have h := congrArg (fun x : ZMod R => (x - doubleStart a m S).val) he
  rw [axisCopy_relative_val _ _ hR _ _ _ hj.2.le,
    axisCopy_relative_val _ _ hR _ _ _ hk.2.le] at h
  cases I <;> cases J <;> cases hr : returnRight a m <;>
    simp [copyOffset, hr] at hIJ h <;> omega

theorem axisCopy_exhaust [NeZero R] (a : ZMod R) (m : ℕ) (hR : m < R) (S : Bool)
    (x : ZMod R) (j : ℕ) (hj : 0 < j ∧ j < m)
    (he : reflectedAxis a m S x = a + (j : ZMod R)) :
    ∃ I : Bool, x = axisCopy a m S I (j : ZMod R) := by
  let k := (x - doubleStart a m S).val
  have hx : x = doubleStart a m S + (k : ZMod R) := by
    rw [show (k : ZMod R) = x - doubleStart a m S from ZMod.natCast_zmod_val _]
    ring
  have hcast {u v : ℕ} (hu : u < R) (hv : v < R)
      (h : (u : ZMod R) = (v : ZMod R)) : u = v := by
    simpa only [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] using
      congrArg ZMod.val h
  unfold reflectedAxis at he
  change (if 2*m < k then held a m else
    a + (↑(if returnRight a m then min k (2*m-k) else m-min k (2*m-k)) : ZMod R)) =
    a + (j : ZMod R) at he
  split at he
  · cases hr : returnRight a m
    · simp [held, hr] at he
      have := hcast hR (hj.2.trans hR) he
      omega
    · simp [held, hr] at he
      have := hcast (u := 0) (by omega) (hj.2.trans hR) (by simpa using he.symm)
      omega
  · rename_i hk
    have hh : (if returnRight a m then min k (2*m-k) else m-min k (2*m-k)) = j := by
      apply hcast (by cases returnRight a m <;> simp <;> omega) (hj.2.trans hR)
      exact add_left_cancel he
    cases hr : returnRight a m
    · simp [hr] at hh
      by_cases hkm : k ≤ m
      · refine ⟨true, ?_⟩
        rw [hx, axisCopy_nat _ _ _ _ _ hj.2.le]
        simp [copyOffset, hr, show k = m-j by omega]
      · refine ⟨false, ?_⟩
        rw [hx, axisCopy_nat _ _ _ _ _ hj.2.le]
        simp [copyOffset, hr, show k = m+j by omega]
    · simp [hr] at hh
      by_cases hkm : k ≤ m
      · refine ⟨false, ?_⟩
        rw [hx, axisCopy_nat _ _ _ _ _ hj.2.le]
        simp [copyOffset, hr, show k = j by omega]
      · refine ⟨true, ?_⟩
        rw [hx, axisCopy_nat _ _ _ _ _ hj.2.le]
        simp [copyOffset, hr, show k = 2*m-j by omega]

theorem axisCopy_margin [NeZero R] (a : ZMod R) (m s : ℕ) (hR : 100*m ≤ R)
    (S I : Bool) (hSI : S = true ∨ I = true) (j : ℕ)
    (hj : s+1 ≤ j ∧ j+s+2 ≤ m) :
    s+1 ≤ (axisCopy a m S I (j : ZMod R)).val ∧
      (axisCopy a m S I (j : ZMod R)).val+s+2 ≤ R := by
  cases S
  · have hi : I = true := by simpa using hSI
    subst I
    cases hr : returnRight a m
    · let b := a + (m : ZMod R)
      have hb : R ≤ b.val + m := by
        simpa [returnRight, b] using hr
      have hbr := ZMod.val_lt b
      have hab : a = b - (m : ZMod R) := by dsimp [b]; ring
      have ha : a.val = b.val - m := by
        rw [hab, ZMod.val_sub (by rw [ZMod.val_natCast_of_lt (by omega : m < R)]; omega),
          ZMod.val_natCast_of_lt (by omega : m < R)]
      have hx : axisCopy a m false true (j : ZMod R) = a - (j : ZMod R) := by
        simp [axisCopy, doubleStart, copyOffset, hr]
        ring
      rw [hx, ZMod.val_sub (by rw [ZMod.val_natCast_of_lt (by omega : j < R)]; omega),
        ZMod.val_natCast_of_lt (by omega : j < R)]
      omega
    · let b := a + (m : ZMod R)
      have hb : b.val+m < R := by simpa [returnRight, b] using hr
      have hx : axisCopy a m false true (j : ZMod R) = b + ((m-j : ℕ) : ZMod R) := by
        simp [axisCopy, doubleStart, copyOffset, hr, b, Nat.cast_sub (by omega : j ≤ m)]
        ring
      rw [hx, ZMod.val_add, ZMod.val_natCast_of_lt (by omega : m-j < R),
        Nat.mod_eq_of_lt (by omega : b.val+(m-j) < R)]
      omega
  · rw [axisCopy_nat _ _ _ _ _ (by omega : j ≤ m)]
    cases I <;> cases hr : returnRight a m <;>
      simp only [doubleStart, copyOffset, hr, Bool.false_eq_true, ite_false, ite_true,
        ← Nat.cast_add] <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega

/-- Adjacent output sites pull back to equal or adjacent input sites. -/
theorem reflectedAxis_step [NeZero R] (a : ZMod R) (m : ℕ) (hR : 2*m+1 < R)
    (S : Bool) (x : ZMod R) :
    reflectedAxis a m S (x+1) = reflectedAxis a m S x ∨
    reflectedAxis a m S (x+1) = reflectedAxis a m S x + 1 ∨
    reflectedAxis a m S (x+1) + 1 = reflectedAxis a m S x := by
  let k := (x-doubleStart a m S).val
  let f (r : ℕ) := if 2*m < r then (if returnRight a m then 0 else m)
    else if returnRight a m then min r (2*m-r) else m-min r (2*m-r)
  have hf (y : ZMod R) :
      reflectedAxis a m S y = a + (f (y-doubleStart a m S).val : ZMod R) := by
    dsimp only [reflectedAxis, held, f]
    by_cases h : 2*m < (y-doubleStart a m S).val <;>
      cases returnRight a m <;> simp [h]
  have hk : k < R := ZMod.val_lt _
  have hs : (x+1-doubleStart a m S).val = (k+1)%R := by
    rw [show x+1-doubleStart a m S = (x-doubleStart a m S)+1 by ring,
      ZMod.val_add, ZMod.val_one'' (by omega)]
  have hdiff : f ((k+1)%R) = f k ∨ f ((k+1)%R) = f k+1 ∨ f ((k+1)%R)+1 = f k := by
    by_cases h : k+1 < R
    · rw [Nat.mod_eq_of_lt h]
      cases hr : returnRight a m <;> simp only [f, hr, Bool.false_eq_true,
        ite_false, ite_true] <;> split <;> split <;> omega
    · have he : k+1 = R := by omega
      rw [he, Nat.mod_self]
      cases hr : returnRight a m <;> simp [f, hr, show 2*m < k by omega]
  rw [hf, hf, hs]
  rcases hdiff with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h, Nat.cast_add, Nat.cast_one]; ring))
  · have hh := congrArg (fun z : ℕ => (z : ZMod R)) h
    push_cast at hh
    exact Or.inr (Or.inr (by rw [add_assoc, hh]))

theorem axisCopy_distance (a : ZMod R) (m : ℕ) (S I : Bool) (x y : ZMod R) :
    (axisCopy a m S I x - axisCopy a m S I y).valMinAbs.natAbs =
      (x-y).valMinAbs.natAbs := by
  cases I
  · have he : axisCopy a m S false x - axisCopy a m S false y = x-y := by
      simp [axisCopy]
    rw [he]
  · have he : axisCopy a m S true x - axisCopy a m S true y = -(x-y) := by
      simp [axisCopy]; ring
    rw [he, ZMod.natAbs_valMinAbs_neg]

theorem axisCopy_near (a : ZMod R) (m d j : ℕ) (S I : Bool)
    (hj : d+1 ≤ j ∧ j+d+1 ≤ m) (x : ZMod R)
    (hx : (x-axisCopy a m S I (j : ZMod R)).valMinAbs.natAbs ≤ d) :
    ∃ k : ℕ, 0 < k ∧ k < m ∧ x = axisCopy a m S I (k : ZMod R) := by
  let z := (x-axisCopy a m S I (j : ZMod R)).valMinAbs
  let l : ℤ := (j : ℤ) + if I then -z else z
  have hz : z.natAbs ≤ d := hx
  have hlo : 0 < l := by cases I <;> simp [l] <;> omega
  have hhi : l < m := by cases I <;> simp [l] <;> omega
  refine ⟨l.toNat, by omega, by omega, ?_⟩
  have hl : (l.toNat : ℤ) = l := by omega
  have he : (z : ZMod R) = x-axisCopy a m S I (j : ZMod R) := ZMod.coe_valMinAbs _
  rw [← Int.cast_natCast, hl]
  cases I <;> simp [l, axisCopy] at he ⊢ <;> linear_combination -he

theorem axisCopy_val_affine [NeZero R] (a : ZMod R) (m : ℕ) (hR : 100*m ≤ R)
    (S I : Bool) (hSI : S = true ∨ I = true) (j : ℕ) (hj : j ≤ m) :
    ((axisCopy a m S I (j : ZMod R)).val : ℤ) =
      (axisCopy a m S I 0).val + if I then -(j : ℤ) else (j : ℤ) := by
  by_cases hm : m = 0
  · have : j = 0 := by omega
    subst j
    cases I <;> simp
  cases S
  · have hi : I = true := by simpa using hSI
    subst I
    cases hr : returnRight a m
    · let b := a + (m : ZMod R)
      have hb : R ≤ b.val + m := by simpa [returnRight, b] using hr
      have hbr := ZMod.val_lt b
      have hab : a = b - (m : ZMod R) := by dsimp [b]; ring
      have ha : a.val = b.val - m := by
        rw [hab, ZMod.val_sub (by rw [ZMod.val_natCast_of_lt (by omega : m < R)]; omega),
          ZMod.val_natCast_of_lt (by omega : m < R)]
      have hx (u : ZMod R) : axisCopy a m false true u = a - u := by
        simp [axisCopy, doubleStart, copyOffset, hr]; ring
      rw [hx, hx, sub_zero,
        ZMod.val_sub (by rw [ZMod.val_natCast_of_lt (by omega : j < R)]; omega),
        ZMod.val_natCast_of_lt (by omega : j < R)]
      simp only [ite_true]
      omega
    · let b := a + (m : ZMod R)
      have hb : b.val+m < R := by simpa [returnRight, b] using hr
      have hx (u : ℕ) (hu : u ≤ m) :
          axisCopy a m false true (u : ZMod R) = b + ((m-u : ℕ) : ZMod R) := by
        simp [axisCopy, doubleStart, copyOffset, hr, b, Nat.cast_sub hu]; ring
      rw [hx _ hj, ← Nat.cast_zero (R := ZMod R), hx _ (Nat.zero_le _)]
      rw [ZMod.val_add b ((m-j : ℕ) : ZMod R), ZMod.val_add b ((m-0 : ℕ) : ZMod R),
        ZMod.val_natCast_of_lt (by omega : m-j < R),
        ZMod.val_natCast_of_lt (by omega : m-0 < R),
        Nat.mod_eq_of_lt (by omega : b.val+(m-j) < R),
        Nat.mod_eq_of_lt (by omega : b.val+(m-0) < R)]
      simp only [ite_true]
      omega
  · rw [axisCopy_nat _ _ _ _ _ hj, ← Nat.cast_zero (R := ZMod R),
      axisCopy_nat _ _ _ _ _ (Nat.zero_le _)]
    cases I <;> cases hr : returnRight a m <;>
      simp only [doubleStart, copyOffset, hr, Bool.false_eq_true, ite_false, ite_true,
        ← Nat.cast_add] <;>
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] <;> omega

end SigmaModel.ReflectedIsolate
