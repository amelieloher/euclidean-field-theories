module

public import YMFlow.M2.Proofs.Curls.Claim
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc01

/-!
# l.curls, degree two: moments of one-slot chains

`M0 w S = Σ_y w(y,S)` and `M1 b w S = Σ_y y_b w(y,S)`. The first moment of a boundary is a moment of
order zero: `M1 a (bd g) T = [a ∉ T] sgn(a,T) M0 g (T ∪ a)`. Hence, for a closed chain `w` of positive
degree whose first moments vanish, the moments of order zero of `Qh w` vanish.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- The moment of order zero. -/
def M0 (w : Cell → ℝ) (S : Finset Dir) : ℝ := ∑' y : Pt ℤ, w (y, S)

/-- The first moment in the direction `b`. -/
def M1 (b : Dir) (w : Cell → ℝ) (S : Finset Dir) : ℝ := ∑' y : Pt ℤ, ((y b : ℤ) : ℝ) * w (y, S)

/-- Summable, with summable first moments. -/
def MSum (w : Cell → ℝ) : Prop :=
  Summable w ∧ ∀ (b : Dir) (S : Finset Dir), Summable fun y : Pt ℤ => ((y b : ℤ) : ℝ) * w (y, S)

theorem summable_slice {w : Cell → ℝ} (hw : Summable w) (S : Finset Dir) :
    Summable fun y : Pt ℤ => w (y, S) :=
  hw.comp_injective (i := fun y : Pt ℤ => ((y, S) : Cell)) fun x y h => by simpa using h

theorem tsum_shift_moment {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (I : Finset Dir) :
    ∑' y : Pt ℤ, ((y a : ℤ) : ℝ) * g (y - unit β, I) =
      ∑' y : Pt ℤ, ((y a : ℤ) : ℝ) * g (y, I) + if a = β then M0 g I else 0 := by
  rw [← (Equiv.addRight (unit β)).tsum_eq]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Pi.add_apply, Lib.Misc.unit_apply, Int.cast_add,
    add_mul]
  rw [Summable.tsum_add (hg.2 a I) ?_]
  · congr 1
    split_ifs with h
    · subst h; simp [M0]
    · simp
  · split_ifs with h
    · subst h; simpa using summable_slice hg.1 I
    · simp

theorem summable_moment_shift {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (I : Finset Dir) :
    Summable fun y : Pt ℤ => ((y a : ℤ) : ℝ) * g (y - unit β, I) := by
  have hf : Summable fun y : Pt ℤ => ((y a : ℤ) : ℝ) * g (y, I) +
      (((unit β : Pt ℤ) a : ℤ) : ℝ) * g (y, I) :=
    (hg.2 a I).add ((summable_slice hg.1 I).mul_left _)
  refine (Lib.Gaussian.summable_shift hf (unit β)).congr fun y => ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

theorem moment_bdβ_eq {g : Cell → ℝ} (a β : Dir) (T : Finset Dir) (h : β ∉ T) :
    (fun y : Pt ℤ => ((y a : ℤ) : ℝ) * bdβ β g (y, T)) = fun y =>
      sgn β T * (((y a : ℤ) : ℝ) * g (y - unit β, insert β T)) -
        sgn β T * (((y a : ℤ) : ℝ) * g (y, insert β T)) := by
  funext y
  simp only [bdβ_apply, if_neg h]
  ring

theorem summable_moment_bdβ {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (T : Finset Dir) :
    Summable fun y : Pt ℤ => ((y a : ℤ) : ℝ) * bdβ β g (y, T) := by
  by_cases h : β ∈ T
  · simp [bdβ_apply, h]
  · rw [moment_bdβ_eq a β T h]
    exact ((summable_moment_shift hg a β _).mul_left _).sub ((hg.2 a _).mul_left _)

theorem M1_bdβ {g : Cell → ℝ} (hg : MSum g) (a β : Dir) (T : Finset Dir) :
    ∑' y : Pt ℤ, ((y a : ℤ) : ℝ) * bdβ β g (y, T) =
      if β ∈ T then 0 else if a = β then sgn β T * M0 g (insert β T) else 0 := by
  by_cases h : β ∈ T
  · simp [bdβ_apply, h]
  · rw [moment_bdβ_eq a β T h, if_neg h,
      Summable.tsum_sub ((summable_moment_shift hg a β _).mul_left _) ((hg.2 a _).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_shift_moment hg]
    split_ifs <;> ring

/-- The first moment of a boundary. -/
theorem M1_bd {g : Cell → ℝ} (hg : MSum g) (a : Dir) (T : Finset Dir) :
    M1 a (bd g) T = if a ∈ T then 0 else sgn a T * M0 g (insert a T) := by
  unfold M1
  simp only [bd_apply, Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun β _ => summable_moment_bdβ hg a β T]
  simp only [M1_bdβ hg]
  by_cases ha : a ∈ T
  · rw [if_pos ha]
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with h1 h2
    · rfl
    · subst h2; exact absurd ha h1
    · rfl
  · rw [if_neg ha, Finset.sum_eq_single a]
    · simp [ha]
    · intro β _ hβ
      split_ifs with h1 h2
      · rfl
      · exact absurd h2.symm hβ
      · rfl
    · simp

/-- For a closed chain `w` of positive degree whose first moments vanish, the moments of order zero
of `Qh w` vanish. -/
theorem M0_Qh_eq_zero {w : Cell → ℝ} (hw : Summable w) (hc : bd w = 0) {d : ℕ} (hd : DegS w d)
    (hd1 : 1 ≤ d) (hQ : MSum (Qh w)) (hm : ∀ b T, M1 b w T = 0) (S : Finset Dir) : M0 (Qh w) S = 0 := by
  have hbQ : bd (Qh w) = w := by
    have h := homotopy hw
    rw [hc, map_zero, add_zero, Pk4_eq_zero_of_compZero (compZero_of_degS hd (by simp; omega)),
      sub_zero] at h
    exact h
  by_cases hS : S = ∅
  · subst hS
    unfold M0
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_contra h
    have := degS_Qh hd _ h
    simp at this
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hS
    have h := M1_bd hQ a (S.erase a)
    rw [hbQ, hm, if_neg (Finset.notMem_erase a S), Finset.insert_erase ha] at h
    have h2 := congrArg (fun r => sgn a (S.erase a) * r) h
    simp only [mul_zero, ← mul_assoc, sgn_mul_self, one_mul] at h2
    exact h2.symm

end YMFlow.M2.Proofs.Curls
