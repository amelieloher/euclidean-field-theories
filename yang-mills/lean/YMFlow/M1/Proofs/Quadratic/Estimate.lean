module

public import YMFlow.M1.Proofs.Quadratic.Expand
public import YMFlow.M1.Proofs.Quadratic.Real
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10

/-!
# Quadratic: the quartic estimate of the symbol

With `π = -α/2`, `α = Aten F 0 0 1 1`: `|π| ≤ 128 ‖F‖_(4)` and every entry of `F̂(k) - π K̂₀(k)` is at
most `200000 ‖F‖_(4) |k|⁴` (note:733: four derivatives of the Fourier series).
-/

public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

/-- The Maxwell coefficient. -/
def piOf (F : Kern) : ℝ := -(Aten F 0 0 1 1) / 2

theorem abs_dd_le (d : Dir → ℝ) (b c : Dir) : |d b * d c| ≤ (1 + dn d) ^ 4 := by
  have hb : |d b| ≤ dn d := Finset.single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ b)
  have hc : |d c| ≤ dn d := Finset.single_le_sum (f := fun a => |d a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ c)
  have := dn_nonneg d
  rw [abs_mul]
  calc |d b| * |d c| ≤ dn d * dn d := by gcongr
    _ ≤ (1 + dn d) ^ 4 := by nlinarith [sq_nonneg (dn d), sq_nonneg (1 + dn d), mul_nonneg this this]

theorem abs_piOf_le (hF : F.norm4 ≠ ⊤) : |piOf F| ≤ 128 * F.norm4.toReal := by
  have h := abs_mom_le (F := F) hF (g := fun j d => if j = 0 then d 1 * d 1 else 0) (C := 1)
    zero_le_one (fun j d => by
      split_ifs
      · simpa using abs_dd_le d 1 1
      · have := dn_nonneg d
        simp only [abs_zero]
        positivity) (0, 0)
  have e : Aten F 0 0 1 1 = mom F (0, 0) fun j d => if j = 0 then d 1 * d 1 else 0 := rfl
  unfold piOf
  rw [abs_div, abs_neg, e, abs_two]
  linarith

theorem abs_dot_pow_le (k d : Dir → ℝ) : |Lib.Misc.dot k d| ^ 4 ≤ (∑ a, |k a|) ^ 4 * (1 + dn d) ^ 4 := by
  have h1 := abs_dot_le k d
  have h2 := dn_nonneg d
  have h3 : (∑ a, |k a|) * dn d ≤ (∑ a, |k a|) * (1 + dn d) :=
    mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc |Lib.Misc.dot k d| ^ 4 ≤ ((∑ a, |k a|) * (1 + dn d)) ^ 4 := by gcongr; exact h1.trans h3
    _ = _ := by rw [mul_pow]

theorem adm_rem (k : Dir → ℝ) (i' : Dir) :
    ∀ j d, |(if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0 : ℝ)| ≤
      (3 * (∑ a, |k a|) ^ 4) * (1 + dn d) ^ 4 := by
  intro j d
  have hκ : 0 ≤ ∑ a, |k a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  split_ifs
  · have h1 := cos_rem (Lib.Misc.dot k d)
    have h2 := abs_dot_pow_le k d
    have h3 : Lib.Misc.dot k d ^ 4 = |Lib.Misc.dot k d| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
    calc _ ≤ 3 * Lib.Misc.dot k d ^ 4 := h1
      _ ≤ _ := by rw [h3]; nlinarith
  · simp only [abs_zero]
    have := dn_nonneg d
    positivity

theorem cos_mom (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv) (hV : F.VanishesOnGrad)
    (k : Dir → ℝ) (i i' : Dir) :
    |mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0) -
      piOf F * ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i')| ≤
      768 * (∑ a, |k a|) ^ 4 * F.norm4.toReal := by
  have hκ : 0 ≤ ∑ a, |k a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a1 : Adm fun j _ => if j = i' then (1 : ℝ) else 0 := adm_const _
  have a2 : Adm fun j d => if j = i' then Lib.Misc.dot k d ^ 2 else 0 :=
    adm_ite i' (by simpa using adm_dotpow k (fun _ => 1) 0 2 (by norm_num))
  have a3 : Adm fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0 :=
    ⟨3 * (∑ a, |k a|) ^ 4, by positivity, adm_rem k i'⟩
  have e : (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0) =
      fun j d => ((if j = i' then (1 : ℝ) else 0) + (-1 / 2) * (if j = i' then Lib.Misc.dot k d ^ 2 else 0)) +
        (if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0) := by
    funext j d; split_ifs <;> ring
  have m0 : mom F (0, i) (fun j _ => if j = i' then (1 : ℝ) else 0) = 0 :=
    mom_const_zero hV hF i _
  have m1 := mom_smul (F := F) (-1 / 2) (fun j d => if j = i' then Lib.Misc.dot k d ^ 2 else 0) (0, i)
  have m2 := Aten_Q (F := F) hF i i' k
  have m3 := Aten_formula hS hT hV hF i i' k
  rw [e, mom_add hF (a1.add (a2.smul (-1 / 2))) a3, mom_add hF a1 (a2.smul (-1 / 2)), m0, m1, ← m2, m3]
  have hR := abs_mom_le hF (g := fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0)
    (by positivity : 0 ≤ 3 * (∑ a, |k a|) ^ 4) (adm_rem k i') (0, i)
  have e2 : piOf F = -(Aten F 0 0 1 1) / 2 := rfl
  rw [e2]
  have : 0 + -1 / 2 * (Aten F 0 0 1 1 * ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i')) +
      mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0) -
      -(Aten F 0 0 1 1) / 2 * ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i') =
      mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) - (1 - Lib.Misc.dot k d ^ 2 / 2) else 0) := by
    ring
  show |(0 + -1 / 2 * _ + _) - _| ≤ _
  rw [this]
  refine hR.trans ?_
  nlinarith

theorem sum_abs_le (k : Dir → ℝ) : ∑ a, |k a| ≤ 4 * kEuc k := by
  calc ∑ a, |k a| ≤ ∑ _a : Dir, kEuc k := Finset.sum_le_sum fun a _ => Lib.Misc.abs_le_kEuc k a
    _ = 4 * kEuc k := by simp

theorem real0_diff (k : Dir → ℝ) (i i' : Dir) :
    |((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i') -
      ((if i = i' then ∑ a, sv k a ^ 2 else 0) - sv k i * sv k i')| ≤ 10 * kEuc k ^ 4 := by
  have h1 := svsv_sub_le k i i'
  have h2 : |∑ a, k a ^ 2 - ∑ a, sv k a ^ 2| ≤ 8 * kEuc k ^ 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |k a ^ 2 - sv k a ^ 2| ≤ ∑ _a : Dir, 2 * kEuc k ^ 4 := Finset.sum_le_sum fun a _ => by
          have := svsv_sub_le k a a
          rw [abs_sub_comm]
          simpa [sq] using this
      _ = 8 * kEuc k ^ 4 := by simp; ring
  have : 0 ≤ kEuc k ^ 4 := by positivity
  by_cases h : i = i'
  · simp only [h, if_true] at h1 h2 ⊢
    have e : ∑ a, k a ^ 2 - k i' * k i' - (∑ a, sv k a ^ 2 - sv k i' * sv k i') =
        (∑ a, k a ^ 2 - ∑ a, sv k a ^ 2) - (k i' * k i' - sv k i' * sv k i') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm (k i' * k i')] at *
    linarith
  · simp only [h, if_false]
    have e : 0 - k i * k i' - (0 - sv k i * sv k i') = -(k i * k i' - sv k i * sv k i') := by ring
    rw [e, abs_neg, abs_sub_comm]
    linarith

theorem symbolK_sub_entry (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv)
    (hV : F.VanishesOnGrad) (k : Dir → ℝ) (i i' : Dir) :
    ‖F.symbolK k i i' - ((piOf F : ℝ) : ℂ) * symbolK0 k i i'‖ ≤
      200000 * F.norm4.toReal * kEuc k ^ 4 := by
  rw [symbolK_entry hF hS hT, symbolK0_apply]
  set c := mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0)
  set p := ph ((k i - k i') / 2)
  set r0 : ℝ := ((if i = i' then ∑ a, sv k a ^ 2 else 0) - sv k i * sv k i')
  set r1 : ℝ := ((if i = i' then ∑ a, k a ^ 2 else 0) - k i * k i')
  have e : p * (c : ℂ) - ((piOf F : ℝ) : ℂ) * (p * (r0 : ℂ)) = p * ((c - piOf F * r0 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, norm_mul, norm_ph, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := cos_mom hF hS hT hV k i i'
  have h2 := real0_diff k i i'
  have h3 := abs_piOf_le hF
  have h4 := sum_abs_le k
  have hκ : 0 ≤ ∑ a, |k a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN : 0 ≤ F.norm4.toReal := ENNReal.toReal_nonneg
  have hk := Lib.Misc.kEuc_nonneg k
  have h5 : (∑ a, |k a|) ^ 4 ≤ (4 * kEuc k) ^ 4 := by gcongr
  have e2 : c - piOf F * r0 = (c - piOf F * r1) + piOf F * (r1 - r0) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h6 : |piOf F| * |r1 - r0| ≤ 128 * F.norm4.toReal * (10 * kEuc k ^ 4) := by
    gcongr
  have h7 : 768 * (∑ a, |k a|) ^ 4 * F.norm4.toReal ≤ 768 * (4 * kEuc k) ^ 4 * F.norm4.toReal := by
    gcongr
  have : 0 ≤ kEuc k ^ 4 := by positivity
  nlinarith [mul_nonneg hN this]

end YMFlow.M1.Quadratic
