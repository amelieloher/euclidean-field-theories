module

public import YMFlow.M2.Proofs.Curls.Single
public import Mathlib.Tactic.LinearCombination
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05

/-!
# l.curls, one slot: the homotopy identity (06:391-401)

`bd (Qh w) + Qh (bd w) = w - Pk 4 w` for summable `w`, with the paper's three steps: the restrictions
commute with the boundary; `bd ∘ (e_α ∧ D_α) + (e_α ∧ D_α) ∘ bd = 1 - R α`; the sum telescopes.
Also: supports and the degrees of `Pk`, `Qh`, `bd`, and `Pk 4 w (0,∅) = Σ_x w(x,∅)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

theorem update_sub_unit_self' (x : Pt ℤ) (a : Dir) (j : ℤ) :
    Function.update (x - unit a) a j = Function.update x a j := by
  funext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [Lib.Misc.unit_apply, hb]

/-! ## The restrictions commute with the boundary -/

theorem bdβ_R_ne {β a : Dir} (h : β ≠ a) (v : Cell → ℝ) (c : Cell) :
    bdβ β (R a v) c = if c.1 a = 0 ∧ a ∉ c.2 then
      lsum ℤ (fun j => bdβ β v (Function.update c.1 a j, c.2)) else 0 := by
  have ha : a ≠ β := Ne.symm h
  simp only [bdβ_apply, R_apply]
  by_cases hβ : β ∈ c.2
  · simp only [hβ, if_true, lsum_zero_fun, ite_self]
  · simp only [hβ, if_false, sub_unit_apply_ne ha, Finset.mem_insert, ha, false_or]
    by_cases hc : c.1 a = 0 ∧ a ∉ c.2
    · rw [if_pos hc, if_pos hc, if_pos hc, ← lsum_sub_fun, ← lsum_mul_fun]
      simp only [update_sub_unit ha]
    · rw [if_neg hc, if_neg hc, if_neg hc]; ring

theorem bdβ_R_self (a : Dir) (v : Cell → ℝ) (c : Cell) : bdβ a (R a v) c = 0 := by
  simp [bdβ_apply, R_apply]

theorem lsum_bdβ_line {v : Cell → ℝ} (hv : Summable v) (a : Dir) (c : Cell) :
    lsum ℤ (fun j => bdβ a v (Function.update c.1 a j, c.2)) = 0 := by
  simp only [bdβ_apply]
  by_cases ha : a ∈ c.2
  · simp [ha, lsum_zero_fun]
  · simp only [ha, if_false, update_sub_unit_self]
    rw [lsum_mul_fun, lsum_sub_fun]
    set f : ℤ → ℝ := fun j => v (Function.update c.1 a j, insert a c.2)
    have hf : Summable f := summable_line hv c.1 a _
    have hs : Summable fun j : ℤ => f (j - 1) := (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).2 hf
    change sgn a c.2 * (lsum ℤ (fun j => f (j - 1)) - lsum ℤ f) = 0
    rw [lsum_eq hs, lsum_eq hf]
    have : ∑' j, f (j - 1) = ∑' j, f j := (Equiv.subRight (1 : ℤ)).tsum_eq f
    rw [this, sub_self, mul_zero]

theorem bd_R {v : Cell → ℝ} (hv : Summable v) (a : Dir) : bd (R a v) = R a (bd v) := by
  funext c
  rw [bd_apply, R_apply]
  split_ifs with hc
  · rw [show (fun j => bd v (Function.update c.1 a j, c.2)) =
        fun j => ∑ β : Dir, bdβ β v (Function.update c.1 a j, c.2) from funext fun j => bd_apply _ _,
      lsum_sum_fun]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : β = a
    · subst h; rw [bdβ_R_self, lsum_bdβ_line hv]
    · rw [bdβ_R_ne h, if_pos hc]
  · refine Finset.sum_eq_zero fun β _ => ?_
    by_cases h : β = a
    · subst h; exact bdβ_R_self _ _ _
    · rw [bdβ_R_ne h, if_neg hc]

theorem Pk_succ_apply (a : ℕ) (w : Cell → ℝ) :
    Pk (a + 1) w = if h : a < 4 then R ⟨a, h⟩ (Pk a w) else Pk a w := by
  simp only [Pk]
  split_ifs <;> rfl

theorem bd_Pk {w : Cell → ℝ} (hw : Summable w) : ∀ a, bd (Pk a w) = Pk a (bd w)
  | 0 => rfl
  | a + 1 => by
    rw [Pk_succ_apply, Pk_succ_apply]
    split_ifs with h
    · rw [bd_R (summable_Pk hw a), bd_Pk hw a]
    · exact bd_Pk hw a

/-! ## `bd (e_α ∧ D_α) + (e_α ∧ D_α) bd = 1 - R α` -/

theorem Dl_bdβ {β α : Dir} (h : β ≠ α) (g : Cell → ℝ) : Dl α (bdβ β g) = bdβ β (Dl α g) := by
  have hα : α ≠ β := Ne.symm h
  funext c
  simp only [Dl_apply, bdβ_apply]
  by_cases hβ : β ∈ c.2
  · simp [hβ, hl_zero]
  · simp only [hβ, if_false, sub_unit_apply_ne hα, update_sub_unit hα]
    have := hl_linear (c.1 α) (fun j => g (Function.update c.1 α j - unit β, insert β c.2))
      (fun j => g (Function.update c.1 α j, insert β c.2)) (sgn β c.2) (-sgn β c.2)
    rw [show (fun j => sgn β c.2 * (g (Function.update c.1 α j - unit β, insert β c.2) -
        g (Function.update c.1 α j, insert β c.2))) = fun j => sgn β c.2 *
        g (Function.update c.1 α j - unit β, insert β c.2) +
        -sgn β c.2 * g (Function.update c.1 α j, insert β c.2) from funext fun j => by ring, this]
    ring

theorem sgn_swap {α β : Dir} (h : α ≠ β) {T : Finset Dir} (hα : α ∉ T) (hβ : β ∉ T) :
    sgn β (insert α T) * sgn α (insert β T) = -(sgn β T * sgn α T) := by
  rw [sgn_insert hα, sgn_insert hβ]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [if_pos hlt, if_neg (not_lt.2 hlt.le)]; ring
  · rw [if_neg (not_lt.2 hlt.le), if_pos hlt]; ring

theorem Wd_bdβ {β α : Dir} (h : β ≠ α) (g : Cell → ℝ) : Wd α (bdβ β g) + bdβ β (Wd α g) = 0 := by
  funext c
  simp only [Pi.add_apply, Pi.zero_apply, Wd_apply, bdβ_apply, Finset.mem_insert, Ne.symm h,
    false_or, Finset.mem_erase, h, ne_eq, not_false_eq_true, true_and]
  by_cases hα : α ∈ c.2
  · by_cases hβ : β ∈ c.2
    · simp [hα, hβ]
    · simp only [hα, hβ, if_true, if_false, Finset.erase_insert_of_ne h]
      have hT : c.2 = insert α (c.2.erase α) := (Finset.insert_erase hα).symm
      have hs := sgn_swap (Ne.symm h) (Finset.notMem_erase α c.2)
        (fun hm => hβ (Finset.mem_of_mem_erase hm))
      rw [← hT] at hs
      linear_combination (g (c.1 - unit β, insert β (c.2.erase α)) - g (c.1, insert β (c.2.erase α))) * hs
  · simp [hα]

theorem bdβ_Wd_Dl_self {v : Cell → ℝ} (hv : Summable v) (α : Dir) :
    bdβ α (Wd α (Dl α v)) + Wd α (Dl α (bdβ α v)) = v - R α v := by
  funext c
  obtain ⟨x, T⟩ := c
  simp only [Pi.add_apply, Pi.sub_apply, bdβ_apply, Wd_apply, Dl_apply, R_apply]
  set f : ℤ → ℝ := fun j => v (Function.update x α j, T)
  have hf : Summable f := summable_line hv x α T
  have hfx : f (x α) = v (x, T) := by simp [f]
  by_cases hα : α ∈ T
  · have hT' : α ∉ T.erase α := Finset.notMem_erase α T
    have hins : insert α (T.erase α) = T := Finset.insert_erase hα
    simp only [hα, if_true, hT', if_false, hins, update_sub_unit_self, Finset.mem_insert, true_or,
      not_true_eq_false, and_false, sub_zero, zero_add]
    rw [hl_smul, show (fun j => v (Function.update x α (j - 1), T) - v (Function.update x α j, T)) =
      fun j => f (j - 1) - f j from rfl, hl_diff hf, hfx, ← mul_assoc, sgn_mul_self, one_mul]
  · simp only [hα, if_false, Finset.mem_insert, true_or, if_true, Finset.erase_insert hα,
      add_zero, Lib.Misc.unit_apply_self, update_sub_unit_self', not_false_eq_true, and_true]
    rw [← mul_sub, ← mul_assoc, sgn_mul_self, one_mul]
    rw [show (fun j => v (Function.update x α j, T)) = f from rfl, hl_sub hf, hfx]
    by_cases hx : x α = 0
    · rw [if_pos hx, if_pos hx, lsum_eq hf]
    · rw [if_neg hx, if_neg hx]

theorem bd_Wd_Dl {v : Cell → ℝ} (hv : Summable v) (α : Dir) :
    bd (Wd α (Dl α v)) + Wd α (Dl α (bd v)) = v - R α v := by
  rw [bd_eq_sum, bd_eq_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
    Fintype.sum_eq_single α, bdβ_Wd_Dl_self hv]
  intro β hβ
  rw [Dl_bdβ hβ, add_comm, Wd_bdβ hβ]

/-! ## The homotopy identity -/

/-- **The homotopy identity** (06:391): `∂Q + Q∂ = 1 - u ↦ u^{(4)}`. -/
theorem homotopy {w : Cell → ℝ} (hw : Summable w) : bd (Qh w) + Qh (bd w) = w - Pk 4 w := by
  rw [Qh_eq_sum, Qh_eq_sum, map_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ α : Dir, bd (Wd α (Dl α (Pk α.val w))) + Wd α (Dl α (Pk α.val (bd w))) =
      Pk α.val w - Pk (α.val + 1) w := by
    intro α
    rw [← bd_Pk hw, bd_Wd_Dl (summable_Pk hw _), Pk_succ]
    rfl
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => Pk i w - Pk (i + 1) w) 4, Finset.sum_range_sub']
  rfl

/-! ## Supports and degrees -/

/-- The component `S` of `w` vanishes. -/
def CompZero (w : Cell → ℝ) (S : Finset Dir) : Prop := ∀ y, w (y, S) = 0

theorem compZero_R {w : Cell → ℝ} {S : Finset Dir} (h : CompZero w S) (a : Dir) : CompZero (R a w) S := by
  intro y
  rw [R_apply]
  split_ifs
  · simp only [show ∀ y, w (y, S) = 0 from h, lsum_zero_fun]
  · rfl

theorem compZero_Pk {w : Cell → ℝ} {S : Finset Dir} (h : CompZero w S) : ∀ a, CompZero (Pk a w) S
  | 0 => h
  | a + 1 => by
    rw [Pk_succ_apply]
    split_ifs
    · exact compZero_R (compZero_Pk h a) _
    · exact compZero_Pk h a

theorem compZero_Dl {w : Cell → ℝ} {S : Finset Dir} (h : CompZero w S) (α : Dir) :
    CompZero (Dl α w) S := by
  intro y
  rw [Dl_apply]
  simp only [show ∀ y, w (y, S) = 0 from h, hl_zero]

/-- `w` is supported on the cubes of degree `d`. -/
def DegS (w : Cell → ℝ) (d : ℕ) : Prop := ∀ c, w c ≠ 0 → c.2.card = d

theorem compZero_of_degS {w : Cell → ℝ} {d : ℕ} (h : DegS w d) {S : Finset Dir} (hS : S.card ≠ d) :
    CompZero w S := fun y => by_contra fun hy => hS (h (y, S) hy)

theorem degS_Qh {w : Cell → ℝ} {d : ℕ} (h : DegS w d) : DegS (Qh w) (d + 1) := by
  intro c hc
  by_contra hcard
  apply hc
  rw [Qh_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Wd_apply]
  split_ifs with hα
  · have h1 : (c.2.erase α).card ≠ d := by
      rw [Finset.card_erase_of_mem hα]
      have := Finset.card_pos.2 ⟨α, hα⟩
      omega
    rw [compZero_Dl (compZero_Pk (compZero_of_degS h h1) _) _ c.1, mul_zero]
  · rfl

theorem degS_bd {w : Cell → ℝ} {d : ℕ} (h : DegS w (d + 1)) : DegS (bd w) d := by
  intro c hc
  by_contra hcard
  apply hc
  rw [bd_apply]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [bdβ_apply]
  split_ifs with hβ
  · rfl
  · have h1 : (insert β c.2).card ≠ d + 1 := by
      rw [Finset.card_insert_of_notMem hβ]; omega
    rw [compZero_of_degS h h1, compZero_of_degS h h1, sub_self, mul_zero]

theorem bd_eq_zero_of_degS_zero {w : Cell → ℝ} (h : DegS w 0) : bd w = 0 := by
  funext c
  rw [bd_apply]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [bdβ_apply]
  split_ifs with hβ
  · rfl
  · have h1 : (insert β c.2).card ≠ 0 := by simp
    rw [compZero_of_degS h h1, compZero_of_degS h h1, sub_self, mul_zero]

theorem Pk_support {w : Cell → ℝ} : ∀ (a : ℕ) (c : Cell), Pk a w c ≠ 0 →
    ∀ b : Dir, b.val < a → c.1 b = 0 ∧ b ∉ c.2
  | 0, _, _, b, hb => absurd hb (Nat.not_lt_zero _)
  | a + 1, c, hc, b, hb => by
    rw [Pk_succ_apply] at hc
    split_ifs at hc with ha
    · rw [R_apply] at hc
      split_ifs at hc with h1
      · by_cases hba : b.val = a
        · have : b = ⟨a, ha⟩ := Fin.ext hba
          subst this
          exact h1
        · have hb' : b.val < a := by omega
          by_contra hne
          apply hc
          have : (fun j => Pk a w (Function.update c.1 ⟨a, ha⟩ j, c.2)) = fun _ => 0 := by
            funext j
            by_contra hj
            have h2 := Pk_support a _ hj b hb'
            have hbne : b ≠ ⟨a, ha⟩ := fun h => hba (congrArg Fin.val h)
            dsimp only at h2
            rw [Function.update_of_ne hbne] at h2
            exact hne h2
          rw [this, lsum_zero_fun]
      · exact absurd rfl hc
    · exact Pk_support a c hc b (by omega)

theorem Pk4_eq_zero_of_ne {w : Cell → ℝ} {c : Cell} (h : c ≠ (0, ∅)) : Pk 4 w c = 0 := by
  by_contra hc
  apply h
  have := Pk_support 4 c hc
  refine Prod.ext (funext fun b => (this b b.isLt).1) ?_
  ext b
  simp [(this b b.isLt).2]

theorem Pk4_eq_zero_of_compZero {w : Cell → ℝ} (h : CompZero w ∅) : Pk 4 w = 0 := by
  funext c
  by_cases hc : c = (0, ∅)
  · subst hc; exact compZero_Pk h 4 0
  · exact Pk4_eq_zero_of_ne hc

/-- Fubini: `Pk 4 w (0,∅) = Σ_x w(x,∅)`. -/
theorem Pk4_zero {w : Cell → ℝ} (hw : Summable w) : Pk 4 w (0, ∅) = ∑' x : Pt ℤ, w (x, ∅) := by
  have hstep : ∀ a, ∑' x : Pt ℤ, Pk a w (x, ∅) = ∑' x : Pt ℤ, w (x, ∅) := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Pk_succ_apply]
      split_ifs with ha
      · rw [← ih]
        have hs : Summable fun x : Pt ℤ => Pk a w (x, ∅) :=
          (summable_Pk hw a).comp_injective (i := fun x : Pt ℤ => ((x, ∅) : Cell))
            fun x y h => congrArg Prod.fst h
        rw [← tsum_upd_real (⟨a, ha⟩ : Dir) (0 : ℤ) hs]
        refine tsum_congr fun x => ?_
        rw [R_apply]
        by_cases hx : x ⟨a, ha⟩ = 0
        · rw [if_pos ⟨hx, Finset.notMem_empty _⟩, if_pos hx,
            lsum_eq (summable_line (summable_Pk hw a) x _ _)]
        · rw [if_neg (fun h => hx h.1), if_neg hx]
      · exact ih
  rw [← hstep 4, tsum_eq_single 0]
  intro x hx
  exact Pk4_eq_zero_of_ne (fun h => hx (congrArg Prod.fst h))

end YMFlow.M2.Proofs.Curls
