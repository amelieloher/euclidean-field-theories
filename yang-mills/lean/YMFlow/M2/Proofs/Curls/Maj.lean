module

public import YMFlow.M2.Proofs.Curls.Homotopy
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# l.curls, one slot: majorants and weighted estimates (06:403, "by the maximum principle")

Each one-slot operator `T` has a majorant `TM` on `[0,∞]`-valued functions: `TM` is monotone and
`‖T w c‖ₑ ≤ TM ‖w‖ₑ c`. For a weight `d` of the base point which grows along boxes from the origin
(`Adm`), `Σ_c e^{ν' d(c)} TM g c ≤ C Σ_c e^{ν d(c)} g c` (`WB`): the restrictions and the wedge with
`ν' = ν`, the boundary with a factor `e^ν`, the division `D_α` with `ν' = ν/2`, as its kernel has
multiplicity `|z_α| ≤ d(z)`. This replaces the maximum principle of the paper (position space).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- `[0,∞]`-valued functions of a cube. -/
abbrev EC := Cell → ℝ≥0∞

/-- Majorant of the boundary. -/
def bdM (g : EC) : EC := fun c => ∑ β : Dir,
  if β ∈ c.2 then 0 else g (c.1 - unit β, insert β c.2) + g (c.1, insert β c.2)

/-- Majorant of `R a`. -/
def RM (a : Dir) (g : EC) : EC := fun c =>
  if c.1 a = 0 ∧ a ∉ c.2 then ∑' j : ℤ, g (Function.update c.1 a j, c.2) else 0

/-- The kernel of `D_α` on one line: `j` is beyond `m`, away from `0`. -/
def kk (m j : ℤ) : ℝ≥0∞ := if (0 ≤ m ∧ m < j) ∨ (m < 0 ∧ j ≤ m) then 1 else 0

/-- Majorant of `Dl α`. -/
def DlM (α : Dir) (g : EC) : EC := fun c => ∑' j : ℤ, kk (c.1 α) j * g (Function.update c.1 α j, c.2)

/-- Majorant of `Wd α`. -/
def WdM (α : Dir) (g : EC) : EC := fun c => if α ∈ c.2 then g (c.1, c.2.erase α) else 0

/-- Majorant of `Pk a`. -/
def PkM : ℕ → EC → EC
  | 0 => id
  | a + 1 => if h : a < 4 then RM ⟨a, h⟩ ∘ PkM a else PkM a

/-- Majorant of `Qh`. -/
def QhM (g : EC) : EC := fun c => ∑ α : Dir, WdM α (DlM α (PkM α.val g)) c

/-- `TM` is a majorant of `T`. -/
def Maj (T : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)) (TM : EC → EC) : Prop :=
  Monotone TM ∧ ∀ w c, ‖T w c‖ₑ ≤ TM (fun c => ‖w c‖ₑ) c

theorem Maj.comp {T T' : (Cell → ℝ) →ₗ[ℝ] (Cell → ℝ)} {TM TM' : EC → EC} (h : Maj T TM)
    (h' : Maj T' TM') : Maj (T ∘ₗ T') (TM ∘ TM') := by
  refine ⟨h.1.comp h'.1, fun w c => ?_⟩
  exact (h.2 _ c).trans (h.1 (fun c' => h'.2 w c') c)

theorem enorm_sgn_mul (β : Dir) (T : Finset Dir) (a : ℝ) : ‖sgn β T * a‖ₑ = ‖a‖ₑ := by
  rcases neg_one_pow_eq_or ℝ (T.filter (· < β)).card with hs | hs
  · rw [sgn, hs, one_mul]
  · rw [sgn, hs, neg_one_mul, enorm_neg]

theorem maj_bd : Maj bd bdM := by
  refine ⟨fun g g' h c => Finset.sum_le_sum fun β _ => ?_, fun w c => ?_⟩
  · split_ifs
    · exact le_rfl
    · exact add_le_add (h _) (h _)
  · rw [bd_apply]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [bdβ_apply]
    split_ifs
    · simp
    · rw [enorm_sgn_mul]; exact enorm_sub_le

theorem maj_R (a : Dir) : Maj (R a) (RM a) := by
  refine ⟨fun g g' h c => ?_, fun w c => ?_⟩
  · simp only [RM]; split_ifs
    · exact ENNReal.tsum_le_tsum fun j => h _
    · exact le_rfl
  · rw [R_apply]; simp only [RM]; split_ifs
    · exact enorm_lsum_le _
    · simp

theorem enorm_hl_le (a : ℤ) (f : ℤ → ℝ) : ‖hl a f‖ₑ ≤ ∑' j, kk a j * ‖f j‖ₑ := by
  unfold hl kk
  split_ifs with ha
  · refine (enorm_lsum_le _).trans (le_of_eq (tsum_congr fun j => ?_))
    by_cases hj : a < j
    · simp [hj, ha]
    · simp [hj, ha]
  · rw [enorm_neg]
    refine (enorm_lsum_le _).trans (le_of_eq (tsum_congr fun j => ?_))
    by_cases hj : j ≤ a
    · simp [hj, ha]
    · simp [hj, ha]

theorem maj_Dl (α : Dir) : Maj (Dl α) (DlM α) := by
  refine ⟨fun g g' h c => ENNReal.tsum_le_tsum fun j => mul_le_mul_right (h _) _, fun w c => ?_⟩
  rw [Dl_apply]
  exact enorm_hl_le _ _

theorem maj_Wd (α : Dir) : Maj (Wd α) (WdM α) := by
  refine ⟨fun g g' h c => ?_, fun w c => ?_⟩
  · simp only [WdM]; split_ifs
    · exact h _
    · exact le_rfl
  · rw [Wd_apply]; simp only [WdM]; split_ifs
    · rw [enorm_sgn_mul]
    · simp

theorem maj_Pk : ∀ a, Maj (Pk a) (PkM a)
  | 0 => ⟨monotone_id, fun _ _ => le_rfl⟩
  | a + 1 => by
    have e1 : Pk (a + 1) = if h : a < 4 then R ⟨a, h⟩ ∘ₗ Pk a else Pk a := rfl
    have e2 : PkM (a + 1) = if h : a < 4 then RM ⟨a, h⟩ ∘ PkM a else PkM a := rfl
    rw [e1, e2]
    split_ifs
    · exact (maj_R _).comp (maj_Pk a)
    · exact maj_Pk a

theorem maj_Qh : Maj Qh QhM := by
  have h : ∀ α : Dir, Maj (Wd α ∘ₗ Dl α ∘ₗ Pk α.val) (WdM α ∘ DlM α ∘ PkM α.val) :=
    fun α => (maj_Wd α).comp ((maj_Dl α).comp (maj_Pk α.val))
  refine ⟨fun g g' hg c => Finset.sum_le_sum fun α _ => (h α).1 hg c, fun w c => ?_⟩
  rw [Qh_apply]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (h α).2 w c)

/-! ## Weights -/

/-- `x` lies in the box spanned by the origin and `z`. -/
def InBox (x z : Pt ℤ) : Prop := ∀ i, (0 ≤ x i ∧ x i ≤ z i) ∨ (z i ≤ x i ∧ x i ≤ 0)

/-- An admissible weight of the base point. -/
structure Adm (d : Pt ℤ → ℕ) : Prop where
  box : ∀ x z, InBox x z → d x ≤ d z
  coord : ∀ z a, (z a).natAbs ≤ d z
  step : ∀ x β, d x ≤ d (x - unit β) + 1

/-- The weight `e^{ν d(x)}` of a cube. -/
def ew (ν : ℝ) (d : Pt ℤ → ℕ) (c : Cell) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ν * d c.1))

/-- The weighted estimate of a majorant. -/
def WB (TM : EC → EC) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ ν' : ℝ, 0 < ν' ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ d, Adm d → ∀ g : EC,
    ∑' c, ew ν' d c * TM g c ≤ C * ∑' c, ew ν d c * g c

theorem ew_mono {ν₁ ν₂ : ℝ} (h : ν₁ ≤ ν₂) (d : Pt ℤ → ℕ) (c : Cell) : ew ν₁ d c ≤ ew ν₂ d c :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem ew_le_of_le {ν : ℝ} (hν : 0 ≤ ν) {d : Pt ℤ → ℕ} {c c' : Cell} (h : d c.1 ≤ d c'.1) :
    ew ν d c ≤ ew ν d c' :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hν))

theorem WB.comp {TM TM' : EC → EC} (h : WB TM) (h' : WB TM') : WB (TM ∘ TM') := by
  intro ν hν
  obtain ⟨ν₁, hν₁, C₁, hC₁, h₁⟩ := h' ν hν
  obtain ⟨ν₂, hν₂, C₂, hC₂, h₂⟩ := h ν₁ hν₁
  refine ⟨ν₂, hν₂, C₂ * C₁, ENNReal.mul_ne_top hC₂ hC₁, fun d hd g => ?_⟩
  refine (h₂ d hd _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (h₁ d hd g) _

theorem WB.add {TM TM' : EC → EC} (h : WB TM) (h' : WB TM') : WB (fun g c => TM g c + TM' g c) := by
  intro ν hν
  obtain ⟨ν₁, hν₁, C₁, hC₁, h₁⟩ := h ν hν
  obtain ⟨ν₂, hν₂, C₂, hC₂, h₂⟩ := h' ν hν
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, C₁ + C₂, ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩, fun d hd g => ?_⟩
  calc ∑' c, ew (min ν₁ ν₂) d c * (TM g c + TM' g c)
      ≤ ∑' c, (ew ν₁ d c * TM g c + ew ν₂ d c * TM' g c) := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        rw [mul_add]
        exact add_le_add (mul_le_mul_left (ew_mono (min_le_left _ _) d c) _)
          (mul_le_mul_left (ew_mono (min_le_right _ _) d c) _)
    _ = ∑' c, ew ν₁ d c * TM g c + ∑' c, ew ν₂ d c * TM' g c := ENNReal.tsum_add
    _ ≤ C₁ * ∑' c, ew ν d c * g c + C₂ * ∑' c, ew ν d c * g c := add_le_add (h₁ d hd g) (h₂ d hd g)
    _ = (C₁ + C₂) * ∑' c, ew ν d c * g c := by rw [add_mul]

theorem WB.zero : WB (fun _ _ => 0) := fun ν hν =>
  ⟨ν, hν, 0, ENNReal.zero_ne_top, fun d _ g => by simp⟩

theorem WB.id : WB id := fun ν hν => ⟨ν, hν, 1, ENNReal.one_ne_top, fun d _ g => by simp⟩

theorem WB.finsum {ι : Type} (s : Finset ι) {T : ι → EC → EC} (h : ∀ i, WB (T i)) :
    WB (fun g c => ∑ i ∈ s, T i g c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WB.zero
  | insert a s ha ih =>
    have := (h a).add ih
    simpa [Finset.sum_insert ha] using this

theorem inBox_update (x : Pt ℤ) (a : Dir) {m j : ℤ} (h : (0 ≤ m ∧ m ≤ j) ∨ (j ≤ m ∧ m ≤ 0)) :
    InBox (Function.update x a m) (Function.update x a j) := by
  intro i
  by_cases hi : i = a
  · subst hi; simpa using h
  · simp only [Function.update_of_ne hi]
    rcases le_total 0 (x i) with h0 | h0
    · exact Or.inl ⟨h0, le_rfl⟩
    · exact Or.inr ⟨le_rfl, h0⟩

theorem tsum_cell_comm (F : Pt ℤ → Finset Dir → ℝ≥0∞) :
    ∑' c : Cell, F c.1 c.2 = ∑' S : Finset Dir, ∑' x : Pt ℤ, F x S := by
  rw [tsum_cell, ENNReal.tsum_comm]

theorem WB_RM (a : Dir) : WB (RM a) := by
  intro ν hν
  refine ⟨ν, hν, 1, ENNReal.one_ne_top, fun d hd g => ?_⟩
  rw [one_mul, tsum_cell_comm (fun x S => ew ν d (x, S) * RM a g (x, S)),
    tsum_cell_comm (fun x S => ew ν d (x, S) * g (x, S))]
  refine ENNReal.tsum_le_tsum fun S => ?_
  rw [← tsum_upd_enn a 0 (fun x => ew ν d (x, S) * g (x, S))]
  refine ENNReal.tsum_le_tsum fun x => ?_
  simp only [RM]
  by_cases hx : x a = 0
  · rw [if_pos hx]
    split_ifs
    · rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => mul_le_mul_left ?_ _
      refine ew_le_of_le hν.le (hd.box _ _ ?_)
      have := inBox_update x a (m := 0) (j := j) (by omega)
      rwa [← hx, Function.update_eq_self] at this
    · simp
  · simp [hx]

theorem WB_WdM (α : Dir) : WB (WdM α) := by
  intro ν hν
  refine ⟨ν, hν, 1, ENNReal.one_ne_top, fun d hd g => ?_⟩
  rw [one_mul, tsum_cell, tsum_cell]
  refine ENNReal.tsum_le_tsum fun x => ?_
  simp only [WdM]
  have := tsum_ite_comp_le (fun S : Finset Dir => α ∈ S) (fun S => S.erase α)
    (fun S S' hS hS' h => by rw [← Finset.insert_erase hS, ← Finset.insert_erase hS', h])
    (fun S => ew ν d (x, S) * g (x, S))
  refine le_trans (le_of_eq ?_) this
  refine tsum_congr fun S => ?_
  split_ifs <;> simp [ew]

theorem WB_bdM : WB bdM := by
  intro ν hν
  refine ⟨ν, hν, 4 * (ENNReal.ofReal (Real.exp ν) + 1), by finiteness, fun d hd g => ?_⟩
  have hstep : ∀ β : Dir, ∑' c : Cell, ew ν d c *
      (if β ∈ c.2 then 0 else g (c.1 - unit β, insert β c.2) + g (c.1, insert β c.2)) ≤
      (ENNReal.ofReal (Real.exp ν) + 1) * ∑' c, ew ν d c * g c := by
    intro β
    have hinj : ∀ (y : Pt ℤ), ∀ a b : Cell, β ∉ a.2 → β ∉ b.2 →
        (a.1 + y, insert β a.2) = (b.1 + y, insert β b.2) → a = b := by
      intro y a b ha hb h
      simp only [Prod.mk.injEq, add_left_inj] at h
      refine Prod.ext h.1 ?_
      rw [← Finset.erase_insert ha, ← Finset.erase_insert hb, h.2]
    have h1 := tsum_ite_comp_le (fun c : Cell => β ∉ c.2) (fun c => (c.1 + -unit β, insert β c.2))
      (hinj (-unit β)) (fun c => ew ν d c * g c)
    have h2 := tsum_ite_comp_le (fun c : Cell => β ∉ c.2) (fun c => (c.1 + 0, insert β c.2))
      (hinj 0) (fun c => ew ν d c * g c)
    have hpt : ∀ c : Cell, ew ν d c *
        (if β ∈ c.2 then 0 else g (c.1 - unit β, insert β c.2) + g (c.1, insert β c.2)) ≤
        ENNReal.ofReal (Real.exp ν) * (if β ∉ c.2 then ew ν d (c.1 + -unit β, insert β c.2) *
          g (c.1 + -unit β, insert β c.2) else 0) +
        (if β ∉ c.2 then ew ν d (c.1 + 0, insert β c.2) * g (c.1 + 0, insert β c.2) else 0) := by
      intro c
      by_cases h : β ∈ c.2
      · simp [h]
      · simp only [h, if_false, not_false_eq_true, if_true, add_zero, ← sub_eq_add_neg, mul_add]
        refine add_le_add ?_ (le_of_eq rfl)
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        simp only [ew]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := hd.step c.1 β
        have h' : (d c.1 : ℝ) ≤ d (c.1 - unit β) + 1 := by exact_mod_cast this
        nlinarith
    calc _ ≤ ∑' c : Cell, (ENNReal.ofReal (Real.exp ν) * (if β ∉ c.2 then
            ew ν d (c.1 + -unit β, insert β c.2) * g (c.1 + -unit β, insert β c.2) else 0) +
          (if β ∉ c.2 then ew ν d (c.1 + 0, insert β c.2) * g (c.1 + 0, insert β c.2) else 0)) :=
          ENNReal.tsum_le_tsum hpt
      _ = ENNReal.ofReal (Real.exp ν) * ∑' c : Cell, (if β ∉ c.2 then
            ew ν d (c.1 + -unit β, insert β c.2) * g (c.1 + -unit β, insert β c.2) else 0) +
          ∑' c : Cell, (if β ∉ c.2 then ew ν d (c.1 + 0, insert β c.2) *
            g (c.1 + 0, insert β c.2) else 0) := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (Real.exp ν) * ∑' c, ew ν d c * g c + ∑' c, ew ν d c * g c :=
          add_le_add (mul_le_mul_right h1 _) h2
      _ = (ENNReal.ofReal (Real.exp ν) + 1) * ∑' c, ew ν d c * g c := by ring
  calc ∑' c, ew ν d c * bdM g c
      = ∑' c, ∑ β : Dir, ew ν d c * (if β ∈ c.2 then 0 else
          g (c.1 - unit β, insert β c.2) + g (c.1, insert β c.2)) := by
        simp only [bdM, Finset.mul_sum]
    _ = ∑ β : Dir, ∑' c : Cell, ew ν d c * (if β ∈ c.2 then 0 else
          g (c.1 - unit β, insert β c.2) + g (c.1, insert β c.2)) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _β : Dir, (ENNReal.ofReal (Real.exp ν) + 1) * ∑' c, ew ν d c * g c :=
        Finset.sum_le_sum fun β _ => hstep β
    _ = 4 * (ENNReal.ofReal (Real.exp ν) + 1) * ∑' c, ew ν d c * g c := by
        simp [mul_assoc]

end YMFlow.M2.Proofs.Curls
