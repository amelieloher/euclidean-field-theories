module

public import YMFlow.M2.Proofs.Curls.Maj

/-!
# l.curls, one slot: the weighted estimate of `D_α`, of `Pk` and of the homotopy

The kernel of `D_α` connects `x` to the points `x[α := j]` beyond `x` on its line (away from the
origin); a point `z` is reached from `|z_α| ≤ d(z)` points of the box below it, so
`Σ e^{ν d/2} DlM g ≤ (2/ν) Σ e^{ν d} g`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

theorem tsum_kk_le (j : ℤ) : ∑' m : ℤ, kk m j ≤ (j.natAbs : ℝ≥0∞) := by
  have h1 : ∀ m, kk m j = if m ∈ Finset.Ico (min j 0) (max j 0) then 1 else 0 := by
    intro m
    unfold kk
    simp only [Finset.mem_Ico]
    by_cases h : (0 ≤ m ∧ m < j) ∨ (m < 0 ∧ j ≤ m)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  simp only [h1]
  rw [tsum_eq_sum (s := Finset.Ico (min j 0) (max j 0)) (fun m hm => by rw [if_neg hm]),
    Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ico]
  exact_mod_cast le_of_eq (by omega)

theorem nat_mul_exp_le {ν : ℝ} (hν : 0 < ν) {t t' : ℕ} (h : t ≤ t') :
    (t : ℝ≥0∞) * ENNReal.ofReal (Real.exp (ν / 2 * t')) ≤
      ENNReal.ofReal (2 / ν) * ENNReal.ofReal (Real.exp (ν * t')) := by
  have ht : (t : ℝ) ≤ t' := by exact_mod_cast h
  have h1 : (t' : ℝ) ≤ 2 / ν * Real.exp (ν / 2 * t') := by
    have := Real.add_one_le_exp (ν / 2 * t')
    have h2 : ν / 2 * t' ≤ Real.exp (ν / 2 * t') := by linarith
    calc (t' : ℝ) = 2 / ν * (ν / 2 * t') := by field_simp
      _ ≤ 2 / ν * Real.exp (ν / 2 * t') := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h3 : Real.exp (ν * t') = Real.exp (ν / 2 * t') * Real.exp (ν / 2 * t') := by
    rw [← Real.exp_add]; ring_nf
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h3]
  have he := (Real.exp_pos (ν / 2 * t')).le
  nlinarith [mul_le_mul_of_nonneg_right (ht.trans h1) he]

theorem WB_DlM (α : Dir) : WB (DlM α) := by
  intro ν hν
  refine ⟨ν / 2, by positivity, ENNReal.ofReal (2 / ν), ENNReal.ofReal_ne_top, fun d hd g => ?_⟩
  rw [tsum_cell_comm (fun x S => ew (ν / 2) d (x, S) * DlM α g (x, S)),
    tsum_cell_comm (fun x S => ew ν d (x, S) * g (x, S)), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun S => ?_
  rw [← tsum_upd_enn α 0 (fun x => ew (ν / 2) d (x, S) * DlM α g (x, S)),
    ← tsum_upd_enn α 0 (fun x => ew ν d (x, S) * g (x, S)), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x α = 0
  · rw [if_pos hx, if_pos hx]
    set H : ℤ → ℝ≥0∞ := fun j => ew (ν / 2) d (Function.update x α j, S) * g (Function.update x α j, S)
    have hF : ∀ m, ew (ν / 2) d (Function.update x α m, S) * DlM α g (Function.update x α m, S) ≤
        ∑' j, kk m j * H j := by
      intro m
      simp only [DlM, Function.update_self, Function.update_idem, H]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hk : kk m j = 0
      · simp [hk]
      · have hk' : (0 ≤ m ∧ m < j) ∨ (m < 0 ∧ j ≤ m) := by
          by_contra hn; exact hk (by simp [kk, hn])
        have hb := inBox_update x α (m := m) (j := j) (by omega)
        have he := ew_le_of_le (ν := ν / 2) (by positivity) (d := d)
          (c := (Function.update x α m, S)) (c' := (Function.update x α j, S)) (hd.box _ _ hb)
        calc ew (ν / 2) d (Function.update x α m, S) * (kk m j * g (Function.update x α j, S))
            ≤ ew (ν / 2) d (Function.update x α j, S) * (kk m j * g (Function.update x α j, S)) :=
              mul_le_mul_left he _
          _ = kk m j * (ew (ν / 2) d (Function.update x α j, S) * g (Function.update x α j, S)) := by
              ring
    calc ∑' m, ew (ν / 2) d (Function.update x α m, S) * DlM α g (Function.update x α m, S)
        ≤ ∑' m, ∑' j, kk m j * H j := ENNReal.tsum_le_tsum hF
      _ = ∑' j, (∑' m, kk m j) * H j := by
          rw [ENNReal.tsum_comm]; exact tsum_congr fun j => ENNReal.tsum_mul_right
      _ ≤ ∑' j, ENNReal.ofReal (2 / ν) * (ew ν d (Function.update x α j, S) *
            g (Function.update x α j, S)) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          simp only [H]
          rw [← mul_assoc, ← mul_assoc]
          refine mul_le_mul_left ?_ _
          refine (mul_le_mul_left (tsum_kk_le j) _).trans ?_
          have hc := hd.coord (Function.update x α j) α
          rw [Function.update_self] at hc
          exact nat_mul_exp_le hν hc
      _ = ENNReal.ofReal (2 / ν) * ∑' j, ew ν d (Function.update x α j, S) *
            g (Function.update x α j, S) := ENNReal.tsum_mul_left
  · rw [if_neg hx, if_neg hx]; simp

theorem WB_PkM : ∀ a, WB (PkM a)
  | 0 => WB.id
  | a + 1 => by
    have e2 : PkM (a + 1) = if h : a < 4 then RM ⟨a, h⟩ ∘ PkM a else PkM a := rfl
    rw [e2]
    split_ifs
    · exact (WB_RM _).comp (WB_PkM a)
    · exact WB_PkM a

theorem WB_QhM : WB QhM := by
  have h : ∀ α : Dir, WB (WdM α ∘ DlM α ∘ PkM α.val) :=
    fun α => (WB_WdM α).comp ((WB_DlM α).comp (WB_PkM α.val))
  exact WB.finsum Finset.univ h

end YMFlow.M2.Proofs.Curls
