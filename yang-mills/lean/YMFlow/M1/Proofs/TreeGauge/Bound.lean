module

public import YMFlow.M1.Proofs.TreeGauge.Move
public import YMFlow.M1.Defs.Common
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc10

/-!
# TreeGauge: (e.treegauge), the bound `|loopHol| ≤ (Σ_{l>i}|z_l|) δ`

By induction on `n = Σ_{l>i}|z_l|`, moving the link towards the tree by one plaquette at a time.
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {R : Type} [CommRing R] {N : ℕ}

theorem plaqWithin_of (P : Pt R → Prop) (o : Pt R) (B : ℤ)
    (hP : ∀ w : Pt ℤ, (∀ a, |w a| ≤ B) → P (o + cst w)) (w0 : Pt ℤ) (i l : Dir) (hil : i < l)
    (h0 : ∀ a, |w0 a| ≤ B) (h1 : ∀ a, |(w0 + (unit i : Pt ℤ)) a| ≤ B)
    (h2 : ∀ a, |(w0 + (unit l : Pt ℤ)) a| ≤ B)
    (h3 : ∀ a, |(w0 + (unit i : Pt ℤ) + (unit l : Pt ℤ)) a| ≤ B) :
    PlaqWithin P (o + cst w0, ⟨(i, l), hil⟩) := by
  have e1 : o + cst w0 + unit i = o + cst (w0 + unit i) := by
    rw [cst_add, cst_unit, add_assoc]
  have e2 : o + cst w0 + unit l = o + cst (w0 + unit l) := by
    rw [cst_add, cst_unit, add_assoc]
  have e3 : o + cst (w0 + unit i) + unit l = o + cst (w0 + unit i + unit l) := by
    rw [cst_add (w0 + unit i), cst_unit, add_assoc]
  have e4 : o + cst (w0 + unit l) + unit i = o + cst (w0 + unit i + unit l) := by
    rw [add_right_comm w0, cst_add (w0 + unit l), cst_unit, add_assoc]
  intro k
  fin_cases k <;> simp [Plaq.links, Link.tgt, e1, e2, e3, e4]
  · exact ⟨hP _ h0, hP _ h1⟩
  · exact ⟨hP _ h1, hP _ h3⟩
  · exact ⟨hP _ h2, hP _ h3⟩
  · exact ⟨hP _ h0, hP _ h2⟩

/-- `Σ_{l>i} |z_l|`. -/
def tailSum (i : Dir) (z : Pt ℤ) : ℕ := ∑ l : Dir, if i < l then (z l).natAbs else 0

theorem tailSum_zero {i : Dir} {z : Pt ℤ} (h : tailSum i z = 0) : ∀ l, i < l → z l = 0 := by
  intro l hl
  have := (Finset.sum_eq_zero_iff.mp h) l (Finset.mem_univ l)
  simp only [hl, if_true] at this
  omega

theorem exists_last {i : Dir} {z : Pt ℤ} (h : tailSum i z ≠ 0) :
    ∃ l, i < l ∧ z l ≠ 0 ∧ ∀ m, l < m → z m = 0 := by
  by_contra hcon
  push Not at hcon
  have hne : (Finset.univ.filter fun l : Dir => i < l ∧ z l ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply h
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : i < l
    · have : z l = 0 := by
        by_contra hz
        exact hemp (Finset.mem_univ l) ⟨hl, hz⟩
      simp [hl, this]
    · simp [hl]
  set l := (Finset.univ.filter fun l : Dir => i < l ∧ z l ≠ 0).max' hne with hl
  have hmem := Finset.max'_mem _ hne
  rw [← hl, Finset.mem_filter] at hmem
  obtain ⟨m, hm, hm0⟩ := hcon l hmem.2.1 hmem.2.2
  have : m ≤ l := by
    rw [hl]
    exact Finset.le_max' _ m (by simp [lt_trans hmem.2.1 hm, hm0])
  exact absurd hm (not_lt.mpr this)

theorem tailSum_update (i l : Dir) (hil : i < l) (z : Pt ℤ) (v : ℤ) :
    tailSum i (Function.update z l v) + (z l).natAbs = tailSum i z + v.natAbs := by
  fin_cases i <;> fin_cases l <;> simp at hil <;>
    simp [tailSum, Fin.sum_univ_four, Function.update] <;> omega

theorem step_bound (h : Lib.Misc.SUAbs N) (U : Field R (SU N)) (o : Pt R) (z z' : Pt ℤ) (i : Dir) (δ : ℝ)
    (p : Plaq R) (hp : absSU (hol U p) ≤ δ) (q : SU N) (n : ℕ)
    (ih : absSU (loopHol U o z' i) ≤ n * δ) (s : SU N) (hs : absSU s ≤ absSU (hol U p))
    (hq : loopHol U o z i = q * s * q⁻¹ * loopHol U o z' i) :
    absSU (loopHol U o z i) ≤ (n + 1 : ℕ) * δ := by
  rw [hq]
  calc absSU (q * s * q⁻¹ * loopHol U o z' i)
      ≤ absSU (q * s * q⁻¹) + absSU (loopHol U o z' i) := h.sub _ _
    _ = absSU s + absSU (loopHol U o z' i) := by rw [h.conj]
    _ ≤ (n + 1 : ℕ) * δ := by push_cast; linarith

theorem loopHol_abs_le (h : Lib.Misc.SUAbs N) (P : Pt R → Prop) (o : Pt R) (B : ℤ)
    (hP : ∀ w : Pt ℤ, (∀ a, |w a| ≤ B) → P (o + cst w)) (U : Field R (SU N)) (δ : ℝ)
    (hU : ∀ p : Plaq R, PlaqWithin P p → absSU (hol U p) ≤ δ) (i : Dir) :
    ∀ (n : ℕ) (z : Pt ℤ), (∀ a, |z a| ≤ B) → (∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B) →
      tailSum i z = n → absSU (loopHol U o z i) ≤ n * δ := by
  intro n
  induction n with
  | zero =>
    intro z _ _ hn
    rw [loopHol_tree U o z i (tailSum_zero hn), h.one]
    simp
  | succ n ih =>
    intro z hz hz1 hn
    obtain ⟨l, hil, hzl, hzt⟩ := exists_last (i := i) (z := z) (by omega)
    have hli : l ≠ i := ne_of_gt hil
    rcases lt_or_gt_of_ne hzl with hneg | hpos
    · -- `z l < 0`
      obtain ⟨q, hq⟩ := loopHol_move_neg U o z i l hil hzt
      have hup := tailSum_update i l hil z (z l + 1)
      have hz' : ∀ a, |Function.update z l (z l + 1) a| ≤ B := by
        intro a
        have := hz a
        by_cases ha : a = l
        · subst ha
          simp only [Function.update_self]
          rw [abs_le] at this ⊢
          omega
        · simpa [ha] using this
      have hz1' : ∀ a, |(Function.update z l (z l + 1) + (unit i : Pt ℤ)) a| ≤ B := by
        intro a
        have := hz1 a
        by_cases ha : a = l
        · subst ha
          have h2 := hz a
          simp only [Pi.add_apply, Function.update_self, Lib.Misc.unit_apply, if_neg hli] at this ⊢
          rw [abs_le] at this h2 ⊢
          omega
        · simpa [ha] using this
      refine step_bound h U o z _ i δ _ ?_ q n (ih _ hz' hz1' (by omega)) (hol U _) le_rfl hq
      refine hU _ (plaqWithin_of P o B hP z i l hil hz hz1 ?_ ?_)
      · intro a
        have h2 := hz a
        have h3 := hz1 a
        by_cases ha : a = l
        · subst ha
          simp only [Pi.add_apply, Lib.Misc.unit_apply]
          rw [abs_le] at h2 ⊢
          omega
        · simp [Lib.Misc.unit_apply, ha]
          simpa using h2
      · intro a
        have h2 := hz a
        have h3 := hz1 a
        by_cases ha : a = l
        · subst ha
          simp only [Pi.add_apply, Lib.Misc.unit_apply, if_neg hli] at h3 ⊢
          rw [abs_le] at h2 h3 ⊢
          omega
        · simp only [Pi.add_apply, Lib.Misc.unit_apply, if_neg ha] at h3 ⊢
          simpa using h3
    · -- `z l > 0`
      obtain ⟨q, hq⟩ := loopHol_move_pos U o z i l hil hzt
      have hup := tailSum_update i l hil z (z l - 1)
      have hz' : ∀ a, |Function.update z l (z l - 1) a| ≤ B := by
        intro a
        have := hz a
        by_cases ha : a = l
        · subst ha
          simp only [Function.update_self]
          rw [abs_le] at this ⊢
          omega
        · simpa [ha] using this
      have hz1' : ∀ a, |(Function.update z l (z l - 1) + (unit i : Pt ℤ)) a| ≤ B := by
        intro a
        have := hz1 a
        by_cases ha : a = l
        · subst ha
          have h2 := hz a
          simp only [Pi.add_apply, Function.update_self, Lib.Misc.unit_apply, if_neg hli] at this ⊢
          rw [abs_le] at this h2 ⊢
          omega
        · simpa [ha] using this
      refine step_bound h U o z _ i δ
        (o + cst (Function.update z l (z l - 1)), ⟨(i, l), hil⟩) ?_ q n
        (ih _ hz' hz1' (by omega)) _ (by rw [h.inv]) hq
      refine hU _ (plaqWithin_of P o B hP _ i l hil hz' hz1' ?_ ?_)
      · intro a
        have h2 := hz a
        by_cases ha : a = l
        · subst ha
          simp only [Pi.add_apply, Function.update_self, Lib.Misc.unit_apply]
          rw [abs_le] at h2 ⊢
          omega
        · simp only [Pi.add_apply, Function.update_of_ne ha, Lib.Misc.unit_apply, if_neg ha]
          simpa using h2
      · intro a
        have h2 := hz a
        have h3 := hz1 a
        by_cases ha : a = l
        · subst ha
          simp only [Pi.add_apply, Function.update_self, Lib.Misc.unit_apply, if_neg hli] at h3 ⊢
          rw [abs_le] at h2 h3 ⊢
          omega
        · simp only [Pi.add_apply, Function.update_of_ne ha, Lib.Misc.unit_apply, if_neg ha] at h3 ⊢
          simpa using h3

theorem tailSum_le (i : Dir) (z : Pt ℤ) (B : ℕ) (hz : ∀ a, |z a| ≤ B) : tailSum i z ≤ 3 * B := by
  have h0 := abs_le.mp (hz 0)
  have h1 := abs_le.mp (hz 1)
  have h2 := abs_le.mp (hz 2)
  have h3 := abs_le.mp (hz 3)
  fin_cases i <;> simp [tailSum, Fin.sum_univ_four] <;> omega

/-- (e.treegauge) for a field and a set `P` of points: if `|U(p)| ≤ δ` for the plaquettes within `P`
then `|loopHol U o z i| ≤ 3Bδ` for `z`, `z + e_i` in the box of radius `B`. -/
theorem loopHol_abs_le_three (h : Lib.Misc.SUAbs N) (P : Pt R → Prop) (o : Pt R) (B : ℕ)
    (hP : ∀ w : Pt ℤ, (∀ a, |w a| ≤ B) → P (o + cst w)) (U : Field R (SU N)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hU : ∀ p : Plaq R, PlaqWithin P p → absSU (hol U p) ≤ δ) (i : Dir)
    (z : Pt ℤ) (hz : ∀ a, |z a| ≤ B) (hz1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B) :
    absSU (loopHol U o z i) ≤ 3 * B * δ := by
  refine (loopHol_abs_le h P o B hP U δ hU i _ z hz hz1 rfl).trans ?_
  have : (tailSum i z : ℝ) ≤ 3 * B := by exact_mod_cast tailSum_le i z B hz
  exact mul_le_mul_of_nonneg_right this hδ

end YMFlow.M1.TreeGauge
