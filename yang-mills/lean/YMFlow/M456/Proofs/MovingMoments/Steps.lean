module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.LatticeSym.XR1

/-!
# l.movingmoments: the plaquettes of the decomposition of `U^♮_e` (13:207-214)

For an internal link `(y, i)` of the cube `Y_R` of `ℤ⁴`, the plaquettes of `rootSteps` (S13Cube) have their
vertices in `Y_R`, their signs are `±1`, and there are at most `fuel` of them.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow

theorem inCube_iff {R : ℕ} {x : Pt ℤ} : InCube 0 R x ↔ ∀ k, |x k| ≤ (R : ℤ) := by
  simp [InCube]

/-- A plaquette in the plane `(i, i')` at `x` lies in `Y_R` if its four vertices do. -/
theorem plaqWithin_of {R : ℕ} (x : Pt ℤ) (i i' : Dir) (h : i < i')
    (hv : ∀ a b : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → InCube 0 R (x + a • unit i + b • unit i')) :
    PlaqWithin (InCube 0 R) ((x, ⟨(i, i'), h⟩) : Plaq ℤ) := by
  have h00 := hv 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := hv 1 0 (Or.inr rfl) (Or.inl rfl)
  have h01 := hv 0 1 (Or.inl rfl) (Or.inr rfl)
  have h11 := hv 1 1 (Or.inr rfl) (Or.inr rfl)
  simp only [zero_smul, add_zero, one_smul] at h00 h10 h01 h11
  have h11' : InCube 0 R (x + unit i' + unit i) := by rw [add_right_comm]; exact h11
  intro k
  fin_cases k
  · exact ⟨h00, h10⟩
  · exact ⟨h10, h11⟩
  · exact ⟨h01, h11'⟩
  · exact ⟨h00, h01⟩

theorem coord_pt (y : Pt ℤ) (i i' : Dir) (hii : i ≠ i') (a u : ℤ) (k : Dir) :
    ((y + a • unit i + u • unit i' : Pt ℤ)) k =
      y k + (if k = i then a else 0) + (if k = i' then u else 0) := by
  simp only [Pi.add_apply, Pi.smul_apply, YMFlow.Lib.Misc.unit_apply, smul_eq_mul]
  by_cases h1 : k = i
  · subst h1
    simp [hii]
  · by_cases h2 : k = i'
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- The points `y + a e_i + u e_{i'}`, `a ∈ {0,1}`, `u ∈ {0,s}`, lie in `Y_R` when the link `(y, i)` does and
`y_{i'} + s` lies between `0` and `y_{i'}`. -/
theorem cube_pt {R : ℕ} {y : Pt ℤ} {i i' : Dir} (hii : i ≠ i') (hb : InBox R (y, i)) {s : ℤ}
    (hsy : (s = -1 ∧ 0 < y i') ∨ (s = 1 ∧ y i' < 0)) (a u : ℤ) (ha : a = 0 ∨ a = 1)
    (hu : u = 0 ∨ u = s) : InCube 0 R (y + a • unit i + u • unit i') := by
  have hy : ∀ k, |y k| ≤ (R : ℤ) := inCube_iff.mp hb.1
  have hyi : |y i + 1| ≤ (R : ℤ) := by
    have := inCube_iff.mp hb.2 i
    simpa [Link.tgt, YMFlow.Lib.Misc.unit_apply] using this
  refine inCube_iff.mpr fun k => ?_
  rw [coord_pt y i i' hii]
  by_cases h1 : k = i
  · subst h1
    rw [if_pos rfl, if_neg hii, add_zero]
    rcases ha with rfl | rfl
    · simpa using hy k
    · exact hyi
  · rw [if_neg h1, add_zero]
    by_cases h2 : k = i'
    · subst h2
      rw [if_pos rfl]
      have := hy k
      rw [abs_le] at this ⊢
      rcases hsy with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hu with rfl | rfl <;> constructor <;> omega
    · rw [if_neg h2, add_zero]
      exact hy k

/-- One step of `rootSteps` keeps the link in `Y_R`. -/
theorem step_inBox {R : ℕ} {y : Pt ℤ} {i i' : Dir} (hii : i ≠ i') (hb : InBox R (y, i)) {s : ℤ}
    (hsy : (s = -1 ∧ 0 < y i') ∨ (s = 1 ∧ y i' < 0)) : InBox R (y + s • unit i', i) := by
  constructor
  · have := cube_pt hii hb hsy 0 s (Or.inl rfl) (Or.inr rfl)
    rwa [zero_smul, add_zero] at this
  · have := cube_pt hii hb hsy 1 s (Or.inr rfl) (Or.inr rfl)
    simp only [Link.tgt]
    rwa [one_smul, add_right_comm] at this

/-- The plaquettes of `rootSteps` lie in `Y_R` and the signs are `±1` (13:207-209). -/
theorem rootSteps_spec (R : ℕ) : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), InBox R (y, i) →
    ∀ s ∈ rootSteps f y i, PlaqWithin (InCube 0 R) s.1 ∧ (s.2 = 1 ∨ s.2 = -1)
  | 0, y, i, _ => by simp [rootSteps]
  | f + 1, y, i, hb => by
    intro s hs
    simp only [rootSteps] at hs
    split at hs
    · simp at hs
    · rename_i i' hfind
      have hp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hp
      have hii : i ≠ i' := ne_of_lt hp.1
      split_ifs at hs with h1 h2
      · have hsy : ((-1 : ℤ) = -1 ∧ 0 < y i') ∨ ((-1 : ℤ) = 1 ∧ y i' < 0) := Or.inl ⟨rfl, h2⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · refine ⟨plaqWithin_of _ i i' h1 fun a b ha hb' => ?_, Or.inr rfl⟩
          have := cube_pt hii hb hsy a (b - 1) ha (by rcases hb' with rfl | rfl <;> simp)
          convert this using 1
          rw [sub_smul, one_smul]
          abel
        · have hb2 := step_inBox hii hb hsy
          rw [neg_one_smul, ← sub_eq_add_neg] at hb2
          exact rootSteps_spec R f _ i hb2 s hs
      · have hneg : y i' < 0 := lt_of_le_of_ne (not_lt.mp h2) hp.2
        have hsy : ((1 : ℤ) = -1 ∧ 0 < y i') ∨ ((1 : ℤ) = 1 ∧ y i' < 0) := Or.inr ⟨rfl, hneg⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨plaqWithin_of _ i i' h1 fun a b ha hb' => cube_pt hii hb hsy a b ha
            (by rcases hb' with rfl | rfl <;> simp), Or.inl rfl⟩
        · have hb2 := step_inBox hii hb hsy
          rw [one_smul] at hb2
          exact rootSteps_spec R f _ i hb2 s hs
      · simp at hs

end YMFlow.M456.Proofs.MovingMoments
