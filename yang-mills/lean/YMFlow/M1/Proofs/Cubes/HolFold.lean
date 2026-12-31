module

public import YMFlow.M1.Proofs.Cubes.PullP
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Torus.Torus01

/-!
# Cubes: the holonomy of the folded field `V^Π`

Around every plaquette `p`, the holonomy of `V^Π` is `1` (if `Π` collapses one of the two directions of
`p`), or it has the absolute value of the holonomy of `V` around a plaquette all of whose links are
internal to `Y₀` (then `Π` agrees on the vertices of `p` with a symmetry without permutation).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem pullP_collapse (hL : 2 ≤ (L : ℕ)) {P : Pt (Torus L) → Pt (Torus L)} {x : Pt (Torus L)}
    {α : Dir} (h : P (x + unit α) = P x) (V : Field (Torus L) (SU N)) : pullP P V (x, α) = 1 := by
  have n1 : ¬ P x = P x + unit α := fun h' => add_unit_ne hL _ α h'.symm
  simp only [pullP, h, n1, if_false]

theorem pullP_congr_pt {P : Pt (Torus L) → Pt (Torus L)} {y y' : Pt (Torus L)} {α : Dir}
    (h1 : P y = P y') (h2 : P (y + unit α) = P (y' + unit α)) (V : Field (Torus L) (SU N)) :
    pullP P V (y, α) = pullP P V (y', α) := by
  simp only [pullP, h1, h2]

theorem add_unit_apply_ne (x : Pt (Torus L)) {α γ : Dir} (h : γ ≠ α) :
    (x + unit α : Pt (Torus L)) γ = x γ := by
  simp [Lib.Misc.unit_apply_LinkRP, h]

theorem add_unit_apply_self (x : Pt (Torus L)) (α : Dir) :
    (x + unit α : Pt (Torus L)) α = x α + 1 := by
  simp [Lib.Misc.unit_apply_LinkRP]

/-- `Π` does not move along `α` at the point `y`, if it does not at `x` and `y α = x α`. -/
theorem foldPt_collapse {R : ℕ} {x y : Pt (Torus L)} {α : Dir} (hy : y α = x α)
    (h : fold R (x α + 1) = fold R (x α)) : foldPt R (y + unit α) = foldPt R y := by
  rw [foldPt_add_unit, hy, h]
  have : fold R (x α) = foldPt R y α := by simp [foldPt, hy]
  rw [this, Function.update_eq_self]

/-- The coordinates of `w` are those of `c`, or for `γ = i, j` possibly one more. -/
def Near (i j : Dir) (c w : Pt (Torus L)) : Prop :=
  ∀ γ, w γ = c γ ∨ (w γ = c γ + 1 ∧ (γ = i ∨ γ = j))

theorem near_self (i j : Dir) (c : Pt (Torus L)) : Near i j c c := fun _ => Or.inl rfl

theorem near_add {i j : Dir} {c w : Pt (Torus L)} (h : Near i j c w) {α : Dir} (hα : α = i ∨ α = j)
    (hw : w α = c α) : Near i j c (w + unit α) := by
  intro γ
  by_cases hγ : γ = α
  · subst hγ
    right
    rw [add_unit_apply_self, hw]
    exact ⟨rfl, hα⟩
  · rw [add_unit_apply_ne _ hγ]
    exact h γ

theorem inY0_of_fold {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) {w : Pt (Torus L)}
    (h : ∀ γ, ∃ z, w γ = fold R z) : InY0 R w := by
  intro γ
  obtain ⟨z, hz⟩ := h γ
  rw [hz]; exact val_fold_lt hR hRL z

section Nondeg

variable {R : ℕ} (x : Pt (Torus L)) (i j : Dir) (fi fj : Bool)

/-- The flips of the local symmetry. -/
def locFlip (γ : Dir) : Bool := if γ = i then fi else if γ = j then fj else false

/-- The symmetry without permutation which agrees with `Π` on the vertices of the plaquette
`(x, i, j)`. -/
def locSym (R : ℕ) : Sym (Torus L) :=
  ⟨1, locFlip i j fi fj, fun γ => foldPt R x γ - (if locFlip i j fi fj γ then -1 else 1) * x γ⟩

theorem locSym_apply (y : Pt (Torus L)) (γ : Dir) :
    (locSym x i j fi fj R).apply y γ =
      (if locFlip i j fi fj γ then -1 else 1) * (y γ - x γ) + foldPt R x γ := by
  simp only [Sym.apply, locSym, Sym.sgn, Lib.Torus.perm_one_symm]
  ring_nf

theorem locSym_agree (hij : i ≠ j)
    (hsi : fold R (x i + 1) = fold R (x i) + (if fi then -1 else 1))
    (hsj : fold R (x j + 1) = fold R (x j) + (if fj then -1 else 1))
    (y : Pt (Torus L)) (hy : Near i j x y) : (locSym x i j fi fj R).apply y = foldPt R y := by
  funext γ
  rw [locSym_apply]
  rcases hy γ with h | ⟨h, hγ⟩
  · simp only [foldPt, h, sub_self, mul_zero, zero_add]
  · simp only [foldPt, h, add_sub_cancel_left, mul_one]
    rcases hγ with rfl | rfl
    · simp only [locFlip, if_true]
      rw [hsi]; split_ifs <;> ring
    · simp only [locFlip, if_neg hij.symm, if_true]
      rw [hsj]; split_ifs <;> ring

end Nondeg

theorem hol_collapse_i (hL : 2 ≤ (L : ℕ)) {R : ℕ} (V : Field (Torus L) (SU N)) (x : Pt (Torus L))
    {i j : Dir} (hij : i < j) (hi : fold R (x i + 1) = fold R (x i)) :
    hol (pullP (foldPt R) V) (x, ⟨(i, j), hij⟩) = 1 := by
  have hne : i ≠ j := ne_of_lt hij
  have e1 : foldPt R (x + unit i) = foldPt R x := foldPt_collapse rfl hi
  have e2 : foldPt R (x + unit j + unit i) = foldPt R (x + unit j) :=
    foldPt_collapse (add_unit_apply_ne x hne) hi
  have v0 := pullP_collapse hL e1 V
  have v2 := pullP_collapse hL e2 V
  have e3 : foldPt R (x + unit i + unit j) = foldPt R (x + unit j) := by
    rw [show x + unit i + unit j = x + unit j + unit i by abel]; exact e2
  have v1 : pullP (foldPt R) V (x + unit i, j) = pullP (foldPt R) V (x, j) := pullP_congr_pt e1 e3 V
  simp only [hol, v0, v1, v2, one_mul, inv_one, mul_one, mul_inv_cancel]

theorem hol_collapse_j (hL : 2 ≤ (L : ℕ)) {R : ℕ} (V : Field (Torus L) (SU N)) (x : Pt (Torus L))
    {i j : Dir} (hij : i < j) (hj : fold R (x j + 1) = fold R (x j)) :
    hol (pullP (foldPt R) V) (x, ⟨(i, j), hij⟩) = 1 := by
  have hne : i ≠ j := ne_of_lt hij
  have e1 : foldPt R (x + unit j) = foldPt R x := foldPt_collapse rfl hj
  have e2 : foldPt R (x + unit i + unit j) = foldPt R (x + unit i) :=
    foldPt_collapse (add_unit_apply_ne x hne.symm) hj
  have v3 := pullP_collapse hL e1 V
  have v1 := pullP_collapse hL e2 V
  have e3 : foldPt R (x + unit j + unit i) = foldPt R (x + unit i) := by
    rw [show x + unit j + unit i = x + unit i + unit j by abel]; exact e2
  have v2 : pullP (foldPt R) V (x + unit j, i) = pullP (foldPt R) V (x, i) := pullP_congr_pt e1 e3 V
  simp only [hol, v3, v1, v2, mul_one, inv_one, mul_inv_cancel]

theorem fold_bool (R : ℕ) (z : Torus L) (f : Bool) (h : fold R (z + 1) = fold R z + (if f then -1 else 1)) :
    (∃ w, (if f then fold R z - 1 else fold R z) = fold R w) ∧
      ∃ w, (if f then fold R z - 1 else fold R z) + 1 = fold R w := by
  cases f
  · exact ⟨⟨z, rfl⟩, ⟨z + 1, by simpa using h.symm⟩⟩
  · refine ⟨⟨z + 1, ?_⟩, ⟨z, by simp⟩⟩
    simp only [if_true] at h ⊢
    rw [h]; ring

theorem hol_nondeg (hL : 3 ≤ (L : ℕ)) {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ))
    (V : Field (Torus L) (SU N)) (x : Pt (Torus L)) {i j : Dir} (hij : i < j) (fi fj : Bool)
    (hsi : fold R (x i + 1) = fold R (x i) + (if fi then -1 else 1))
    (hsj : fold R (x j + 1) = fold R (x j) + (if fj then -1 else 1)) :
    ∃ p' : Plaq (Torus L), (∀ l, InternalY0 R (p'.links l)) ∧
      absSU (hol (pullP (foldPt R) V) (x, ⟨(i, j), hij⟩)) = absSU (hol V p') := by
  have hne : i ≠ j := ne_of_lt hij
  set Θ := locSym x i j fi fj R with hΘdef
  have hΘ : Θ.perm = 1 := rfl
  have ag := locSym_agree (R := R) x i j fi fj hne hsi hsj
  have n0 := near_self i j x
  have ni : Near i j x (x + unit i) := near_add n0 (Or.inl rfl) rfl
  have nj : Near i j x (x + unit j) := near_add n0 (Or.inr rfl) rfl
  have nij : Near i j x (x + unit i + unit j) := near_add ni (Or.inr rfl) (add_unit_apply_ne x hne.symm)
  have nji : Near i j x (x + unit j + unit i) := near_add nj (Or.inl rfl) (add_unit_apply_ne x hne)
  have lk : ∀ (y : Pt (Torus L)) (α : Dir), Near i j x y → Near i j x (y + unit α) →
      pullP (foldPt R) V (y, α) = Θ.pull V (y, α) := by
    intro y α hy hy'
    rw [pull_eq_pullP hL hΘ]
    exact (pullP_congr (ag y hy) (ag (y + unit α) hy') V).symm
  have hh : hol (pullP (foldPt R) V) (x, ⟨(i, j), hij⟩) = hol (Θ.pull V) (x, ⟨(i, j), hij⟩) := by
    simp only [hol, lk x i n0 ni, lk (x + unit i) j ni nij, lk (x + unit j) i nj nji, lk x j n0 nj]
  refine ⟨Lib.Misc.qPlaq Θ (x, ⟨(i, j), hij⟩), ?_, by rw [hh, Lib.Misc.absSU_hol_pull hΘ]⟩
  have fli : Θ.flip i = fi := by simp [hΘdef, locSym, locFlip]
  have flj : Θ.flip j = fj := by simp [hΘdef, locSym, locFlip, hne.symm]
  set q := (Lib.Misc.qPlaq Θ (x, ⟨(i, j), hij⟩)).1 with hq
  have hx : Θ.apply x = foldPt R x := ag x n0
  have qv : ∀ γ, q γ = fold R (x γ) - (if fi then (unit i : Pt (Torus L)) γ else 0) -
      (if fj then (unit j : Pt (Torus L)) γ else 0) := by
    intro γ
    simp only [hq, Lib.Misc.qPlaq, fli, flj, hx]
    cases fi <;> cases fj <;> simp [foldPt]
  have hfold : ∀ γ, (∃ z, q γ = fold R z) ∧ ((γ = i ∨ γ = j) → ∃ z, q γ + 1 = fold R z) := by
    intro γ
    rw [qv γ]
    by_cases hγi : γ = i
    · subst hγi
      have h1 : (unit j : Pt (Torus L)) γ = 0 := by simp [Lib.Misc.unit_apply_LinkRP, hne]
      have h2 : (unit γ : Pt (Torus L)) γ = 1 := by simp [Lib.Misc.unit_apply_LinkRP]
      have := fold_bool R (x γ) fi hsi
      refine ⟨?_, fun _ => ?_⟩
      · obtain ⟨w, hw⟩ := this.1; exact ⟨w, by rw [← hw]; cases fi <;> cases fj <;> simp [h1, h2]⟩
      · obtain ⟨w, hw⟩ := this.2; exact ⟨w, by rw [← hw]; cases fi <;> cases fj <;> simp [h1, h2]⟩
    · by_cases hγj : γ = j
      · subst hγj
        have h1 : (unit i : Pt (Torus L)) γ = 0 := by simp [Lib.Misc.unit_apply_LinkRP, hγi]
        have h2 : (unit γ : Pt (Torus L)) γ = 1 := by simp [Lib.Misc.unit_apply_LinkRP]
        have := fold_bool R (x γ) fj hsj
        refine ⟨?_, fun _ => ?_⟩
        · obtain ⟨w, hw⟩ := this.1; exact ⟨w, by rw [← hw]; cases fi <;> cases fj <;> simp [h1, h2]⟩
        · obtain ⟨w, hw⟩ := this.2; exact ⟨w, by rw [← hw]; cases fi <;> cases fj <;> simp [h1, h2]⟩
      · refine ⟨⟨x γ, by cases fi <;> cases fj <;> simp [Lib.Misc.unit_apply_LinkRP, hγi, hγj]⟩, fun h => ?_⟩
        rcases h with h | h <;> contradiction
  have iny : ∀ w, Near i j q w → InY0 R w := by
    intro w hw
    refine inY0_of_fold hR hRL fun γ => ?_
    rcases hw γ with h | ⟨h, hγ⟩
    · rw [h]; exact (hfold γ).1
    · rw [h]; exact (hfold γ).2 hγ
  have m0 := near_self i j q
  have mi : Near i j q (q + unit i) := near_add m0 (Or.inl rfl) rfl
  have mj : Near i j q (q + unit j) := near_add m0 (Or.inr rfl) rfl
  have mij : Near i j q (q + unit i + unit j) := near_add mi (Or.inr rfl) (add_unit_apply_ne q hne.symm)
  have mji : Near i j q (q + unit j + unit i) := near_add mj (Or.inl rfl) (add_unit_apply_ne q hne)
  intro l
  fin_cases l
  · exact ⟨iny _ m0, iny _ mi⟩
  · exact ⟨iny _ mi, iny _ mij⟩
  · exact ⟨iny _ mj, iny _ mji⟩
  · exact ⟨iny _ m0, iny _ mj⟩

/-- The holonomy of `V^Π` around any plaquette. -/
theorem hol_pullP_fold (hN : 0 < N) {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) (hL : 3 ≤ (L : ℕ))
    (V : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    absSU (hol (pullP (foldPt R) V) p) = 0 ∨
      ∃ p' : Plaq (Torus L), (∀ l, InternalY0 R (p'.links l)) ∧
        absSU (hol (pullP (foldPt R) V) p) = absSU (hol V p') := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hL2 : 2 ≤ (L : ℕ) := by omega
  rcases fold_step hR hL2 (x i) with hi | hi | hi
  · rcases fold_step hR hL2 (x j) with hj | hj | hj
    · exact Or.inr (hol_nondeg hL hR hRL V x hij false false (by simpa using hi) (by simpa using hj))
    · exact Or.inr (hol_nondeg hL hR hRL V x hij false true (by simpa using hi)
        (by rw [hj]; simp))
    · left; rw [hol_collapse_j hL2 V x hij hj, Lib.SUChart.absSU_one' hN]
  · rcases fold_step hR hL2 (x j) with hj | hj | hj
    · exact Or.inr (hol_nondeg hL hR hRL V x hij true false (by rw [hi]; simp) (by simpa using hj))
    · exact Or.inr (hol_nondeg hL hR hRL V x hij true true (by rw [hi]; simp) (by rw [hj]; simp))
    · left; rw [hol_collapse_j hL2 V x hij hj, Lib.SUChart.absSU_one' hN]
  · left; rw [hol_collapse_i hL2 V x hij hi, Lib.SUChart.absSU_one' hN]

end YMFlow.M1.Cubes
