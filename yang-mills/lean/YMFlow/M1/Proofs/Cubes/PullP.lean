module
public import YMFlow.M1.Proofs.Cubes.Fold
public import Mathlib.Tactic.Group
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Taylor.Taylor20

/-!
# Cubes: fields pulled along maps of the points

For a map `P` of the points which moves neighbours to neighbours or to the same point, `pullP P V` is the
field `V^P(x → x') = V(Px → Px')`, with `V(y → y) = 1` (proof of Statement 5.8, Step 2: the field `V^Π`).
For `Θ` without permutation, `Θ.pull = pullP Θ.apply`; pulls compose; and the holonomy of `V^Π` around a
plaquette is `1` or has the absolute value of the holonomy of `V` around a plaquette of `Y₀`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `V^P`: the link `(x,i)` goes to the link from `Px` to `P(x + e_i)`, if these are neighbours. -/
def pullP (P : Pt (Torus L) → Pt (Torus L)) (V : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if P (e.1 + unit e.2) = P e.1 + unit e.2 then V (P e.1, e.2)
    else if P e.1 = P (e.1 + unit e.2) + unit e.2 then (V (P (e.1 + unit e.2), e.2))⁻¹ else 1

/-- `P` moves the link `(x, α)` to a link in the direction `α` or to a point. -/
def StepAt (P : Pt (Torus L) → Pt (Torus L)) (x : Pt (Torus L)) (α : Dir) : Prop :=
  P (x + unit α) = P x + unit α ∨ P x = P (x + unit α) + unit α ∨ P (x + unit α) = P x

theorem add_unit_ne (hL : 2 ≤ (L : ℕ)) (y : Pt (Torus L)) (α : Dir) : y + unit α ≠ y := by
  intro h
  have h1 := congrFun h α
  simp only [Pi.add_apply, Lib.Misc.unit_apply_LinkRP, if_true] at h1
  have h2 : ((1 : ℕ) : Torus L).val = 1 := ZMod.val_cast_of_lt (by omega)
  rw [Nat.cast_one] at h2
  have h3 : (1 : Torus L) = 0 := by simpa using h1
  rw [h3, ZMod.val_zero] at h2
  exact absurd h2 (by norm_num)

theorem add_unit_unit_ne (hL : 3 ≤ (L : ℕ)) (y : Pt (Torus L)) (α : Dir) :
    y + unit α + unit α ≠ y := by
  intro h
  have h1 := congrFun h α
  simp only [Pi.add_apply, Lib.Misc.unit_apply_LinkRP, if_true] at h1
  have h2 : ((2 : ℕ) : Torus L).val = 2 := ZMod.val_cast_of_lt (by omega)
  have h3 : ((2 : ℕ) : Torus L) = 0 := by
    have : y α + 1 + 1 - y α = 0 := by rw [h1, sub_self]
    rw [← this]; push_cast; ring
  rw [h3, ZMod.val_zero] at h2
  exact absurd h2 (by norm_num)

theorem pullP_congr {P Q : Pt (Torus L) → Pt (Torus L)} {x : Pt (Torus L)} {α : Dir}
    (h1 : P x = Q x) (h2 : P (x + unit α) = Q (x + unit α)) (V : Field (Torus L) (SU N)) :
    pullP P V (x, α) = pullP Q V (x, α) := by
  simp only [pullP, h1, h2]

theorem pullP_id (V : Field (Torus L) (SU N)) : pullP id V = V := by
  funext e
  simp [pullP]

/-- Pulls compose at a link which `P` moves to a link or to a point. -/
theorem pullP_comp (hL : 3 ≤ (L : ℕ)) (P Q : Pt (Torus L) → Pt (Torus L)) (V : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (α : Dir) (hP : StepAt P x α) :
    pullP P (pullP Q V) (x, α) = pullP (Q ∘ P) V (x, α) := by
  have n1 := add_unit_ne (by omega : 2 ≤ (L : ℕ))
  have n2 := add_unit_unit_ne hL
  rcases hP with h | h | h
  · simp only [pullP, h, if_true, Function.comp]
  · have h' : ¬ P (x + unit α) = P x + unit α := by
      intro h''; rw [h''] at h; exact n2 _ α h.symm
    have hl : pullP P (pullP Q V) (x, α) = (pullP Q V (P (x + unit α), α))⁻¹ := by
      simp only [pullP]; rw [if_neg h', if_pos h]
    have hr : pullP (Q ∘ P) V (x, α) = if Q (P (x + unit α)) = Q (P x) + unit α then V (Q (P x), α)
        else if Q (P x) = Q (P (x + unit α)) + unit α then (V (Q (P (x + unit α)), α))⁻¹ else 1 := rfl
    rw [hl, hr, h]
    generalize P (x + unit α) = y
    simp only [pullP]
    by_cases hq1 : Q (y + unit α) = Q y + unit α
    · have hq2 : ¬ Q y = Q (y + unit α) + unit α := by
        intro hq; rw [hq] at hq1; exact n2 _ α hq1.symm
      simp only [if_pos hq1, if_neg hq2]
    · by_cases hq2 : Q y = Q (y + unit α) + unit α
      · simp only [if_neg hq1, if_pos hq2, inv_inv]
      · simp only [if_neg hq1, if_neg hq2, inv_one]
  · have h1 : ¬ P x = P x + unit α := fun h' => n1 _ α h'.symm
    simp only [pullP, h, h1, if_false, Function.comp]
    have h2 : ¬ Q (P x) = Q (P x) + unit α := fun h' => n1 _ α h'.symm
    simp [h2]

/-- For `Θ` without permutation, `U^Θ = pullP Θ U`. -/
theorem pull_eq_pullP (hL : 3 ≤ (L : ℕ)) {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1)
    (V : Field (Torus L) (SU N)) : Θ.pull V = pullP Θ.apply V := by
  funext e
  obtain ⟨x, α⟩ := e
  rw [Lib.Misc.pull_val hΘ]
  cases hf : Θ.flip α
  · simp [pullP, Lib.Taylor.apply_add_unit_false hΘ x hf]
  · have h1 : ¬ Θ.apply x - unit α = Θ.apply x + unit α := by
      intro h
      have : Θ.apply x - unit α + unit α + unit α = Θ.apply x - unit α := by
        rw [show Θ.apply x - unit α + unit α + unit α = Θ.apply x + unit α by abel, ← h]
      exact add_unit_unit_ne hL _ α this
    simp [pullP, Lib.Taylor.apply_add_unit_true hΘ x hf, h1]

theorem stepAt_sym {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1) (x : Pt (Torus L)) (α : Dir) :
    StepAt Θ.apply x α := by
  cases hf : Θ.flip α
  · exact Or.inl (Lib.Taylor.apply_add_unit_false hΘ x hf)
  · refine Or.inr (Or.inl ?_)
    rw [Lib.Taylor.apply_add_unit_true hΘ x hf]; abel

theorem foldPt_add_unit (R : ℕ) (y : Pt (Torus L)) (α : Dir) :
    foldPt R (y + unit α) = Function.update (foldPt R y) α (fold R (y α + 1)) := by
  funext γ
  by_cases h : γ = α
  · subst h; simp [foldPt, Lib.Misc.unit_apply_LinkRP]
  · simp [foldPt, Lib.Misc.unit_apply_LinkRP, h]

theorem stepAt_foldPt {R : ℕ} (hR : 0 < R) (hL : 2 ≤ (L : ℕ)) (x : Pt (Torus L)) (α : Dir) :
    StepAt (foldPt R) x α := by
  have e : ∀ c : Torus L, Function.update (foldPt R x) α c = foldPt R x + (c - fold R (x α)) • unit α := by
    intro c
    funext γ
    by_cases h : γ = α
    · subst h; simp [foldPt, Lib.Misc.unit_apply_LinkRP]
    · simp [foldPt, Lib.Misc.unit_apply_LinkRP, h]
  unfold StepAt
  rw [foldPt_add_unit, e]
  rcases fold_step hR hL (x α) with h | h | h
  · left; rw [h]; simp
  · right; left; rw [h]; simp
  · right; right; rw [h]; simp

end YMFlow.M1.Cubes
