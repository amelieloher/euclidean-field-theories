module

public import SigmaModel.Proofs.Del.InsertionImage.Lattice

/-! A uniform comparison box for the microscopic insertion, P2:L3900 and L3992. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact DelInsertionImage

noncomputable section

variable {R : ℕ} [NeZero R]

/-- Half width of the box containing the base and the bonds touched by the path. -/
def boxWidth (D s : ℝ) : ℤ := ⌈4 * (D * s)⌉ + 2

structure Box (R : ℕ) (D s : ℝ) : Prop where
  radius_one : 1 ≤ D * s
  wide : 4 * (D * s) + 2 ≤ (boxWidth D s : ℝ)
  narrow : (boxWidth D s : ℝ) ≤ 5 * (D * s)
  long : 2 * boxWidth D s < (R : ℤ)

omit [NeZero R] in
theorem box_sizes {D s : ℝ} (h : 4 ≤ D * s) (hR : 100000 * (D * s + 1) < R) :
    Box R D s := by
  have hlo : 4 * (D * s) + 2 ≤ (boxWidth D s : ℝ) := by
    unfold boxWidth
    push_cast
    linarith [Int.le_ceil (4 * (D * s))]
  have hhi : (boxWidth D s : ℝ) ≤ 5 * (D * s) := by
    unfold boxWidth
    push_cast
    linarith [Int.ceil_lt_add_one (4 * (D * s))]
  refine ⟨by linarith, hlo, hhi, ?_⟩
  have hlong : (2 : ℝ) * (boxWidth D s : ℝ) < R := by linarith
  exact_mod_cast hlong

omit [NeZero R] in
theorem Box.width_nonneg {D s : ℝ} (h : Box R D s) : 0 ≤ boxWidth D s := by
  have : (0 : ℝ) ≤ (boxWidth D s : ℝ) := by linarith [h.radius_one, h.wide]
  exact_mod_cast this

theorem Box.mem_test {D s : ℝ} (h : Box R D s) {p x : Site R R}
    (hx : InBox p (boxWidth D s) x) : x ∈ testSquare D s p := by
  apply mem_testSquare_of_inBox hx h.long
  refine le_trans ?_ (Nat.le_ceil (20 * D * s))
  rw [mul_assoc]
  linarith [h.narrow, h.radius_one]

omit [NeZero R] in
theorem Box.touches {D s : ℝ} (h : Box R D s) (p : Site R R) (e : Bond R)
    (he : ‖faceOffset p e.1‖ < 2 * (D * s) ∨ ‖faceOffset p e.tip‖ < 2 * (D * s)) :
    InBox p (boxWidth D s) e.1 ∧ InBox p (boxWidth D s) e.tip := by
  have hn : 2 * (D * s) + 1/2 ≤ ((boxWidth D s - 1 : ℤ) : ℝ) := by
    push_cast
    linarith [h.wide, h.radius_one]
  rcases he with he | he
  · have hx := inBox_of_norm_le he.le hn
    exact ⟨hx.mono (by omega), by simpa [Bond.tip] using hx.add_step e.2⟩
  · have hx := inBox_of_norm_le he.le hn
    exact ⟨by simpa [Bond.tip] using hx.sub_step e.2, hx.mono (by omega)⟩

theorem Box.base_inBox {D s : ℝ} (h : Box R D s) (p : Site R R) :
    InBox p (boxWidth D s) (baseSite D s p) := by
  refine ⟨(Nat.ceil (7 * D * s / 2) : ℤ), 0, ?_, by simpa using h.width_nonneg,
    by simp [baseSite]⟩
  have h₁ := Nat.ceil_lt_add_one (a := 7 * D * s / 2) (by rw [mul_assoc]; linarith [h.radius_one])
  have h₂ : (Nat.ceil (7 * D * s / 2) : ℝ) ≤ (boxWidth D s : ℝ) := by
    rw [mul_assoc 7 D s] at h₁ ⊢
    linarith [h.wide, h.radius_one]
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast h₂

theorem Box.oscillation {D s : ℝ} (h : Box R D s) {p : Site R R} {q : Spins R 3}
    (hq : q ∈ insertionEvent D s p) {x : Site R R} (hx : InBox p (boxWidth D s) x)
    (hs : 0 < s) : ‖(q x : Amb 3) - (q (baseSite D s p) : Amb 3)‖ ≤ 20 * D / s^3 := by
  have hδ : 0 ≤ s ^ (-4 : ℝ) := Real.rpow_nonneg hs.le _
  calc
    _ ≤ 4 * (boxWidth D s : ℝ) * s ^ (-4 : ℝ) :=
      box_oscillation hδ q (fun e h₁ h₂ => (hq e (h.mem_test h₁) (h.mem_test h₂)).le)
        hx (h.base_inBox p)
    _ ≤ (20 * (D * s)) * s ^ (-4 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [h.narrow]) hδ
    _ = _ := by rw [Real.rpow_neg hs.le]; norm_num; field_simp

end

end SigmaModel.DelMicroscopicInsertion
