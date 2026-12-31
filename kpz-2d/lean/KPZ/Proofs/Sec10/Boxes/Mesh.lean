module

public import KPZ.Defs.Sec08
public import KPZ.Proofs.Sec10.Boxes.Times
import Mathlib.Algebra.Order.Floor.Semiring
import KPZ.Proofs.Common.TorusNorm

/-! Rounding the prescribed positions at the dyadic cuts in Lemma 10.2. -/

namespace KPZ.Boxes

/-- Coordinatewise floor on a mesh of width `R / 2^j`. -/
@[expose] public noncomputable def roundPoint (R : ℝ) (j : ℕ) (x : Plane) : Plane :=
  WithLp.toLp 2 fun i => (R / (2 : ℝ)^j) * ⌊x i / (R / (2 : ℝ)^j)⌋₊

/-- A finite family containing the rounded points of the square `[0,R]^2`. -/
@[expose] public noncomputable def pointGrid (R : ℝ) (j : ℕ) (i : Fin 2 → Fin (2^j+1)) : Plane :=
  WithLp.toLp 2 fun a => (R / (2 : ℝ)^j) * (i a).val

public theorem roundPoint_mem {R : ℝ} (hR : 0 < R) (j : ℕ) (x : Plane)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    roundPoint R j x ∈ Set.range (pointGrid R j) := by
  let w := R / (2 : ℝ)^j
  have hw : 0 < w := by dsimp [w]; positivity
  have hc (i : Fin 2) : x i / w ≤ (2 : ℝ)^j := by
    apply (div_le_iff₀ hw).2
    simpa [w, mul_div_cancel₀ _ (show (2 : ℝ)^j ≠ 0 by positivity), mul_comm] using (hx i).2
  have hidx (i : Fin 2) : ⌊x i / w⌋₊ < 2 ^ j + 1 := by
    apply (Nat.floor_lt (div_nonneg (hx i).1 hw.le)).2
    push_cast
    linarith only [hc i]
  exact ⟨fun i => ⟨_, hidx i⟩, rfl⟩

private theorem roundPoint_coord {R : ℝ} (hR : 0 < R) (j : ℕ) (x : Plane)
    (hx : ∀ i, 0 ≤ x i) (i : Fin 2) :
    0 ≤ (roundPoint R j x) i ∧ (roundPoint R j x) i ≤ x i ∧
      x i - (roundPoint R j x) i ≤ R / (2 : ℝ)^j := by
  let w := R / (2 : ℝ)^j
  have hw : 0 < w := by dsimp [w]; positivity
  change 0 ≤ w * ⌊x i / w⌋₊ ∧ w * ⌊x i / w⌋₊ ≤ x i ∧
    x i - w * ⌊x i / w⌋₊ ≤ w
  have hl := (le_div_iff₀ hw).1 (Nat.floor_le (div_nonneg (hx i) hw.le))
  have hu := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one (x i / w))
  refine ⟨by positivity, by rwa [mul_comm], ?_⟩
  linarith only [hu]

private theorem roundPoint_dist {R : ℝ} (hR : 0 < R) (j : ℕ) (x : Plane)
    (hx : ∀ i, 0 ≤ x i) : ‖x - roundPoint R j x‖ ≤ 2 * (R / (2 : ℝ)^j) := by
  apply KPZ.norm_le_two_mul (by positivity)
  intro i
  have h := roundPoint_coord hR j x hx i
  change |x i - (roundPoint R j x) i| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  exact h.2.2

/-- The cuts are prescribed by rounding to the level of the cut on its own side. -/
@[expose] public noncomputable def meshPosition (R : ℝ) (J : ℕ) (x y : Plane) (i : ℕ) : Plane :=
  if i = 0 then x
  else if i ≤ J then roundPoint R (J+1-i) x
  else if i ≤ 2*J then roundPoint R (i-J) y
  else y

public theorem meshPosition_eq_cutPositions (R : ℝ) {J : ℕ} (hJ : 1 ≤ J) (x y : Plane) (i : Fin (2*J+2)) :
    cutPositions x y (fun h => meshPosition R J x y (h.val+1)) i =
      meshPosition R J x y i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cutPositions, meshPosition]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [cutPositions, meshPosition, show ¬ 2*J+1 ≤ J by omega]
    · simp [cutPositions]

private theorem meshPosition_reflect (R : ℝ) (J i : ℕ) (hJ : 1 ≤ J) (hi : i ≤ 2*J+1)
    (x y : Plane) :
    meshPosition R J x y (2*J+1-i) = meshPosition R J y x i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp [meshPosition, show ¬ 2*J+1 ≤ J by omega]
  by_cases hlast : i = 2*J+1
  · rw [hlast]
    simp [meshPosition, show ¬ 2*J+1 ≤ J by omega]
  by_cases hl : i ≤ J
  · unfold meshPosition
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right hi₀.ne', ite_eq_left hl, show 2*J+1-i-J = J+1-i by omega]
  · unfold meshPosition
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hi₀.ne',
      ite_eq_right hl, ite_eq_left (by omega), show J+1-(2*J+1-i) = i-J by omega]

/-- At each level, all pieces move by at most a constant times the mesh width. -/
public theorem mesh_displacement {R : ℝ} (hR : 0 < R) {J j : ℕ} (hJ : 1 ≤ J) (hj : j ≤ 2*J)
    (x y : Plane) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ R) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ R) :
    ‖meshPosition R J x y (j+1) - meshPosition R J x y j‖ ≤
      4 * (R / (2 : ℝ)^(pieceLevel J j)) := by
  have left (a b : Plane) (ha : ∀ i, 0 ≤ a i) (j : ℕ) (hj : j < J) :
      ‖meshPosition R J a b (j+1) - meshPosition R J a b j‖ ≤ 4 * (R / (2 : ℝ)^(J-j)) := by
    have h₁ : meshPosition R J a b (j+1) = roundPoint R (J-j) a := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show J+1-(j+1) = J-j by omega]
    rw [h₁]
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · rw [show meshPosition R J a b 0 = a from rfl, norm_sub_rev]
      have h := roundPoint_dist hR (J-0) a ha
      linarith only [h, show 0 ≤ R / (2 : ℝ)^(J-0) by positivity]
    · have h₂ : meshPosition R J a b j = roundPoint R (J+1-j) a := by
        unfold meshPosition
        rw [ite_eq_right hj₀.ne', ite_eq_left hj.le]
      rw [h₂]
      have he : R / (2 : ℝ)^(J+1-j) ≤ R / (2 : ℝ)^(J-j) := by
        rw [show J+1-j = J-j+1 by omega, pow_succ]
        exact div_le_div_of_nonneg_left hR.le (by positivity) (le_mul_of_one_le_right (by positivity) (by norm_num))
      have ht := dist_triangle (roundPoint R (J-j) a) a (roundPoint R (J+1-j) a)
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev (roundPoint R (J-j) a) a] at ht
      linarith only [ht, he, roundPoint_dist hR (J-j) a ha, roundPoint_dist hR (J+1-j) a ha]
  rcases lt_trichotomy j J with h | he | h
  · rw [show pieceLevel J j = J-j by unfold pieceLevel; omega]
    exact left x y (fun i => (hx i).1) j h
  · subst j
    have h₁ : meshPosition R J x y J = roundPoint R 1 x := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, show J+1-J = 1 by omega]
    have h₂ : meshPosition R J x y (J+1) = roundPoint R 1 y := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show J+1-J = 1 by omega]
    rw [h₁, h₂, show pieceLevel J J = 0 by simp [pieceLevel], pow_zero, div_one]
    have hh : ‖roundPoint R 1 y - roundPoint R 1 x‖ ≤ 2 * R := by
      apply KPZ.norm_le_two_mul hR.le
      intro i
      have hy' := roundPoint_coord hR 1 y (fun i => (hy i).1) i
      have hx' := roundPoint_coord hR 1 x (fun i => (hx i).1) i
      change |roundPoint R 1 y i - roundPoint R 1 x i| ≤ R
      exact abs_le.mpr ⟨by linarith only [hy'.1, hx'.2.1, (hx i).2],
        by linarith only [hx'.1, hy'.2.1, (hy i).2]⟩
    linarith only [hh, hR]
  · let i := 2*J-j
    have hi : i < J := by dsimp [i]; omega
    rw [show pieceLevel J j = J-i by unfold pieceLevel; dsimp [i]; omega,
      show j+1 = 2*J+1-i by dsimp [i]; omega,
      meshPosition_reflect R J i hJ (by omega),
      show j = 2*J+1-(i+1) by dsimp [i]; omega,
      meshPosition_reflect R J (i+1) hJ (by omega), norm_sub_rev]
    exact left y x (fun i => (hy i).1) i hi

end KPZ.Boxes
