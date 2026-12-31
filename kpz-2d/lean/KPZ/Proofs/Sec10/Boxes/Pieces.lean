module

public import KPZ.Proofs.Sec10.Boxes.Mesh
import Mathlib.Data.Finset.Card

/-! The finite collection of endpoint pairs tested at each level of the cuts. -/

namespace KPZ.Boxes

/-- An endpoint of the enlarged integer grid of side length `n-1`. -/
@[expose] public def integerPoint (n : ℕ) (u : Fin 2 → Fin n) : Plane :=
  WithLp.toLp 2 fun i => (u i).val

/-- The level is at most the depth. -/
public theorem pieceLevel_le {J j : ℕ} (hj : j ≤ 2*J) : pieceLevel J j ≤ J := by
  unfold pieceLevel
  omega

/-- A finite collection of allowed positions at a given level. -/
@[expose] public noncomputable def levelPoints (R : ℝ) (J n m : ℕ) : Finset Plane := by
  classical
  exact ((Finset.univ.image (pointGrid R m)) ∪ (Finset.univ.image (pointGrid R (m+1)))) ∪
    (if m = J then Finset.univ.image (integerPoint n) else ∅)

public theorem levelPoints_bound {R D : ℝ} {J n m : ℕ} (hn : (n : ℝ) ≤ D * (2 : ℝ)^J) :
    ((levelPoints R J n m).card : ℝ) ≤ (20 + D^2) * ((2 : ℝ)^m)^2 := by
  classical
  let G (j : ℕ) := Finset.univ.image (pointGrid R j)
  let H := Finset.univ.image (integerPoint n)
  have hg (j : ℕ) : ((G j).card : ℝ) ≤ ((2 : ℝ)^j+1)^2 := by
    have hh : (G j).card ≤ (2^j+1)^2 :=
      Finset.card_image_le.trans_eq (by simp)
    exact_mod_cast hh
  have hh : (H.card : ℝ) ≤ (n : ℝ)^2 := by
    have hh' : H.card ≤ n^2 := Finset.card_image_le.trans_eq (by simp)
    exact_mod_cast hh'
  have hu : (((G m) ∪ G (m+1)).card : ℝ) ≤ ((2 : ℝ)^m+1)^2 + ((2 : ℝ)^(m+1)+1)^2 :=
    (by exact_mod_cast Finset.card_union_le (G m) (G (m+1)) :
      (((G m) ∪ G (m+1)).card : ℝ) ≤ ((G m).card : ℝ) + ((G (m+1)).card : ℝ)).trans
        (add_le_add (hg m) (hg (m+1)))
  have hb : ((2 : ℝ)^m+1)^2 + ((2 : ℝ)^(m+1)+1)^2 ≤ 20 * ((2 : ℝ)^m)^2 := by
    rw [pow_succ (2 : ℝ) m]
    have hm : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
    nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hm) (by positivity : 0 ≤ (2 : ℝ)^m)]
  change ((((G m ∪ G (m+1)) ∪ (if m = J then H else ∅)).card : ℕ) : ℝ) ≤ _
  split_ifs with he
  · have hs : (n : ℝ)^2 ≤ D^2 * ((2 : ℝ)^m)^2 := by
      subst m
      simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    have hcard : ((((G m ∪ G (m+1)) ∪ H).card : ℕ) : ℝ) ≤
        (((G m) ∪ G (m+1)).card : ℝ) + H.card := by
      exact_mod_cast Finset.card_union_le (G m ∪ G (m+1)) H
    linarith only [hcard, hu.trans hb, hh.trans hs]
  · rw [Finset.union_empty]
    refine (hu.trans hb).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith only [sq_nonneg D]

/-- At each level the endpoints of every piece belong to the allowed finite set. -/
public theorem piece_mem_levelPoints {R : ℝ} (hR : 0 < R) {J n : ℕ} (hJ : 1 ≤ J)
    (u v : Fin 2 → Fin n) (hu : ∀ i, (u i).val ≤ R) (hv : ∀ i, (v i).val ≤ R)
    {j : ℕ} (hj : j ≤ 2*J) :
    let m := pieceLevel J j
    let x := integerPoint n u
    let y := integerPoint n v
    meshPosition R J x y j ∈ levelPoints R J n m ∧
      meshPosition R J x y (j+1) ∈ levelPoints R J n m := by
  classical
  let x := integerPoint n u
  let y := integerPoint n v
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ R := fun i => ⟨Nat.cast_nonneg _, hu i⟩
  have hy : ∀ i, 0 ≤ y i ∧ y i ≤ R := fun i => ⟨Nat.cast_nonneg _, hv i⟩
  have rounding (m : ℕ) (z : Plane) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ R) :
      roundPoint R m z ∈ levelPoints R J n m ∧
      roundPoint R (m+1) z ∈ levelPoints R J n m := by
    obtain ⟨a, ha⟩ := roundPoint_mem hR m z hz
    obtain ⟨b, hb⟩ := roundPoint_mem hR (m+1) z hz
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩))⟩
  have endpoint (a : Fin 2 → Fin n) : integerPoint n a ∈ levelPoints R J n J := by
    unfold levelPoints
    rw [ite_eq_left rfl]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  change meshPosition R J x y j ∈ _ ∧ meshPosition R J x y (j+1) ∈ _
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · have he : pieceLevel J 0 = J := by simp [pieceLevel]
    have h₁ : meshPosition R J x y (0+1) = roundPoint R J x := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show J+1-(0+1) = J by omega]
    rw [he, h₁]
    exact ⟨endpoint u, (rounding J x hx).1⟩
  by_cases hjlast : j = 2*J
  · subst j
    have he : pieceLevel J (2*J) = J := by unfold pieceLevel; omega
    have h₀ : meshPosition R J x y (2*J) = roundPoint R J y := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl,
        show 2*J-J = J by omega]
    have h₁ : meshPosition R J x y (2*J+1) = y := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [he, h₀, h₁]
    exact ⟨(rounding J y hy).1, endpoint v⟩
  rcases lt_trichotomy j J with hl | he | hr
  · have hm : pieceLevel J j = J-j := by unfold pieceLevel; omega
    have h₀ : meshPosition R J x y j = roundPoint R (J-j+1) x := by
      unfold meshPosition
      rw [ite_eq_right hj₀.ne', ite_eq_left hl.le, show J+1-j = J-j+1 by omega]
    have h₁ : meshPosition R J x y (j+1) = roundPoint R (J-j) x := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show J+1-(j+1) = J-j by omega]
    rw [hm, h₀, h₁]
    exact ⟨(rounding (J-j) x hx).2, (rounding (J-j) x hx).1⟩
  · subst j
    have h₀ : meshPosition R J x y J = roundPoint R (0+1) x := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, show J+1-J = 0+1 by omega]
    have h₁ : meshPosition R J x y (J+1) = roundPoint R (0+1) y := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show J+1-J = 0+1 by omega]
    rw [show pieceLevel J J = 0 by simp [pieceLevel], h₀, h₁]
    exact ⟨(rounding 0 x hx).2, (rounding 0 y hy).2⟩
  · have hm : pieceLevel J j = j-J := by unfold pieceLevel; omega
    have h₀ : meshPosition R J x y j = roundPoint R (j-J) y := by
      unfold meshPosition
      rw [ite_eq_right hj₀.ne', ite_eq_right (by omega), ite_eq_left hj]
    have h₁ : meshPosition R J x y (j+1) = roundPoint R (j-J+1) y := by
      unfold meshPosition
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show j+1-J = j-J+1 by omega]
    rw [hm, h₀, h₁]
    exact rounding (j-J) y hy

/-- Pieces at level `m` use at most two time intervals and a square of the
finite allowed position set. -/
@[expose] public noncomputable def levelPieces (R : ℝ) (J n m : ℕ) :
    Finset (Fin (2*J+1) × Plane × Plane) := by
  classical
  exact (Finset.univ.filter (fun j => pieceLevel J j.val = m)) ×ˢ
    (levelPoints R J n m ×ˢ levelPoints R J n m)

public theorem levelPieces_bound {R D : ℝ} {J n m : ℕ} (hn : (n : ℝ) ≤ D * (2 : ℝ)^J) :
    ((levelPieces R J n m).card : ℝ) ≤
      (2 * (20+D^2)^2) * (2 : ℝ)^(4*m) := by
  classical
  let s := (Finset.univ : Finset (Fin (2*J+1))).filter (fun j => pieceLevel J j.val = m)
  have hs : s.card ≤ 2 := by
    have he : s.card = (s.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [he]
    refine (Finset.card_le_card (t := {J-m,J+m}) ?_).trans Finset.card_le_two
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hh := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    unfold pieceLevel at hh
    omega
  have hs' : (s.card : ℝ) ≤ 2 := by exact_mod_cast hs
  have h := levelPoints_bound (m := m) (R := R) hn
  unfold levelPieces
  simp only [Finset.card_product, Nat.cast_mul]
  change (s.card : ℝ) * ((levelPoints R J n m).card * (levelPoints R J n m).card) ≤ _
  calc
    _ ≤ 2 * (((20 + D^2) * ((2 : ℝ)^m)^2) * ((20 + D^2) * ((2 : ℝ)^m)^2)) := by gcongr
    _ = _ := by rw [Nat.mul_comm 4 m, pow_mul]; ring

end KPZ.Boxes
