module

public import SigmaModel.Statements.Screen.Decrease
public import SigmaModel.Proofs.Screen.CommTwo.Counting
public import SigmaModel.Proofs.Screen.CommTwo.ProfileBounds
import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Two-form coefficient fields for L6026 and L6034–L6041. -/

@[expose] public section

namespace SigmaModel.ScreenCommTwo

open FormCalc Bg
open MeasureTheory

noncomputable section

variable {n t w : ℕ}

def wedgeField (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n 2) : ℂ :=
  ↑(∑ x ∈ X, ∑ y ∈ X, f x y * screenRotationWedge x y B B' q I)

theorem wedgeField_apply (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n 2) :
    wedgeField X f B B' q I =
      if (I 0).1 ∈ X ∧ (I 1).1 ∈ X then
        ↑(f (I 0).1 (I 1).1 * rotField B q (I 0).1 (I 0).2 *
          rotField B' q (I 1).1 (I 1).2 -
          f (I 1).1 (I 0).1 * rotField B q (I 1).1 (I 1).2 *
          rotField B' q (I 0).1 (I 0).2)
      else 0 := by
  simp only [wedgeField, screenRotationWedge, wedgeArr, wedgeCoeffs, rotArr, oneArr,
    RCLike.ofReal_real_eq_id, id_eq, rotField]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have first (x : Site t w) :
      (∑ y ∈ X, f x y * (((if (I 0).1 = x then (1 : ℝ) else 0) *
        Matrix.toEuclideanLin B ((q (I 0).1 : Amb n)) (I 0).2) *
        ((if (I 1).1 = y then (1 : ℝ) else 0) *
        Matrix.toEuclideanLin B' ((q (I 1).1 : Amb n)) (I 1).2))) =
      if (I 1).1 ∈ X then f x (I 1).1 *
        ((if (I 0).1 = x then 1 else 0) *
        Matrix.toEuclideanLin B ((q (I 0).1 : Amb n)) (I 0).2) *
        Matrix.toEuclideanLin B' ((q (I 1).1 : Amb n)) (I 1).2 else 0 := by
    simp only [mul_ite, mul_zero, zero_mul, ite_mul]
    simp [mul_assoc]
  have second (x : Site t w) :
      (∑ y ∈ X, f x y * (((if (I 1).1 = x then (1 : ℝ) else 0) *
        Matrix.toEuclideanLin B ((q (I 1).1 : Amb n)) (I 1).2) *
        ((if (I 0).1 = y then (1 : ℝ) else 0) *
        Matrix.toEuclideanLin B' ((q (I 0).1 : Amb n)) (I 0).2))) =
      if (I 0).1 ∈ X then f x (I 0).1 *
        ((if (I 1).1 = x then 1 else 0) *
        Matrix.toEuclideanLin B ((q (I 1).1 : Amb n)) (I 1).2) *
        Matrix.toEuclideanLin B' ((q (I 0).1 : Amb n)) (I 0).2 else 0 := by
    simp only [mul_ite, mul_zero, zero_mul, ite_mul]
    simp [mul_assoc]
  simp_rw [first, second]
  by_cases h₀ : (I 0).1 ∈ X <;> by_cases h₁ : (I 1).1 ∈ X <;>
    simp [h₀, h₁, mul_ite, ite_mul, mul_assoc]

private theorem rotation_coord_continuous (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Site t w) (i : Fin n) : Continuous (fun q : Config (Site t w) n => rotField B q x i) := by
  exact (PiLp.continuous_apply 2 _ i).comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x)))

theorem wedgeField_continuous (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) (I : Idx (Site t w) n 2) :
    Continuous (fun q => wedgeField X f B B' q I) := by
  simp_rw [wedgeField_apply]
  split_ifs
  · exact Complex.continuous_ofReal.comp
      (((continuous_const.mul (rotation_coord_continuous B _ _)).mul
        (rotation_coord_continuous B' _ _)).sub
        ((continuous_const.mul (rotation_coord_continuous B _ _)).mul
        (rotation_coord_continuous B' _ _)))
  · exact continuous_const

private theorem plane_coord_bound {b : Fin n × Fin n} (hb : b ∈ planes n)
    (q : Config (Site t w) n) (x : Site t w) (i : Fin n) :
    |rotField (planeGen b.1 b.2) q x i| ≤ n := by
  have hn : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos b.1
    exact_mod_cast (show 1 ≤ n from this)
  have h := Finset.single_le_sum
    (f := fun a : Fin n × Fin n => ‖Matrix.toEuclideanLin (planeGen a.1 a.2) (q x : Amb n)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hb
  rw [FormCalc.Cost.sum_planeGen_norm_sq] at h
  have hcoord := PiLp.norm_apply_le (rotField (planeGen b.1 b.2) q x) i
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hcoord 2).trans h
  rw [Real.norm_eq_abs] at hsq
  nlinarith [abs_nonneg (rotField (planeGen b.1 b.2) q x i),
    mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (n : ℝ) from Nat.cast_nonneg _)]

private theorem near_coord_bound (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, |f x y| ≤ C)
    (hzero : ∀ x y, 10 ≤ siteMaxDist x y → f x y = 0)
    {b d : Fin n × Fin n} (hb : b ∈ planes n) (hd : d ∈ planes n)
    (η : Config (Site t w) n) (q : Config X n) (I : Idx X n 2) :
    ‖boxArr X (wedgeField X f (planeGen b.1 b.2) (planeGen d.1 d.2)) η q I‖ ≤
      if siteMaxDist (I 0).1.val (I 1).1.val < 10 then 2 * C * (n : ℝ) ^ 2 else 0 := by
  rw [boxArr, wedgeField_apply]
  simp only [ite_eq_left (show (↑(I 0).1 : Site t w) ∈ X ∧ (↑(I 1).1 : Site t w) ∈ X
    from ⟨(I 0).1.property, (I 1).1.property⟩), Complex.norm_real, Real.norm_eq_abs]
  by_cases hclose : siteMaxDist (I 0).1.val (I 1).1.val < 10
  · rw [ite_eq_left hclose]
    have bound (x y : X × Fin n) :
        |f x.1 y.1 * rotField (planeGen b.1 b.2) (glue X q η) x.1 x.2 *
          rotField (planeGen d.1 d.2) (glue X q η) y.1 y.2| ≤ C * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, pow_two, ← mul_assoc]
      gcongr
      · exact hf _ _
      · exact plane_coord_bound hb _ _ _
      · exact plane_coord_bound hd _ _ _
    have h₁ := bound (I 0) (I 1)
    have h₂ := bound (I 1) (I 0)
    refine (abs_sub_le _ 0 _).trans ?_
    simp only [sub_zero, zero_sub, abs_neg]
    linarith
  · rw [ite_eq_right hclose, hzero _ _ (by omega)]
    rw [hzero _ _ (by rw [maxDist_symm]; omega)]
    simp

private def idxTwoEquiv (X : Finset (Site t w)) (n : ℕ) :
    Idx X n 2 ≃ (X × X) × (Fin n × Fin n) where
  toFun I := (((I 0).1, (I 1).1), ((I 0).2, (I 1).2))
  invFun a := ![(a.1.1, a.2.1), (a.1.2, a.2.2)]
  left_inv I := by funext j; fin_cases j <;> simp
  right_inv a := by rcases a with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem near_index_count (X : Finset (Site t w)) (n : ℕ) (D : ℝ) :
    (∑ I : Idx X n 2, if siteMaxDist (I 0).1.val (I 1).1.val < 10 then D else 0) =
      (n : ℝ) ^ 2 * (((X ×ˢ X).filter fun z => siteMaxDist z.1 z.2 < 10).card : ℝ) * D := by
  classical
  have he := Fintype.sum_equiv (idxTwoEquiv X n)
    (fun I => if siteMaxDist (I 0).1.val (I 1).1.val < 10 then D else 0)
    (fun a => if siteMaxDist a.1.1.val a.1.2.val < 10 then D else 0) (fun _ => rfl)
  rw [he]
  rw [Fintype.sum_prod_type]
  have hsum (x : X × X) :
      (∑ _ : Fin n × Fin n, if siteMaxDist x.1.val x.2.val < 10 then D else 0) =
        ((n : ℝ) * n) * (if siteMaxDist x.1.val x.2.val < 10 then D else 0) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  simp_rw [hsum]
  rw [← Finset.mul_sum]
  have hs : (∑ x : X × X, if siteMaxDist x.1.val x.2.val < 10 then D else 0) =
      (((X ×ˢ X).filter fun z => siteMaxDist z.1 z.2 < 10).card : ℝ) * D := by
    rw [Fintype.sum_prod_type]
    change (∑ x : X, ∑ y : X, if siteMaxDist x.val y.val < 10 then D else 0) = _
    rw [← Finset.sum_subtype X (fun _ => Iff.rfl)
      (fun x => ∑ y : X, if siteMaxDist x y.val < 10 then D else 0)]
    have h (x : Site t w) :
        (∑ y : X, if siteMaxDist x y.val < 10 then D else 0) =
          ∑ y ∈ X, if siteMaxDist x y < 10 then D else 0 :=
      (Finset.sum_subtype X (fun _ => Iff.rfl)
        (fun y => if siteMaxDist x y < 10 then D else 0)).symm
    simp_rw [h]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp
  rw [hs]
  ring

theorem near_array_bound (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, |f x y| ≤ C)
    (hzero : ∀ x y, 10 ≤ siteMaxDist x y → f x y = 0)
    {b d : Fin n × Fin n} (hb : b ∈ planes n) (hd : d ∈ planes n)
    (η : Config (Site t w) n) (q : Config X n) :
    ‖arr (boxArr X (wedgeField X f (planeGen b.1 b.2) (planeGen d.1 d.2)) η q)‖ ^ 2 ≤
      361 * (n : ℝ) ^ 2 * X.card * (2 * C * (n : ℝ) ^ 2) ^ 2 := by
  classical
  have hc : (((X ×ˢ X).filter fun z => siteMaxDist z.1 z.2 < 10).card : ℝ) ≤
      361 * X.card := by
    exact_mod_cast pairCardLEOfDist X X (fun z => siteMaxDist z.1 z.2 < 10) 9
      (fun _ _ _ _ h => Nat.lt_succ_iff.mp h)
  let D := 2 * C * (n : ℝ) ^ 2
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun I : Idx X n 2 =>
    if siteMaxDist (I 0).1.val (I 1).1.val < 10 then D ^ 2 else 0)
    (fun I _ => ?_)).trans ?_
  · have h := near_coord_bound X f hC hf hzero hb hd η q I
    simp only [arr, WithLp.ofLp_toLp, norm_mul]
    norm_num [Nat.factorial, Complex.norm_real, Real.norm_eq_abs]
    have hscale : |(√(2 : ℝ))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    split_ifs at h ⊢ with hclose
    · have h' : |(√(2 : ℝ))⁻¹| *
          ‖boxArr X (wedgeField X f (planeGen b.1 b.2) (planeGen d.1 d.2)) η q I‖ ≤ D :=
        (mul_le_of_le_one_left (norm_nonneg _) hscale).trans h
      simpa only [abs_inv] using (pow_le_pow_left₀ (by positivity) h' 2)
    · have hz := le_antisymm h (norm_nonneg _)
      rw [hz, mul_zero, zero_pow (by decide : 2 ≠ 0)]
  · rw [near_index_count]
    calc
      _ ≤ (n : ℝ) ^ 2 * (361 * X.card) * D ^ 2 := by gcongr
      _ = _ := by ring

end

end SigmaModel.ScreenCommTwo


