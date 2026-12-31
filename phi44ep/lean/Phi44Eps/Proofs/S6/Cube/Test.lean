module

public import Phi44Eps.Statements.S6.Cube
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S6.Cube.Compare
import Phi44Eps.Proofs.S6.Cube.Face
import Phi44Eps.Proofs.S6.Cube.RandomSet
import Phi44Eps.Proofs.S6.Cube.RandomSets
import Phi44Eps.Proofs.S6.Cube.Tails
import Phi44Eps.Proofs.S6.Monotone.Reflection

/-!
# A test in a cube (paper, Lemma 6.9, Step 3, lines 1626–1634)

The inequality of Step 2 is averaged over the random set of Step 1.

* `sum_face_eq`: by the symmetry of `G_R` the six faces contribute equally (line 1634).
* `cubeTest`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace CubeSet

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ}

/-! ### Linearity of the mean -/

section Linear

variable {X : Type*} {S : Finset X} (𝒢 : RandomSubset S)

private theorem expect_add (F F' : Finset X → ℝ) : 𝒢.expect (fun U => F U + F' U) = 𝒢.expect F + 𝒢.expect F' := by
  simp only [RandomSubset.expect, mul_add, sum_add_distrib]

private theorem expect_mul (c : ℝ) (F : Finset X → ℝ) : 𝒢.expect (fun U => c * F U) = c * 𝒢.expect F := by
  simp only [RandomSubset.expect, mul_sum]
  exact sum_congr rfl fun U _ => mul_left_comm _ _ _

private theorem expect_sum {ι : Type*} (s : Finset ι) (F : ι → Finset X → ℝ) : 𝒢.expect (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, 𝒢.expect (F i) := by
  simp only [RandomSubset.expect, mul_sum]
  exact sum_comm

end Linear

/-! ### The six faces -/

/-- The symmetry of the lattice that takes the face `i` to the face `x₁ = n`. -/
private def toFirst (i : CubeFace) : Site → Site := signedPermutation (Equiv.swap 0 i.1) fun _ => i.2

private theorem toFirst_toFirst (i : CubeFace) (x : Site) : toFirst i (toFirst i x) = x := by
  funext k
  have h : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  simp only [toFirst, signedPermutation, Equiv.swap_apply_self]
  rw [← mul_assoc, h, one_mul]

private theorem faceDist_toFirst (i : CubeFace) (x : Site) : faceDist n (0, 1) (toFirst i x) = faceDist n i x := by
  simp [faceDist, toFirst, signedPermutation]

private theorem toFirst_mem_cube {i : CubeFace} {x : Site} (hx : x ∈ cube n) : toFirst i x ∈ cube n :=
  mem_cube.2 fun _ => (abs_unit_mul i.2 _).trans_lt (mem_cube.1 hx _)

private theorem toFirst_reflect (i : CubeFace) (x : Site) : toFirst i ((facePlane n i).reflect x) = (facePlane n (0, 1)).reflect (toFirst i x) := by
  have h : (i.2 : ℤ) * i.2 = 1 := Int.units_coe_mul_self i.2
  funext k
  by_cases hk : k = 0
  · subst hk
    simp only [toFirst, signedPermutation, facePlane, LatticePlane.reflect, Equiv.swap_apply_left, ite_true, Units.val_one]
    linear_combination (2 * (n : ℤ)) * h
  · have h2 : Equiv.swap 0 i.1 k ≠ i.1 := fun e => hk ((Equiv.swap 0 i.1).injective (e.trans (Equiv.swap_apply_left _ _).symm))
    simp only [toFirst, signedPermutation, facePlane, LatticePlane.reflect, ite_eq_right hk, ite_eq_right h2]

private theorem twoPoint_toFirst (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (i : CubeFace) (x : Site) :
    twoPoint (cutLaw ε g lam R 0) (toFirst i x) = twoPoint (cutLaw ε g lam R 0) x := by
  have hD : IsCutoff ε (cutKernel ε R) := Or.inr ⟨R, hR, rfl⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε lam hD
  let e : Site ≃ Site := Function.Involutive.toPerm (toFirst i) (toFirst_toFirst i)
  have he (x y : Site) : interactionKernel ε lam (cutKernel ε R) (e x - e y) = interactionKernel ε lam (cutKernel ε R) (x - y) := by
    have h1 : e x - e y = signedPermutation (Equiv.swap 0 i.1) (fun _ => i.2) (x - y) := by
      funext k
      exact (mul_sub _ _ _).symm
    obtain ⟨R', hR', h⟩ := isCutoff_iff.1 hD
    rw [h1, h]
    exact ((interactionIncreases ε hε lam).1 R' hR').2.2 _ _ _
  have h := FreeInequalities.freeState_map_equiv hgb hJ (c := 0) le_rfl e he
  have hT : Measurable fun (φ : Field) x => φ (e x) := by fun_prop
  have h0 : toFirst i 0 = 0 := by funext k; simp [toFirst, signedPermutation]
  calc twoPoint (cutLaw ε g lam R 0) (toFirst i x) = pairMoment (cutLaw ε g lam R 0) (e 0) (e x) := by
        change pairMoment (cutLaw ε g lam R 0) 0 (toFirst i x) = pairMoment (cutLaw ε g lam R 0) (toFirst i 0) (toFirst i x)
        rw [h0]
    _ = pairMoment ((cutLaw ε g lam R 0).map fun φ x => φ (e x)) 0 x :=
        (integral_map hT.aemeasurable (by fun_prop : Measurable fun φ : Field => φ 0 * φ x).aestronglyMeasurable).symm
    _ = twoPoint (cutLaw ε g lam R 0) x := congrArg (pairMoment · 0 x) h

/-- The six faces contribute equally. -/
private theorem sum_face_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (i : CubeFace) :
    ∑ x ∈ cube n, (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n i).reflect x)) * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ) =
      ∑ x ∈ cube n, (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n (0, 1)).reflect x)) *
        (faceDist n (0, 1) x : ℝ) ^ (-(3 / 2) : ℝ) := by
  refine sum_nbij' (toFirst i) (toFirst i) (fun x hx => toFirst_mem_cube hx) (fun x hx => toFirst_mem_cube hx) (fun x _ => toFirst_toFirst i x)
    (fun x _ => toFirst_toFirst i x) fun x _ => ?_
  rw [faceDist_toFirst, ← toFirst_reflect, twoPoint_toFirst hε hgb hR, twoPoint_toFirst hε hgb hR]

/-! ### The average -/

/-- The inequality of Step 2 with sums over the cube, for every value of the random set (line 1626). -/
private theorem indicator_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hT : HasTail (interactionKernel ε lam (cutKernel ε R)) C) {S : Finset Site} (hS : S ⊆ cube n) :
    (if (0 : Site) ∈ S then (1 : ℝ) else 0) ≤ (cutChi ε g lam R)⁻¹ * ∑ x ∈ cube n, cubeTwoPoint ε g lam R n S 0 x +
      ∑ x ∈ cube n, (∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * (if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) +
        ∑ i : CubeFace, 2 * C * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ) * cubeTwoPoint ε g lam R n S 0 x) := by
  have hJ0 := (TwoPointFold.isInteractionKernel_of_isCutoff hε lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))).2.1
  have hG (x : Site) := cubeTwoPoint_nonneg (n := n) hε hgb hR hS 0 x
  have hterm {x y : Site} (hy : y ∈ cube n \ {x}) :
      0 ≤ interactionKernel ε lam (cutKernel ε R) (x - y) * (if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) := by
    refine mul_nonneg (hJ0 _ fun e => (mem_sdiff.1 hy).2 (mem_singleton.2 (sub_eq_zero.1 e).symm)) ?_
    split_ifs
    exacts [le_rfl, hG x]
  have hq {x : Site} (hx : x ∈ cube n) (i : CubeFace) : 0 ≤ 2 * C * (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ) * cubeTwoPoint ε g lam R n S 0 x :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by exact_mod_cast zero_le_one.trans (one_le_faceDist hx i)) _)) (hG x)
  have hrow {x : Site} (hx : x ∈ cube n) := add_nonneg (sum_nonneg fun y hy => hterm (x := x) hy) (sum_nonneg fun i (_ : i ∈ univ) => hq hx i)
  have hχ0 := (inv_pos.2 (cutChi_pos hε hgb hR hχ)).le
  split_ifs with h0
  · refine (one_le_of_mem hε hgb hR hχ hT hS h0).trans (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hS fun x _ _ => hG x) hχ0) ?_)
    refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg hS fun x hx _ => hrow hx)
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · have hsub : cube n \ S ⊆ cube n \ {x} := sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.2 hx)
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hterm hy)
      rw [mul_sum]
      exact sum_congr rfl fun y hy => by rw [ite_eq_right (mem_sdiff.1 hy).2, mul_comm]
    · rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by ring
  · exact add_nonneg (mul_nonneg hχ0 (sum_nonneg fun x _ => hG x)) (sum_nonneg fun x hx => hrow hx)

end CubeSet

open CubeSet

/-- **Lemma 6.9, A test in a cube** (`l.bubble.cube`, line 1559). -/
theorem cubeTest : Phi44Eps.CubeTest.Stmt := by
  intro θ hθ
  obtain ⟨C₁, hC₁, hset⟩ := cubeRandomSet θ hθ
  obtain ⟨C₂, hC₂, htail⟩ := exists_hasTail
  refine ⟨C₁ + 6 * (8 * C₂ * C₁ + 2 * C₂), by positivity, fun ε hε hε5 g hg lam hlam R hR hχ hB => ?_⟩
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε5⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  obtain ⟨hex, h𝒮⟩ := hset ε hε hε5 g hg lam hlam R hR hχ hB
  refine ⟨hex, fun n hn => ?_⟩
  obtain ⟨𝒮, hP, h1, h2⟩ := h𝒮 n hn
  have hT := htail ε hε' lam R hR
  have hJ0 := (TwoPointFold.isInteractionKernel_of_isCutoff hε' lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))).2.1
  let G : Site → ℝ := twoPoint (cutLaw ε g lam R 0)
  let D (i : CubeFace) (x : Site) : ℝ := G x - G ((facePlane n i).reflect x)
  let q (i : CubeFace) (x : Site) : ℝ := (faceDist n i x : ℝ) ^ (-(3 / 2) : ℝ)
  let E (x : Site) : ℝ := 𝒮.expect fun S => cubeTwoPoint ε g lam R n S 0 x
  have hq {x : Site} (hx : x ∈ cube n) (i : CubeFace) : 0 ≤ q i x := Real.rpow_nonneg (by exact_mod_cast zero_le_one.trans (one_le_faceDist hx i)) _
  have hED {x : Site} (hx : x ∈ cube n) (i : CubeFace) : E x ≤ D i x := h1 x hx i
  have hE0 (x : Site) : 0 ≤ E x := CubeSet.expect_nonneg 𝒮 fun U hU => cubeTwoPoint_nonneg hε' hgb hR hU 0 x
  have hD {x : Site} (hx : x ∈ cube n) (i : CubeFace) : 0 ≤ D i x := (hE0 x).trans (hED hx i)
  have hEG {x : Site} (hx : x ∈ cube n) : E x ≤ G x :=
    (hED hx (0, 1)).trans (sub_le_self _ (twoPoint_cutLaw_nonneg hε' hgb hR _))
  have hχ0 := (inv_pos.2 (cutChi_pos hε' hgb hR hχ)).le
  -- the average over the random set
  have h3 : 𝒮.expect (fun S => if (0 : Site) ∈ S then 1 else 0) ≤ (cutChi ε g lam R)⁻¹ * ∑ x ∈ cube n, E x +
      ∑ x ∈ cube n, (∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * 𝒮.expect (fun S => if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) +
        ∑ i : CubeFace, 2 * C₂ * q i x * E x) := by
    refine (RandomSubset.expect_mono 𝒮 fun S hS => indicator_le hε' hgb hR hχ hC₂.le hT hS).trans_eq ?_
    simp only [expect_add, expect_mul, expect_sum, E, q]
  have h4 : 1 - C₁ * (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ 𝒮.expect (fun S => if (0 : Site) ∈ S then 1 else 0) := by
    have h5 := prob_not_mem 𝒮 (0 : Site)
    have h6 : 𝒮.expect (fun S => if (0 : Site) ∈ S then 1 else 0) + 𝒮.expect (fun S => if (0 : Site) ∈ S then 0 else 1) = 1 := by
      refine (expect_add 𝒮 _ _).symm.trans ((congrArg _ (funext fun S => ?_)).trans (RandomSubset.expect_const 𝒮 1))
      by_cases h : (0 : Site) ∈ S <;> simp [h]
    linarith
  -- the bounds of Step 1
  have h5 {x : Site} (hx : x ∈ cube n) :
      ∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * 𝒮.expect (fun S => if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) ≤
        ∑ i : CubeFace, 8 * C₂ * C₁ * (D i x * q i x) := by
    calc _ ≤ ∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * (C₁ * ∑ i : CubeFace, D i x * q i y) := by
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h2 x hx y (mem_sdiff.1 hy).1))
            (hJ0 _ fun e => (mem_sdiff.1 hy).2 (mem_singleton.2 (sub_eq_zero.1 e).symm))
          congr!
      _ = ∑ i : CubeFace, C₁ * D i x * ∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * q i y := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
      _ ≤ _ := by
          refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hT.sum_cube_le hC₂.le hJ0 hx i) (mul_nonneg hC₁.le (hD hx i))).trans_eq ?_
          simp only [q]
          ring
  have h6 : ∑ x ∈ cube n, (∑ y ∈ cube n \ {x}, interactionKernel ε lam (cutKernel ε R) (x - y) * 𝒮.expect (fun S => if y ∈ S then 0 else cubeTwoPoint ε g lam R n S 0 x) +
      ∑ i : CubeFace, 2 * C₂ * q i x * E x) ≤ 6 * (8 * C₂ * C₁ + 2 * C₂) * ∑ x ∈ cube n, D (0, 1) x * q (0, 1) x := by
    calc _ ≤ ∑ x ∈ cube n, ∑ i : CubeFace, (8 * C₂ * C₁ + 2 * C₂) * (D i x * q i x) := by
          refine sum_le_sum fun x hx => ?_
          have h7 : ∑ i : CubeFace, 2 * C₂ * q i x * E x ≤ ∑ i : CubeFace, 2 * C₂ * (D i x * q i x) := by
            refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hED hx i) (mul_nonneg (by positivity) (hq hx i))).trans_eq (by ring)
          refine (add_le_add (h5 hx) h7).trans_eq ?_
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ i : CubeFace, (8 * C₂ * C₁ + 2 * C₂) * ∑ x ∈ cube n, D i x * q i x := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ = ∑ _i : CubeFace, (8 * C₂ * C₁ + 2 * C₂) * ∑ x ∈ cube n, D (0, 1) x * q (0, 1) x :=
          sum_congr rfl fun i _ => congrArg _ (sum_face_eq hε' hgb hR i)
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int, nsmul_eq_mul]
          push_cast
          ring
  -- the printed form
  have h7 : ∑ x ∈ cube n, D (0, 1) x * q (0, 1) x =
      ∑ x ∈ cube n, (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    have h8 : (faceDist n (0, 1) x : ℝ) = (n : ℝ) - x 0 := by simp [faceDist]
    have h9 : (0 : ℝ) ≤ (n : ℝ) - x 0 := by
      rw [← h8]
      exact_mod_cast zero_le_one.trans (one_le_faceDist hx (0, 1))
    simp only [D, q, G]
    rw [h8, facePlane_reflect_zero, Real.rpow_neg h9]
    exact (div_eq_mul_inv _ _).symm
  have h8 : 0 ≤ ∑ x ∈ cube n, D (0, 1) x * q (0, 1) x := sum_nonneg fun x hx => mul_nonneg (hD hx _) (hq hx _)
  have h9 : (n : ℝ) ^ (-(3 / 2) : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg (Nat.cast_nonneg n) _
  have h10 : 0 ≤ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h11 : (cutChi ε g lam R)⁻¹ * ∑ x ∈ cube n, E x ≤ (cutChi ε g lam R)⁻¹ * ∑ x ∈ cube n, twoPoint (cutLaw ε g lam R 0) x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => hEG hx) hχ0
  rw [← h7, div_eq_mul_inv]
  rw [h9] at h4
  have h12 : 0 ≤ 6 * (8 * C₂ * C₁ + 2 * C₂) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := mul_nonneg (by positivity) h10
  have h13 := mul_nonneg hC₁.le h8
  rw [add_mul, add_mul]
  linarith

end Phi44Eps.Proofs
