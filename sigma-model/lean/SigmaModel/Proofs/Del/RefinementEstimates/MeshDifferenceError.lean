module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshTranslations
import Mathlib.Algebra.Order.Chebyshev

/-!
# DelRefinementEstimates: directional difference quotients
Compare an affine derivative with a quotient over several cells. This gives a
counting-norm proof of the gradient increment in P2:L4461–4464.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open MeasureTheory

private theorem nodal_telescope (u : ℤ × ℤ → Amb 3) (i : Fin 2) (p : ℤ × ℤ) (m : ℕ) :
    u (p+(m : ℤ) • meshStep i)-u p =
      ∑ j ∈ Finset.range m, meshDiff u i (p+(j : ℤ) • meshStep i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, meshDiff]
    push_cast
    rw [add_zsmul, one_zsmul, ← add_assoc]
    abel

/-- The second differences needed when looking ahead by m sites on two adjacent rows. -/
@[expose] def meshDifferenceStencil (m : ℕ) : Finset (ℕ × Fin 2 × Fin 2) :=
  (Finset.range (m+1)).product Finset.univ

/-- The local second differences in the forward difference estimate. -/
@[expose] noncomputable def meshDifferenceBudget (u : ℤ × ℤ → Amb 3) (i : Fin 2)
    (p : ℤ × ℤ) (m : ℕ) : ℝ :=
  ∑ t ∈ meshDifferenceStencil m,
    ‖meshDiff (meshDiff u i) t.2.2
      (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i))‖^2

private noncomputable def variation (u : ℤ × ℤ → Amb 3) (i : Fin 2)
    (p : ℤ × ℤ) (m : ℕ) : ℝ :=
  ∑ t ∈ meshDifferenceStencil m,
    ‖meshDiff (meshDiff u i) t.2.2
      (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i))‖

private theorem variation_budget (u : ℤ × ℤ → Amb 3) (i : Fin 2) (p : ℤ × ℤ) (m : ℕ) :
    variation u i p m ^ 2 ≤ 4*(m+1 : ℕ)*meshDifferenceBudget u i p m := by
  have hcard : (meshDifferenceStencil m).card = 4*(m+1) := by
    simp [meshDifferenceStencil, Fintype.card_prod]
    omega
  unfold variation meshDifferenceBudget
  exact (sq_sum_le_card_mul_sum_sq (s := meshDifferenceStencil m)).trans_eq (by
    rw [hcard, Nat.cast_mul, Nat.cast_ofNat])

private theorem nodal_path_le (u : ℤ × ℤ → Amb 3) (i : Fin 2) (p : ℤ × ℤ) {m t : ℕ}
    (ht : t ≤ m+1) (b c : Fin 2) :
    ‖meshDiff u i (p+(t : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i)) -
      meshDiff u i (p+(c.val : ℤ) • meshStep (1-i))‖ ≤ 2*variation u i p m := by
  let D := meshDiff u i
  let q := p+(b.val : ℤ) • meshStep (1-i)
  have htrans : ‖D q-D (p+(c.val : ℤ) • meshStep (1-i))‖ ≤ variation u i p m := by
    have hv : 0 ≤ variation u i p m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hh : ‖meshDiff D (1-i) p‖ ≤ variation u i p m := by
      unfold variation
      have hmem : (0,(0 : Fin 2),1-i) ∈ meshDifferenceStencil m := by
        simp [meshDifferenceStencil]
      have h := Finset.single_le_sum
        (f := fun t => ‖meshDiff D t.2.2
          (p+(t.1 : ℤ) • meshStep i+(t.2.1.val : ℤ) • meshStep (1-i))‖)
        (fun _ _ => norm_nonneg _) hmem
      simpa using h
    fin_cases b <;> fin_cases c <;>
      simp [q, meshDiff, norm_sub_rev] at * <;> assumption
  have hlong : ‖D (q+(t : ℤ) • meshStep i)-D q‖ ≤ variation u i p m := by
    rw [nodal_telescope]
    refine (norm_sum_le _ _).trans ?_
    let e : ℕ ↪ ℕ × Fin 2 × Fin 2 := ⟨fun j => (j,b,i), fun _ _ h => congrArg Prod.fst h⟩
    let T := (Finset.range t).map e
    have hsub : T ⊆ meshDifferenceStencil m := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp (show j ∈ (Finset.range t).map e from hj)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hk).trans_le ht), Finset.mem_univ _⟩
    unfold variation
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _))
    rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun j _ => ?_).le
    dsimp only [e, q]
    rw [add_right_comm]
    rfl
  rw [show p+(t : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i) =
      q+(t : ℤ) • meshStep i by dsimp [q]; abel]
  have h := dist_triangle (D (q+(t : ℤ) • meshStep i)) (D q)
    (D (p+(c.val : ℤ) • meshStep (1-i)))
  simp only [dist_eq_norm] at h
  linarith only [h, htrans, hlong]

private theorem nodal_mean_le (u : ℤ × ℤ → Amb 3) (i : Fin 2) (p : ℤ × ℤ) {m : ℕ}
    (hm : 0 < m) (a b c : Fin 2) :
    let q := p+(a.val : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i)
    let D := meshDiff u i (p+(c.val : ℤ) • meshStep (1-i))
    ‖(m : ℝ)⁻¹ • (u (q+(m : ℤ) • meshStep i)-u q)-D‖ ≤ 2*variation u i p m := by
  let q := p+(a.val : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i)
  let D := meshDiff u i (p+(c.val : ℤ) • meshStep (1-i))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  change ‖(m : ℝ)⁻¹ • (u (q+(m : ℤ) • meshStep i)-u q)-D‖ ≤ _
  rw [nodal_telescope]
  have he : (m : ℝ)⁻¹ • (∑ j ∈ Finset.range m, meshDiff u i (q+(j : ℤ) • meshStep i)) - D =
      (m : ℝ)⁻¹ • (∑ j ∈ Finset.range m, (meshDiff u i (q+(j : ℤ) • meshStep i)-D)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hm'.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm'.le)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hsum :
      ∑ j ∈ Finset.range m, ‖meshDiff u i (q+(j : ℤ) • meshStep i)-D‖ ≤
        (m : ℝ)*(2*variation u i p m) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range m, 2*variation u i p m := by
        refine Finset.sum_le_sum fun j hj => ?_
        have ht : a.val+j ≤ m+1 := by have := a.isLt; have := Finset.mem_range.mp hj; omega
        have he' : q+(j : ℤ) • meshStep i =
            p+((a.val+j : ℕ) : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i) := by
          dsimp [q]
          rw [add_zsmul]
          abel
        rw [he']
        exact nodal_path_le u i p ht b c
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul]

/-- The error of a directional quotient over m cells is controlled by the nodal
second differences on those cells. -/
theorem ae_mesh_difference_error {h : ℝ} (hh : 0 < h) (u : ℤ × ℤ → Amb 3)
    (i : Fin 2) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ z : E2 ∂volume,
      ‖fderiv ℝ (meshField h u) z (EuclideanSpace.single i 1) -
        (h*m)⁻¹ • (meshField h u (z+(h*m) • EuclideanSpace.single i 1) -
          meshField h u z)‖^2 ≤
      256*(m+1 : ℕ)*h⁻¹^2*meshDifferenceBudget u i (meshIndex h z) m := by
  filter_upwards [ae_mesh_derivative hh u] with z hz
  obtain ⟨c, hc⟩ : ∃ c : Fin 2,
      fderiv ℝ (meshField h u) z (EuclideanSpace.single i 1) =
        h⁻¹ • meshDiff u i (meshIndex h z+(c.val : ℤ) • meshStep (1-i)) := by
    rcases hz i with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  let p := meshIndex h z
  let D := meshDiff u i (p+(c.val : ℤ) • meshStep (1-i))
  let W := fun q : ℤ × ℤ => (m : ℝ)⁻¹ • (u (q+(m : ℤ) • meshStep i)-u q)-D
  have hW (a b : Fin 2) :
      ‖W (p+(a.val : ℤ) • meshStep i+(b.val : ℤ) • meshStep (1-i))‖ ≤
        2*variation u i p m := nodal_mean_le u i p hm a b c
  have hnorm := meshField_norm_le h W z
  have hnorm' : ‖meshField h W z‖ ≤ 8*variation u i p m := by
    have h0 := hW 0 0
    have h1 := hW 1 0
    have h2 := hW 0 1
    have h3 := hW 1 1
    fin_cases i <;> simp [meshStep, p, add_assoc, Prod.mk_add_mk] at h0 h1 h2 h3 ⊢ <;>
      dsimp only at hnorm <;> linarith only [hnorm, h0, h1, h2, h3]
  have he : (h*m)⁻¹ • (meshField h u (z+(h*m) • EuclideanSpace.single i 1) -
        meshField h u z) - h⁻¹ • D = h⁻¹ • meshField h W z := by
    rw [show (h*m : ℝ) = h*((m : ℤ) : ℝ) by simp, meshField_translate hh]
    dsimp [W]
    rw [meshField_sub, meshField_const, meshField_smul, meshField_sub]
    simp only [Int.cast_natCast, smul_sub, smul_smul, mul_inv]
  rw [hc, norm_sub_rev, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), mul_pow]
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm' 2).trans
    (show (8*variation u i p m)^2 ≤ 256*(m+1 : ℕ)*meshDifferenceBudget u i p m by
      rw [mul_pow]
      have h := mul_le_mul_of_nonneg_left (variation_budget u i p m) (by norm_num : 0 ≤ (8:ℝ)^2)
      convert h using 1
      ring)
  exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)

end SigmaModel.DelRefinementEstimates
