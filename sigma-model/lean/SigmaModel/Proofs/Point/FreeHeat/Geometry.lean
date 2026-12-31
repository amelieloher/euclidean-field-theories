module

public import SigmaModel.Statements.Point.Limit

/-! Crossing-bond geometry for PointFreeMarginal and PointFreeHeatApprox
(L7400, L7458–L7463; survey §3.3). -/

public section

namespace SigmaModel.FreeHeat

/-- A square loses at most four side lengths of sites under a unit coordinate translation,
including for wrapped squares and for zero periods. -/
theorem square_crossings {t w S : ℕ} (o : Site t w) (z v : ℤ)
    (hz : z.natAbs ≤ 1) (hv : v.natAbs ≤ 1) :
    ((square o S).filter fun x => x + ((z : ZMod t), (v : ZMod w)) ∉ square o S).card
      ≤ 4 * S := by
  classical
  let T := Finset.range 1 ∪ Finset.Ico (S - 1) S
  let f : ℕ × ℕ → Site t w := fun p => o + ((p.1 : ZMod t), (p.2 : ZMod w))
  have hT : T.card ≤ 2 := by
    calc
      T.card ≤ (Finset.range 1).card + (Finset.Ico (S - 1) S).card :=
        Finset.card_union_le _ _
      _ ≤ 2 := by rw [Finset.card_range, Nat.card_Ico]; omega
  have hsub : ((square o S).filter fun x =>
      x + ((z : ZMod t), (v : ZMod w)) ∉ square o S) ⊆
      (((T ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ T)).image f) := by
    intro x hx
    obtain ⟨hx, hout⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
    by_cases hiT : i ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hiT, hj⟩)
    by_cases hjT : j ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hi, hjT⟩)
    exfalso
    apply hout
    simp only [T, Finset.mem_union, Finset.mem_range, Finset.mem_Ico, not_or] at hiT hjT
    rw [Finset.mem_range] at hi hj
    have hzi : 0 ≤ (i : ℤ) + z := by omega
    have hvj : 0 ≤ (j : ℤ) + v := by omega
    have hzi' : ((i : ℤ) + z).toNat < S := by omega
    have hvj' : ((j : ℤ) + v).toNat < S := by omega
    refine Finset.mem_image.mpr ⟨(((i : ℤ) + z).toNat, ((j : ℤ) + v).toNat),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hzi', Finset.mem_range.mpr hvj'⟩, ?_⟩
    have e₁ : ((((i : ℤ) + z).toNat : ℕ) : ZMod t) = (i : ZMod t) + z := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hzi, Int.cast_add, Int.cast_natCast]
    have e₂ : ((((j : ℤ) + v).toNat : ℕ) : ZMod w) = (j : ZMod w) + v := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hvj, Int.cast_add, Int.cast_natCast]
    change o + (_, _) = (o + (_, _)) + (_, _)
    rw [e₁, e₂, add_assoc]
    rfl
  calc
    _ ≤ (((T ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ T)).image f).card :=
      Finset.card_le_card hsub
    _ ≤ ((T ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ T)).card := Finset.card_image_le
    _ ≤ (T ×ˢ Finset.range S).card + (Finset.range S ×ˢ T).card :=
      Finset.card_union_le _ _
    _ ≤ 4 * S := by
      simp only [Finset.card_product, Finset.card_range]
      nlinarith [Nat.mul_le_mul_right S hT]

open scoped InnerProductSpace

private theorem crossing_sum {t w S : ℕ} (o : Site t w) (z v : ℤ)
    (hz : z.natAbs ≤ 1) (hv : v.natAbs ≤ 1) :
    (∑ x : square o S, if (x : Site t w) + ((z : ZMod t), (v : ZMod w)) ∉
      square o S then (1 : ℝ) else 0) ≤ 4 * S := by
  classical
  rw [← Finset.sum_subtype (square o S) (fun _ => Iff.rfl)
    (fun x => if x + ((z : ZMod t), (v : ZMod w)) ∉ square o S then (1 : ℝ) else 0),
    Finset.sum_boole]
  exact_mod_cast square_crossings o z v hz hv

/-- The interaction with the exterior of a square costs at most sixteen side lengths
in the sum of absolute scalar products. -/
theorem exterior_energy_bound {n t w S : ℕ} (o : Site t w)
    (η : Config (Site t w) n) (q : Config (square o S) n) :
    |∑ x : square o S, inner ℝ (Bg.exteriorField (square o S) η x) (q x : Amb n)| ≤
      16 * S := by
  classical
  let Q := square o S
  have hn (x : Site t w) (y : Q) :
      |inner ℝ (η x : Amb n) (q y : Amb n)| ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp (η x).property,
      mem_sphere_zero_iff_norm.mp (q y).property] using
      abs_real_inner_le_norm (η x : Amb n) (q y : Amb n)
  have hplus (i : Fin 2) :
      (∑ x : Q, if (x : Site t w) + step t w i ∉ Q then (1 : ℝ) else 0) ≤
      4 * S := by
    fin_cases i
    · convert crossing_sum (S := S) o 1 0 (by decide) (by decide) using 1
      simp only [Q, step, Int.cast_one, Int.cast_zero]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (x : Site t w) + (1, 0) ∈ square o S <;> simp [hx]
    · convert crossing_sum (S := S) o 0 1 (by decide) (by decide) using 1
      simp [Q, step]
  have hminus (i : Fin 2) :
      (∑ x : Q, if (x : Site t w) - step t w i ∉ Q then (1 : ℝ) else 0) ≤
      4 * S := by
    fin_cases i
    · convert crossing_sum (S := S) o (-1) 0 (by decide) (by decide) using 1
      simp [Q, step, sub_eq_add_neg]
    · convert crossing_sum (S := S) o 0 (-1) (by decide) (by decide) using 1
      simp [Q, step, sub_eq_add_neg]
  change |∑ x : Q, inner ℝ (Bg.exteriorField Q η x) (q x : Amb n)| ≤ _
  simp only [Bg.exteriorField, sum_inner, inner_add_left]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 2, ((∑ x : Q, if (x : Site t w) + step t w i ∉ Q then
        (1 : ℝ) else 0) + ∑ x : Q, if (x : Site t w) - step t w i ∉ Q then
        (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      refine (abs_add_le _ _).trans ?_
      apply add_le_add
      · by_cases h : (x : Site t w) + step t w i ∈ Q
        · simp [h]
        · simpa [h] using hn ((x : Site t w) + step t w i) x
      · by_cases h : (x : Site t w) - step t w i ∈ Q
        · simp [h]
        · simpa [h] using hn ((x : Site t w) - step t w i) x
    _ ≤ ∑ _i : Fin 2, (4 * (S : ℝ) + 4 * S) :=
      Finset.sum_le_sum fun i _ => add_le_add (hplus i) (hminus i)
    _ = _ := by simp; ring

end SigmaModel.FreeHeat
