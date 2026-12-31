module

public import SigmaModel.Statements.Cost.Budget

/-! Boundary strip counts for the two endpoints in L4972–L4982. -/

public section

namespace SigmaModel

namespace CostBudget

/-- A square translated by an integer displacement can lose sites only in its boundary strips. -/
theorem square_crossings {R S : ℕ} (o : Site R R) (z w : ℤ) (d : ℕ)
    (hz : z.natAbs ≤ d) (hw : w.natAbs ≤ d) :
    ((square o S).filter fun x => x + ((z : ZMod R), (w : ZMod R)) ∉ square o S).card
      ≤ 4 * S * d := by
  classical
  let T := Finset.range d ∪ Finset.Ico (S - d) S
  let f : ℕ × ℕ → Site R R := fun p => o + ((p.1 : ZMod R), (p.2 : ZMod R))
  have hT : T.card ≤ 2 * d := by
    calc
      T.card ≤ (Finset.range d).card + (Finset.Ico (S - d) S).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * d := by rw [Finset.card_range, Nat.card_Ico]; omega
  have hsub : ((square o S).filter fun x =>
      x + ((z : ZMod R), (w : ZMod R)) ∉ square o S) ⊆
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
    have hwj : 0 ≤ (j : ℤ) + w := by omega
    have hzi' : ((i : ℤ) + z).toNat < S := by omega
    have hwj' : ((j : ℤ) + w).toNat < S := by omega
    refine Finset.mem_image.mpr ⟨(((i : ℤ) + z).toNat, ((j : ℤ) + w).toNat),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hzi', Finset.mem_range.mpr hwj'⟩, ?_⟩
    have e₁ : ((((i : ℤ) + z).toNat : ℕ) : ZMod R) = (i : ZMod R) + z := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hzi, Int.cast_add, Int.cast_natCast]
    have e₂ : ((((j : ℤ) + w).toNat : ℕ) : ZMod R) = (j : ZMod R) + w := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hwj, Int.cast_add, Int.cast_natCast]
    change o + (_, _) = (o + (_, _)) + (_, _)
    rw [e₁, e₂, add_assoc]
    rfl
  calc
    _ ≤ (((T ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ T)).image f).card :=
      Finset.card_le_card hsub
    _ ≤ ((T ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ T)).card := Finset.card_image_le
    _ ≤ (T ×ˢ Finset.range S).card + (Finset.range S ×ˢ T).card :=
      Finset.card_union_le _ _
    _ ≤ 4 * S * d := by
      simp only [Finset.card_product, Finset.card_range]
      nlinarith [Nat.mul_le_mul_right S hT]

end CostBudget

theorem CostFixedCrossings.proof : CostFixedCrossings.Stmt := by
  intro R s _ _ _ _ o y u
  let a := screenVertex o s (screenOwner (R / s) (R / s) o s y)
  let d := siteMaxDist 0 u
  have h₁ : u.1.valMinAbs.natAbs ≤ d := by
    simp [d, siteMaxDist, ZMod.natAbs_valMinAbs_neg]
  have h₂ : u.2.valMinAbs.natAbs ≤ d := by
    simp [d, siteMaxDist, ZMod.natAbs_valMinAbs_neg]
  change ((square a s).filter fun x => x + u ∉ square a s).card ≤ 4 * s * d ∧
    ((square a s).filter fun x => x - u ∉ square a s).card ≤ 4 * s * d
  constructor
  · simpa only [ZMod.coe_valMinAbs, Prod.mk.eta] using
      CostBudget.square_crossings a u.1.valMinAbs u.2.valMinAbs d h₁ h₂
  · have hn₁ : (-u.1.valMinAbs).natAbs ≤ d := by simpa using h₁
    have hn₂ : (-u.2.valMinAbs).natAbs ≤ d := by simpa using h₂
    have e : (-u.1, -u.2) = -u := rfl
    simpa only [Int.cast_neg, ZMod.coe_valMinAbs, e, sub_eq_add_neg] using
      CostBudget.square_crossings a (-u.1.valMinAbs) (-u.2.valMinAbs) d hn₁ hn₂

end SigmaModel
