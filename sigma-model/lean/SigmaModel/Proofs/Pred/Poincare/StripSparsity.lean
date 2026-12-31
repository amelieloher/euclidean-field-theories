module

public import SigmaModel.Proofs.Pred.Poincare.StripSums

/-! CutStripSparsity, P2:L2392–2396, by summing normally to both cuts. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Poincare

private theorem exp_double (t : ℝ) : Real.exp (2 * t) = Real.exp t ^ 2 := by
  rw [two_mul, Real.exp_add, pow_two]

private theorem ball_strip_sum {R : ℕ} [NeZero R] (x : Site R R) (l : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (∑ z ∈ ball x l, Real.exp (-a * cutDistance z)) ≤
      4 * (2 * l + 1 : ℕ) * (1 + 1 / a) := by
  classical
  let w (z : ZMod R) := Real.exp (-a * z.valMinAbs.natAbs)
  let s (v : ZMod R) := (Finset.range (2 * l + 1)).image
    (fun k : ℕ => v - (l : ZMod R) + (k : ZMod R))
  have hcard (v : ZMod R) : (s v).card ≤ 2 * l + 1 := by
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hsub : ball x l ⊆ (s x.1) ×ˢ (s x.2) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp hk
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨k.1, hk1, rfl⟩,
        Finset.mem_image.mpr ⟨k.2, hk2, rfl⟩⟩
  have hpoint (z : Site R R) : Real.exp (-a * cutDistance z) ≤ w z.1 + w z.2 := by
    simp only [cutDistance, siteDist, sub_zero, sub_self, ZMod.valMinAbs_zero,
      Int.natAbs_zero, add_zero, zero_add]
    rcases le_total z.1.valMinAbs.natAbs z.2.valMinAbs.natAbs with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hw (v : ZMod R) : ∑ z ∈ s v, w z ≤ 2 * (1 + 1 / a) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Real.exp_nonneg _).trans (axis_exp_sum ha)
  have hsum₁ : (∑ z ∈ (s x.1) ×ˢ (s x.2), w z.1) ≤
      (2 * l + 1 : ℕ) * (2 * (1 + 1 / a)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul (by exact_mod_cast hcard x.2) (hw x.1)
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
  have hsum₂ : (∑ z ∈ (s x.1) ×ˢ (s x.2), w z.2) ≤
      (2 * l + 1 : ℕ) * (2 * (1 + 1 / a)) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul (by exact_mod_cast hcard x.1) (hw x.2)
      (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (by positivity)
  calc
    _ ≤ ∑ z ∈ ball x l, (w z.1 + w z.2) :=
      Finset.sum_le_sum fun z _ => hpoint z
    _ ≤ ∑ z ∈ (s x.1) ×ˢ (s x.2), (w z.1 + w z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
        dsimp [w]; positivity
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

private theorem strip_weight_square {R : ℕ} [NeZero R] (x : Site R R)
    {L l : ℕ} (hL : 1 ≤ L) (hl : 1 ≤ l) {α D : ℝ} (hα : 0 < α) (_hD : 0 ≤ D) :
    (∑ z ∈ ball x l, stripWeight L α D z ^ 2) ≤
      (24 * (1 + 1 / (2 * α))) * (L + D ^ 2) * l := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 := ball_strip_sum x l (a := 2 * α / L) (by positivity)
  have h2 := ball_strip_sum x l (a := 2 * α) (by positivity)
  have hconst : 1 + 1 / (2 * α / L) ≤ (L : ℝ) * (1 + 1 / (2 * α)) := by
    rw [one_div, inv_div]
    rw [mul_add, mul_one, mul_one_div]
    nlinarith
  have hside : ((2 * l + 1 : ℕ) : ℝ) ≤ 3 * l := by push_cast; linarith
  have hp1 : (∑ z ∈ ball x l, Real.exp (-(2 * α / L) * cutDistance z)) ≤
      12 * (1 + 1 / (2 * α)) * L * l := by
    refine h1.trans ?_
    calc
      _ ≤ 4 * (3 * (l : ℝ)) * (L * (1 + 1 / (2 * α))) := by gcongr
      _ = _ := by ring
  have hp2 : (∑ z ∈ ball x l, Real.exp (-(2 * α) * cutDistance z)) ≤
      12 * (1 + 1 / (2 * α)) * l := by
    refine h2.trans ?_
    calc
      _ ≤ 4 * (3 * (l : ℝ)) * (1 + 1 / (2 * α)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ z ∈ ball x l, (2 * Real.exp (-(2 * α / L) * cutDistance z) +
          2 * D ^ 2 * Real.exp (-(2 * α) * cutDistance z)) := by
      apply Finset.sum_le_sum
      intro z _
      unfold stripWeight
      rw [show -(2 * α / L) * (cutDistance z : ℝ) =
          2 * (-α * cutDistance z / L) by ring,
        show -(2 * α) * (cutDistance z : ℝ) = 2 * (-α * cutDistance z) by ring,
        exp_double, exp_double]
      nlinarith [sq_nonneg (Real.exp (-α * cutDistance z / L) -
        D * Real.exp (-α * cutDistance z))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 2 * D ^ 2 by positivity)
      nlinarith

theorem CutStripSparsity.proof : CutStripSparsity.Stmt := by
  intro α hα
  refine ⟨24 * (1 + 1 / (2 * α)), by positivity, ?_⟩
  intro g hg A D csp rate hA hD hcsp hrate K Kbar hstrip x l hl _
  have hL : 1 ≤ g.L := by have := hg.2.1; omega
  have hLpos : 0 < (g.L : ℝ) := by exact_mod_cast (by omega : 0 < g.L)
  have hrow (z : g.X) : (⨆ y, Real.exp (2 * csp * siteDist z y) *
      |K z y - Kbar z y| ^ 2) ≤ (A / g.L) ^ 2 * stripWeight g.L α D z ^ 2 := by
    apply ciSup_le
    intro y
    have hn : 0 ≤ A / g.L * stripWeight g.L α D z := by
      unfold stripWeight; positivity
    calc
      _ ≤ Real.exp (2 * csp * siteDist z y) *
          (A / g.L * stripWeight g.L α D z * Real.exp (-rate * siteDist z y)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hstrip z y) 2) (Real.exp_nonneg _)
      _ = (A / g.L) ^ 2 * stripWeight g.L α D z ^ 2 *
          Real.exp (2 * csp * siteDist z y + 2 * (-rate * siteDist z y)) := by
        rw [Real.exp_add, exp_double]
        ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        apply Real.exp_le_one_iff.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hrate)
          (Nat.cast_nonneg (siteDist z y) : 0 ≤ (siteDist z y : ℝ))]
  calc
    _ ≤ ∑ z ∈ ball x l, (A / g.L) ^ 2 * stripWeight g.L α D z ^ 2 :=
      Finset.sum_le_sum fun z _ => hrow z
    _ = (A / g.L) ^ 2 * ∑ z ∈ ball x l, stripWeight g.L α D z ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (A / g.L) ^ 2 * (24 * (1 + 1 / (2 * α)) * (g.L + D ^ 2) * l) :=
      mul_le_mul_of_nonneg_left (strip_weight_square x hL hl hα hD) (sq_nonneg _)
    _ = _ := by ring

end SigmaModel



