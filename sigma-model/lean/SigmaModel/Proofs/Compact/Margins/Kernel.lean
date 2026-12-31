module

public import SigmaModel.Proofs.Compact.Margins.Grid
public import SigmaModel.Proofs.Compact.Margins.Distance

/-! Cut-grid exponential row and column bounds for P2:L1156–1158. -/

public section

namespace SigmaModel.CompactMargins
open Compact Bg Bg.PathGeometry

theorem input_exp_row (g : Grid) {c : ℝ} (hc : 0 < c) (j : Bond g.fine) :
    ∑ e : Bond g.coarse, Real.exp (-c * g.inputDistance (.inl j) e) ≤ 8 * expMass c := by
  have h (e : Bond g.coarse) :
      Real.exp (-c * g.inputDistance (.inl j) e) ≤
        Real.exp (-c * bondDistance (g.index j.1) e) +
          Real.exp (-c * bondDistance (g.index j.tip) e) := by
    simp only [Grid.inputDistance]
    rcases le_total (bondDistance (g.index j.1) e) (bondDistance (g.index j.tip) e) with h | h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [bond_exp_sum hc (g.index j.1), bond_exp_sum hc (g.index j.tip)]

theorem index_bond_step (g : Grid) (hg : g.Legal) (j : Bond g.fine) :
    siteDist (g.index j.1) (g.index j.tip) ≤ 1 :=
  (index_dist g hg _ _).trans (dist_step_le j)

theorem input_distance_start (g : Grid) (hg : g.Legal)
    (j : Bond g.fine) (e : Bond g.coarse) :
    bondDistance (g.index j.1) e ≤ g.inputDistance (.inl j) e + 1 := by
  simp only [Grid.inputDistance]
  rcases le_total (bondDistance (g.index j.1) e) (bondDistance (g.index j.tip) e) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]
    have h₁ := bondDistance_triangle (g.index j.1) (g.index j.tip) e
    have h₂ := index_bond_step g hg j
    omega

theorem input_distance_transfer (g : Grid) (hg : g.Legal)
    (x : g.X) (j : Bond g.fine) (e : Bond g.coarse) :
    bondDistance (g.index x) e ≤ bondDistance x j + g.inputDistance (.inl j) e + 2 := by
  have h₁ := bondDistance_triangle (g.index x) (g.index j.1) e
  have h₂ := index_dist g hg x j.1
  have h₃ := site_dist_tip x j
  have h₄ := input_distance_start g hg j e
  omega

private theorem sum_index_le (g : Grid) (hg : g.Legal) (f : g.Y → ℝ)
    (hf : ∀ Y, 0 ≤ f Y) :
    ∑ x : g.X, f (g.index x) ≤ (g.L + 1 : ℝ) ^ 2 * ∑ Y, f Y := by
  classical
  calc
    _ = ∑ Y : g.Y, ∑ x ∈ g.block Y, f (g.index x) := by
      symm
      exact Finset.sum_fiberwise Finset.univ g.index (fun x => f (g.index x))
    _ = ∑ Y : g.Y, (g.block Y).card * f Y := by
      apply Finset.sum_congr rfl
      intro Y _
      calc
        _ = ∑ x ∈ g.block Y, f Y := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Y _
      apply mul_le_mul_of_nonneg_right _ (hf Y)
      exact_mod_cast block_card g hg Y

/-- Weighted column sum of the exponential input-distance kernel. -/
theorem input_exp_column (g : Grid) (hg : g.Legal) {c : ℝ} (hc : 0 < c)
    (e : Bond g.coarse) :
    ∑ j : Bond g.fine, Real.exp (-c * g.inputDistance (.inl j) e) ≤
      8 * Real.exp (2 * c) * expMass c * (g.L : ℝ) ^ 2 := by
  have h (j : Bond g.fine) :
      Real.exp (-c * g.inputDistance (.inl j) e) ≤
        Real.exp (2 * c) * Real.exp (-c * siteDist (g.index j.1) e.1) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₁ := input_distance_start g hg j e
    have h₂ := site_dist_tip (g.index j.1) e
    have h₃ : (siteDist (g.index j.1) e.1 : ℝ) ≤
        g.inputDistance (.inl j) e + 2 := by exact_mod_cast (show _ ≤ _ + 2 by omega)
    nlinarith
  have hl : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
  have hm := expMass_pos hc
  calc
    _ ≤ ∑ j : Bond g.fine, Real.exp (2 * c) *
        Real.exp (-c * siteDist (g.index j.1) e.1) := Finset.sum_le_sum fun j _ => h j
    _ = 2 * Real.exp (2 * c) * ∑ x : g.X, Real.exp (-c * siteDist (g.index x) e.1) := by
      change (∑ j : g.X × Fin 2, Real.exp (2 * c) *
        Real.exp (-c * siteDist (g.index j.1) e.1)) = _
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ ≤ 2 * Real.exp (2 * c) * ((g.L + 1 : ℝ) ^ 2 *
        ∑ Y : g.Y, Real.exp (-c * siteDist Y e.1)) := by
      gcongr
      exact sum_index_le g hg (fun Y => Real.exp (-c * siteDist Y e.1))
        (fun _ => Real.exp_nonneg _)
    _ ≤ 2 * Real.exp (2 * c) * ((g.L + 1 : ℝ) ^ 2 * expMass c) := by
      gcongr
      simp_rw [PathGeometry.dist_comm _ e.1]
      exact site_exp_sum hc e.1
    _ ≤ _ := by
      have hs : ((g.L : ℝ) + 1) ^ 2 ≤ 4 * (g.L : ℝ) ^ 2 := by nlinarith
      have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hm.le)
        (show 0 ≤ 2 * Real.exp (2 * c) by positivity)
      linarith

noncomputable def transferMass (c : ℝ) : ℝ :=
  Real.exp 2 * 8 * Real.exp c * expMass (c / 2)

theorem transferMass_pos {c : ℝ} (hc : 0 < c) : 0 < transferMass c := by
  unfold transferMass
  have := expMass_pos (half_pos hc)
  positivity

theorem weighted_input_column (g : Grid) (hg : g.Legal) {c rate : ℝ}
    (hc : 0 < c) (hr : 0 < rate) (hr₁ : rate < 1) (hcr : rate < c / 2)
    (x : g.X) (e : Bond g.coarse) :
    ∑ j : Bond g.fine, Real.exp (-rate * bondDistance x j) *
      Real.exp (-c * g.inputDistance (.inl j) e) ≤
      transferMass c * (g.L : ℝ) ^ 2 * Real.exp (-rate * bondDistance (g.index x) e) := by
  have h (j : Bond g.fine) :
      Real.exp (-rate * bondDistance x j) * Real.exp (-c * g.inputDistance (.inl j) e) ≤
        Real.exp 2 * Real.exp (-rate * bondDistance (g.index x) e) *
          Real.exp (-(c / 2) * g.inputDistance (.inl j) e) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hd : (bondDistance (g.index x) e : ℝ) ≤
        bondDistance x j + g.inputDistance (.inl j) e + 2 :=
      by exact_mod_cast input_distance_transfer g hg x j e
    nlinarith [mul_le_mul_of_nonneg_left hd hr.le,
      mul_nonneg (sub_nonneg.mpr hcr.le)
        (show 0 ≤ (g.inputDistance (.inl j) e : ℝ) by positivity)]
  calc
    _ ≤ ∑ j : Bond g.fine, Real.exp 2 * Real.exp (-rate * bondDistance (g.index x) e) *
          Real.exp (-(c / 2) * g.inputDistance (.inl j) e) := Finset.sum_le_sum fun j _ => h j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (input_exp_column g hg (half_pos hc) e)
        (show 0 ≤ Real.exp 2 * Real.exp (-rate * bondDistance (g.index x) e) by positivity)
      unfold transferMass
      rw [show 2 * (c / 2) = c by ring] at hh
      linarith

theorem weighted_transfer (g : Grid) (hg : g.Legal) {c rate : ℝ}
    (hc : 0 < c) (hr : 0 < rate) (hr₁ : rate < 1) (hcr : rate < c / 2)
    (x : g.X) (t : Bond g.coarse → ℝ) (ht : ∀ e, 0 ≤ t e) :
    ∑ j : Bond g.fine, Real.exp (-rate * bondDistance x j) *
      (∑ e : Bond g.coarse, Real.exp (-c * g.inputDistance (.inl j) e) * t e) ≤
      transferMass c * (g.L : ℝ) ^ 2 *
        ∑ e : Bond g.coarse, Real.exp (-rate * bondDistance (g.index x) e) * t e := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_right (weighted_input_column g hg hc hr hr₁ hcr x e) (ht e)

end SigmaModel.CompactMargins
