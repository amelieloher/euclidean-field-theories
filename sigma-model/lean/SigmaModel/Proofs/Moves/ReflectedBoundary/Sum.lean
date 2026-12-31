module

public import SigmaModel.Proofs.Moves.ReflectedBoundary.Center
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Summation of the boundary and centred increments (P2:L1230–1239)
-/

@[expose] public section

namespace SigmaModel.CompactBoundary

open Compact CompactLocalCentres Bg.PathGeometry

noncomputable section

variable {R n m k W : ℕ} [NeZero R]

def majorant (C agr : ℝ) (s₀ : ℕ) : ℝ :=
  8 * C * Real.exp (agr * s₀) * Real.exp (2 * agr)

private theorem radius_majorant {C agr f : ℝ} {s₀ s d : ℕ}
    (hC : 0 ≤ C) (ha : 0 ≤ agr) (hd : d ≤ 4 * s + 8)
    (hf : |f| ≤ 4 * errorBudget C agr s₀ s) :
    |f| ≤ majorant C agr s₀ * Real.exp (-(agr / 4) * d) := by
  have hd' : (d : ℝ) ≤ 4 * s + 8 := by exact_mod_cast hd
  have h := Real.exp_le_exp.mpr (show -agr * s ≤ 2 * agr - agr / 4 * d by nlinarith)
  calc
    _ ≤ _ := hf
    _ = (8 * C * Real.exp (agr * s₀)) * Real.exp (-agr * s) := by
      unfold errorBudget; ring
    _ ≤ (8 * C * Real.exp (agr * s₀)) * Real.exp (2 * agr - agr / 4 * d) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; unfold majorant; ring

private theorem crude_budget {C agr f : ℝ} {s₀ : ℕ} (hC : 0 ≤ C) (ha : 0 ≤ agr)
    (hf : |f| ≤ 6 * C) : |f| ≤ 4 * errorBudget C agr s₀ 0 := by
  have h := Real.one_le_exp_iff.mpr (show 0 ≤ agr * s₀ by positivity)
  unfold errorBudget
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hC (sub_nonneg.mpr h)]

private theorem combine_majorants {B a f : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (d e : ℕ)
    (h₁ : |f| ≤ B * Real.exp (-(a / 4) * d))
    (h₂ : |f| ≤ B * Real.exp (-(a / 4) * e)) :
    |f| ≤ B * Real.exp (-(a / 8) * (d + e : ℕ)) := by
  rcases le_total d e with h | h
  · have h' : (d : ℝ) ≤ e := by exact_mod_cast h
    refine h₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    push_cast
    nlinarith
  · have h' : (e : ℝ) ≤ d := by exact_mod_cast h
    refine h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    push_cast
    nlinarith

variable {G : Config (Site R R) n → ℝ} {τ C c agr : ℝ} {s₀ : ℕ}
    (H : EnergyBounds G τ C c agr s₀) (P : BoundaryRead τ R n m k W)

include H

private theorem local_radius (j : Fin 2) (z : Site R R) (b : ZMod R)
    (hb : ∀ i ∈ (P.A j).marks, (b - axis z j).valMinAbs.natAbs ≤
      (i - axis z j).valMinAbs.natAbs) :
    |localPart G P z| ≤ majorant C agr s₀ *
      Real.exp (-(agr / 4) * (b - axis z j).valMinAbs.natAbs) := by
  let d := (b - axis z j).valMinAbs.natAbs
  by_cases hd : d = 0
  · exact radius_majorant H.Cpos.le H.apos.le (s := 0) (by omega : d ≤ 4*0+8)
      (crude_budget H.Cpos.le H.apos.le (localPart_bound H P z))
  · have hfar (i : ZMod R) (hi : i ∈ (P.A j).marks) :
        d - 1 < (i - axis z j).valMinAbs.natAbs := by
      have h := hb i hi
      omega
    exact radius_majorant H.Cpos.le H.apos.le (by omega : d ≤ 4 * (d - 1) + 8)
      (localPart_small H P j z (d - 1) hfar)

private theorem center_other_radius (j : Fin 2) (z : Site R R) (b : ZMod R)
    (hb : ∀ i ∈ (P.A (other j)).marks, (b - axis z (other j)).valMinAbs.natAbs ≤
      (i - axis z (other j)).valMinAbs.natAbs) :
    |centeredChange G P j z| ≤ majorant C agr s₀ *
      Real.exp (-(agr / 4) * (b - axis z (other j)).valMinAbs.natAbs) := by
  let d := (b - axis z (other j)).valMinAbs.natAbs
  by_cases hd : d = 0
  · exact radius_majorant H.Cpos.le H.apos.le (s := 0) (by omega : d ≤ 4*0+8)
      (crude_budget H.Cpos.le H.apos.le ((centeredChange_bound H P j z).trans (by
        linarith [H.Cpos])))
  · have hfar (i : ZMod R) (hi : i ∈ (P.A (other j)).marks) :
        d - 1 < (i - axis z (other j)).valMinAbs.natAbs := by
      have h := hb i hi
      omega
    exact radius_majorant H.Cpos.le H.apos.le (by omega : d ≤ 4 * (d - 1) + 8)
      (centeredChange_other_small H P j z (d - 1) hfar)

private theorem center_cut_radius (j : Fin 2) (z : Site R R) :
    |centeredChange G P j z| ≤ majorant C agr s₀ *
      Real.exp (-(agr / 4) * (0 - axis z j).valMinAbs.natAbs) := by
  let u := (axis z j).val
  let b := min u (R - 1 - u)
  let d := (0 - axis z j).valMinAbs.natAbs
  have hu := ZMod.val_lt (axis z j)
  have he : d = min u (R - u) := by
    dsimp [d, u]
    rw [zero_sub, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min]
  have hd : d ≤ b + 1 := by omega
  by_cases hb : b < 4
  · exact radius_majorant H.Cpos.le H.apos.le (s := 0) (by omega : d ≤ 4*0+8)
      (crude_budget H.Cpos.le H.apos.le ((centeredChange_bound H P j z).trans (by
        linarith [H.Cpos])))
  · let s := b / 4
    have hc := centeredChange_cut_small H P j z s (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have hC := H.Cpos
    have hbudget : 0 ≤ errorBudget C agr s₀ s := by unfold errorBudget; positivity
    exact radius_majorant H.Cpos.le H.apos.le (by omega : d ≤ 4*s+8)
      (hc.trans (by linarith))

private theorem local_mark_majorant (z : Site R R) :
    ∃ y ∈ (P.A 0).marks ×ˢ (P.A 1).marks, |localPart G P z| ≤
      majorant C agr s₀ * Real.exp (-(agr / 8) * siteDist y z) := by
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (P.A 0).marks
    (fun i => (i - z.1).valMinAbs.natAbs) (P.A 0).marks_nonempty
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (P.A 1).marks
    (fun i => (i - z.2).valMinAbs.natAbs) (P.A 1).marks_nonempty
  refine ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
  have hC := H.Cpos
  have h₀ := local_radius H P 0 z a hamin
  have h₁ := local_radius H P 1 z b hbmin
  exact combine_majorants (by unfold majorant; positivity) H.apos.le _ _ h₀ h₁

private theorem centered_mark_majorant (j : Fin 2) (z : Site R R) :
    ∃ y ∈ (if j = 0 then {0} ×ˢ (P.A 1).marks else (P.A 0).marks ×ˢ {0}),
      |centeredChange G P j z| ≤
        majorant C agr s₀ * Real.exp (-(agr / 8) * siteDist y z) := by
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (P.A (other j)).marks
    (fun i => (i - axis z (other j)).valMinAbs.natAbs) (P.A (other j)).marks_nonempty
  have h₀ := center_cut_radius H P j z
  have h₁ := center_other_radius H P j z b hbmin
  have hC := H.Cpos
  have hB : 0 ≤ majorant C agr s₀ := by unfold majorant; positivity
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · refine ⟨(0,b), by simp [other] at hb ⊢; exact hb, ?_⟩
    exact combine_majorants hB H.apos.le _ _ h₀ h₁
  · refine ⟨(b,0), by simp [other] at hb ⊢; exact hb, ?_⟩
    exact combine_majorants hB H.apos.le _ _ h₁ h₀

omit H in
/-- Summing a sitewise majorant selected from a finite set of centres. -/
theorem sum_selected_exponential {B a M : ℝ} (hB : 0 ≤ B)
    (E : Finset (Site R R)) (f : Site R R → ℝ)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-a * siteDist y z) ≤ M)
    (hf : ∀ z, ∃ y ∈ E, |f z| ≤ B * Real.exp (-a * siteDist y z)) :
    ∑ z, |f z| ≤ B * E.card * M := by
  calc
    _ ≤ ∑ z, B * ∑ y ∈ E, Real.exp (-a * siteDist y z) := by
      apply Finset.sum_le_sum
      intro z _
      obtain ⟨y, hy, h⟩ := hf z
      exact h.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun y => Real.exp (-a * siteDist y z))
          (fun _ _ => Real.exp_nonneg _) hy) hB)
    _ = B * ∑ y ∈ E, ∑ z : Site R R, Real.exp (-a * siteDist y z) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ B * ∑ _y ∈ E, M := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun y _ => hs y) hB
    _ = _ := by simp [mul_assoc]

theorem local_sum_bound {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M) :
    ∑ z, |localPart G P z| ≤ majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ)^2 * M := by
  have hC := H.Cpos
  have hB : 0 ≤ majorant C agr s₀ := by unfold majorant; positivity
  refine (sum_selected_exponential hB _ _ hs (local_mark_majorant H P)).trans ?_
  gcongr
  rw [Finset.card_product, pow_two]
  exact_mod_cast Nat.mul_le_mul (P.A 0).marks_card (P.A 1).marks_card

theorem center_sum_bound {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M)
    (j : Fin 2) :
    ∑ z, |centeredChange G P j z| ≤
      majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ) * M := by
  have hC := H.Cpos
  have hB : 0 ≤ majorant C agr s₀ := by unfold majorant; positivity
  refine (sum_selected_exponential hB _ _ hs (centered_mark_majorant H P j)).trans ?_
  gcongr
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa using (P.A 1).marks_card
  · simpa using (P.A 0).marks_card

def centerWeight (R m : ℕ) : ℝ := 1 - (2 * m + 1 : ℝ) / R

omit H in
private theorem outside_axis_sum (A : AxisClamp R m k W) :
    ∑ i : ZMod R, ((if i ∈ A.interval then 0 else 1 : ℝ) - centerWeight R m) = 0 := by
  have he (i : ZMod R) : (if i ∈ A.interval then 0 else 1 : ℝ) =
      1 - (if i ∈ A.interval then 1 else 0 : ℝ) := by split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem]
  simp [A.interval_card, ZMod.card, centerWeight]
  field_simp [show (R : ℝ) ≠ 0 by exact_mod_cast NeZero.ne R]
  ring

omit H in
private theorem midpoint_cancel (j : Fin 2) :
    ∑ z : Site R R, (outside P j z - centerWeight R m) *
      changeDensity G P (only (other j)) (midSite z j) = 0 := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    simp only [outside, axis_zero, midSite, ite_true]
    rw [← Finset.sum_mul, outside_axis_sum]
    ring
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro y _
    simp only [outside, axis_one, midSite, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [← Finset.sum_mul, outside_axis_sum]
    ring

omit H in
private theorem center_correction (j : Fin 2) :
    ∑ z : Site R R, (outside P j z - centerWeight R m) *
      changeDensity G P (only (other j)) z =
    ∑ z : Site R R, (outside P j z - centerWeight R m) *
      centeredChange G P j z := by
  simp_rw [centeredChange, mul_sub, Finset.sum_sub_distrib, midpoint_cancel P, sub_zero]

omit H in
private theorem outside_weight_bound (j : Fin 2) (z : Site R R) :
    |outside P j z - centerWeight R m| ≤ 1 := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hm : (2 * m + 1 : ℝ) ≤ R := by
    exact_mod_cast (show 2 * m + 1 ≤ R from (P.A j).side.le)
  have h₁ : 0 ≤ (2 * m + 1 : ℝ) / R := by positivity
  have h₂ : (2 * m + 1 : ℝ) / R ≤ 1 := (div_le_one hR).mpr hm
  unfold outside centerWeight
  split <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

def stepDensity {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : BoundaryRead τ R n m k W) (z : Site R R) : ℝ :=
  changeDensity G P both z - centerWeight R m * changeDensity G P (only 0) z -
    centerWeight R m * changeDensity G P (only 1) z

omit H in
private theorem stepDensity_sum :
    ∑ z, stepDensity G P z =
      (∑ z, localPart G P z) +
      (∑ z, (outside P 0 z - centerWeight R m) * centeredChange G P 0 z) +
      (∑ z, (outside P 1 z - centerWeight R m) * centeredChange G P 1 z) := by
  rw [← center_correction P 0, ← center_correction P 1]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp [stepDensity, localPart, other]
  ring

theorem stepDensity_bound {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M) :
    |∑ z, stepDensity G P z| ≤
      majorant C agr s₀ *
        ((2 + 2 * (2 * (k + W) + 1) : ℕ)^2 + 2 * (2 + 2 * (2 * (k + W) + 1))) * M := by
  have hc (j : Fin 2) : |∑ z, (outside P j z - centerWeight R m) *
      centeredChange G P j z| ≤ majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ) * M := by
    calc
      _ ≤ ∑ z, |(outside P j z - centerWeight R m) * centeredChange G P j z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, |centeredChange G P j z| := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (outside_weight_bound P j z)
          (abs_nonneg (centeredChange G P j z))
      _ ≤ _ := center_sum_bound H P hM hs j
  have hl := (Finset.abs_sum_le_sum_abs (localPart G P) Finset.univ).trans
    (local_sum_bound H P hM hs)
  rw [stepDensity_sum P]
  refine (abs_add_le _ _).trans ?_
  have h := abs_add_le (∑ z, localPart G P z)
    (∑ z, (outside P 0 z - centerWeight R m) * centeredChange G P 0 z)
  have h0 := hc 0
  have h1 := hc 1
  calc
    _ ≤ majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ)^2 * M +
        majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ) * M +
        majorant C agr s₀ * (2 + 2 * (2 * (k + W) + 1) : ℕ) * M := by
      linarith
    _ = _ := by push_cast; ring

end

end SigmaModel.CompactBoundary
