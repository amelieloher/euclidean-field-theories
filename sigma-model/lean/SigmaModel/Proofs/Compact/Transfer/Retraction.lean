module

public import SigmaModel.Proofs.Compact.Transfer.Prediction
public import SigmaModel.Proofs.Compact.Fold.BoxRetraction

/-! Finite range localization of exponential chord estimates, P2:L1122–1129. -/

public section

namespace SigmaModel.CompactTransfer

open Compact Bg Bg.PathGeometry

theorem retraction {R : ℕ} [NeZero R] (hR : 3 ≤ R) (z : Site R R) (r : ℕ) :
    ∃ f : Site R R → Site R R,
      (∀ y ∈ ball z r, f y = y) ∧
      (∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1) ∧
      (∀ y, siteDist z (f y) ≤ siteDist z y) ∧
      (∀ y, siteDist z (f y) ≤ 4 * r) := by
  by_cases hr : 4 * r ≤ R
  · obtain ⟨f, hmem, hfix, hstep, hdist⟩ :=
      CompactBoxRetraction.proof R hR z r (Or.inl hr)
    refine ⟨f, hfix, hstep, hdist, fun y => ?_⟩
    have h := (ball_iff z (f y) r).mp (hmem y)
    have hh := dist_le_twice_max z (f y)
    omega
  · refine ⟨id, fun _ _ => rfl, fun y μ => dist_step_le (y, μ), fun _ => le_rfl, ?_⟩
    intro y
    have h₁ := ZMod.natAbs_valMinAbs_le (z.1 - y.1)
    have h₂ := ZMod.natAbs_valMinAbs_le (z.2 - y.2)
    change siteDist z y ≤ _
    unfold siteDist
    omega

theorem retract_chord {R n : ℕ} [NeZero R] (f : Site R R → Site R R)
    {z : Site R R} {r : ℕ}
    (hstep : ∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1)
    (hrad : ∀ y, siteDist z (f y) ≤ siteDist z y)
    (hbound : ∀ y, siteDist z (f y) ≤ 4 * r)
    (V : Config (Site R R) n) (e : Bond R) :
    chord (fun y => V (f y)) e ≤
      ∑ a : Bond R, if bondDistance z a ≤ 4 * r + 1 ∧
        bondDistance z a ≤ bondDistance z e + 2 then chord V a else 0 := by
  let u := ∑ a : Bond R, if bondDistance z a ≤ 4 * r + 1 ∧
    bondDistance z a ≤ bondDistance z e + 2 then chord V a else 0
  have hu : 0 ≤ u := Finset.sum_nonneg fun a _ => by split <;> simp [chord, norm_nonneg]
  have h : siteDist (f e.1) (f e.tip) ≤ 1 := hstep e.1 e.2
  rw [chord, norm_sub_rev]
  apply (pathChord_bound V (f e.1) (f e.tip) (u := u) ?_).trans
  · have hh : (siteDist (f e.1) (f e.tip) : ℝ) ≤ 1 := by exact_mod_cast h
    simpa using mul_le_mul_of_nonneg_right hh hu
  · intro a ha
    have hdist : bondDistance z a ≤ siteDist z (f e.1) + bondDistance (f e.1) a := by
      have h₁ := dist_triangle z (f e.1) a.1
      have h₂ := dist_triangle z (f e.1) a.tip
      unfold bondDistance
      omega
    have ht := dist_triangle z e.tip e.1
    rw [dist_comm e.tip e.1] at ht
    have hs : siteDist e.1 e.tip ≤ 1 := dist_step_le e
    have hd : siteDist z e.1 ≤ bondDistance z e + 1 := by unfold bondDistance; omega
    have hr := hrad e.1
    have hb := hbound e.1
    have haa : bondDistance z a ≤ 4 * r + 1 ∧
        bondDistance z a ≤ bondDistance z e + 2 := by omega
    have hsingle := Finset.single_le_sum
      (s := (Finset.univ : Finset (Bond R)))
      (f := fun a => if bondDistance z a ≤ 4 * r + 1 ∧
        bondDistance z a ≤ bondDistance z e + 2 then chord V a else 0)
      (fun a _ => by split <;> simp [chord, norm_nonneg]) (Finset.mem_univ a)
    simpa [u, haa] using hsingle

theorem retract_mass {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R n : ℕ) [NeZero R] (z : Site R R) (r : ℕ)
      (f : Site R R → Site R R),
      (∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1) →
      (∀ y, siteDist z (f y) ≤ siteDist z y) →
      (∀ y, siteDist z (f y) ≤ 4 * r) →
      ∀ V : Config (Site R R) n,
        edgeMass c (fun y => V (f y)) z ≤ A *
          ∑ e : Bond R, if bondDistance z e ≤ 4 * r + 1 then
            Real.exp (-(c / 2) * bondDistance z e) * chord V e else 0 := by
  obtain ⟨B, hB, hmass⟩ := bond_exp_mass (half_pos hc)
  refine ⟨Real.exp c * B, by positivity, ?_⟩
  intro R n _ z r f hstep hrad hbound V
  let J (a : Bond R) := if bondDistance z a ≤ 4 * r + 1 then
    Real.exp (-(c / 2) * bondDistance z a) * chord V a else 0
  have hJ (a : Bond R) : 0 ≤ J a := by
    unfold J
    split <;> simp [chord, mul_nonneg, norm_nonneg, Real.exp_nonneg]
  unfold edgeMass
  calc
    _ ≤ ∑ e : Bond R, Real.exp (-c * bondDistance z e) *
        ∑ a : Bond R, if bondDistance z a ≤ 4 * r + 1 ∧
          bondDistance z a ≤ bondDistance z e + 2 then chord V a else 0 :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (retract_chord f hstep hrad hbound V e) (by positivity)
    _ ≤ ∑ e : Bond R, ∑ a : Bond R,
        (Real.exp c * Real.exp (-(c / 2) * bondDistance z e)) * J a := by
      apply Finset.sum_le_sum
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      split
      · rename_i ha
        unfold J
        rw [ite_eq_left ha.1, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h : (bondDistance z a : ℝ) ≤ bondDistance z e + 2 := by exact_mod_cast ha.2
        nlinarith
      · simp only [mul_zero]
        exact mul_nonneg (by positivity) (hJ a)
    _ = (Real.exp c * ∑ e : Bond R, Real.exp (-(c / 2) * bondDistance z e)) *
        ∑ a : Bond R, J a := by simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmass R z) (by positivity))
      (Finset.sum_nonneg fun a _ => hJ a)

theorem retract_preserves_chart {R n : ℕ} [NeZero R] {u : ℝ} (_hu : 0 < u)
    (V : Config (Site R R) n) (hV : V ∈ chart u)
    (f : Site R R → Site R R)
    (hstep : ∀ y μ, siteDist (f y) (f (y + step R R μ)) ≤ 1) :
    (fun y => V (f y)) ∈ chart u := by
  intro e
  have hh : siteDist (f e.1) (f e.tip) ≤ 1 := hstep e.1 e.2
  have : Nonempty (Bond R) := ⟨(0, 0)⟩
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := chord V)
  have hmax (b : Bond R) : chord V b ≤ chord V a := by
    rw [ha]
    exact le_ciSup_of_le (Finite.bddAbove_range _) b le_rfl
  change ‖(V (f e.1) : Amb n) - V (f e.tip)‖ < u
  rw [norm_sub_rev]
  apply lt_of_le_of_lt (pathChord_bound V _ _ (fun b _ => hmax b))
  have h : (siteDist (f e.1) (f e.tip) : ℝ) ≤ 1 := by exact_mod_cast hh
  have hle := mul_le_mul_of_nonneg_right h (norm_nonneg ((V a.1 : Amb n) - V a.tip))
  exact lt_of_le_of_lt (by simpa [chord] using hle) (hV a)

end SigmaModel.CompactTransfer
