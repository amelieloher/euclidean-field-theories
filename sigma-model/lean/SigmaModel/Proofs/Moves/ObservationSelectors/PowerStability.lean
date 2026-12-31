module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ReadWeight
public import SigmaModel.Proofs.Ends.Weights.Compare

/-!
# Stability of the square and switch tests
P2:L1690–1706, L1736–1738.

A sufficiently small cap radius controls these tests uniformly in the volume.
Only finitely many bonds enter each individual square or truncated sum.
-/

public section

open Set SigmaModel.Compact SigmaModel.MovesMixture SigmaModel.Replace

namespace SigmaModel.CompactObservationSelectors

noncomputable section

open CompactReplacementWeights (card_touching_le chord_mem exists_modulus)

variable {R n : ℕ} [NeZero R]

private theorem abs_sum_on_bonds {A : Finset (Site R R)} {f g : Bond R → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ e ∈ touchingBonds A, |f e - g e| ≤ C)
    (hzero : ∀ e ∉ touchingBonds A, f e = 0 ∧ g e = 0) :
    |(∑ e : Bond R, f e) - ∑ e : Bond R, g e| ≤ 4 * A.card * C := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ (touchingBonds A))
    (fun e _ he => by rw [(hzero e he).1, (hzero e he).2, sub_self])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ touchingBonds A, C := Finset.sum_le_sum h
    _ = ((touchingBonds A).card : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_touching_le A) hC

private theorem switch_touching {d : Tests} {x : Site R R} {e : Bond R}
    (he : bondDistance x e ≤ d.rcut) : e ∈ touchingBonds (ball x d.rcut) := by
  unfold touchingBonds
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases min_le_iff.mp he with he | he
  · exact Or.inl ((CompactPass.mem_ball_iff _ _ _).mpr ((siteMaxDist_le_siteDist _ _).trans he))
  · exact Or.inr ((CompactPass.mem_ball_iff _ _ _).mpr ((siteMaxDist_le_siteDist _ _).trans he))

/-- Uniform continuity for the square powers used by the high test and the truncated switch. -/
theorem exists_power_tolerance (d : Tests) (hd : 0 ≤ d.rate) (l : ℕ) {E e : ℝ}
    (hE : 0 < E) (he : 0 < e) :
    ∃ w : ℝ, 0 < w ∧
      ∀ (R : ℕ) [NeZero R] (n : ℕ) (P : WeightData R n), P.tests = d → P.side = l →
      ∀ q v : Config (Site R R) n, (∀ x ∈ P.readSet, ‖(v x : Amb n) - q x‖ ≤ w) →
      (∀ r ≤ 4 * l, |squarePower v P.centre r - squarePower q P.centre r| ≤ E) ∧
      ∀ x, siteDist x P.centre ≤ P.switchRadius → |d.Ezero v x - d.Ezero q x| ≤ e := by
  let N : ℝ := 4 * (2 * (4 * (l : ℝ)) + 1) ^ 2
  let M : ℝ := 4 * (2 * (d.rcut : ℝ) + 1) ^ 2
  have hN : 0 < N := by positivity
  have hM : 0 < M := by positivity
  have hpow : Continuous fun t : ℝ => t ^ Compact.p :=
    Real.continuous_rpow_const (by norm_num [Compact.p])
  obtain ⟨a, ha, h₁⟩ := exists_modulus hpow (div_pos hE hN)
  obtain ⟨b, hb, h₂⟩ := exists_modulus
    (hpow.mul ((continuous_const (y := (1 : ℝ))).sub d.chordCut.smooth.continuous)) (div_pos he hM)
  let w := min a b / 2
  have hw : 0 < w := half_pos (lt_min ha hb)
  have hwa : 2 * w ≤ a := by dsimp [w]; linarith [min_le_left a b]
  have hwb : 2 * w ≤ b := by dsimp [w]; linarith [min_le_right a b]
  refine ⟨w, hw, ?_⟩
  intro R _ n P hdP hl q v hq
  have hclose (f : Bond R) (ha : f.1 ∈ P.readSet) (hb : f.tip ∈ P.readSet) :
      |chord v f - chord q f| ≤ 2 * w :=
    (abs_chord_sub_le v q f).trans (by linarith [hq f.1 ha, hq f.tip hb])
  constructor
  · intro r hr
    have hcard : (4 * ((ball P.centre r).card : ℝ)) ≤ N := by
      have ht := (MovesMixture.card_ball_le P.centre r).trans
        (Nat.pow_le_pow_left (by omega : 2 * r + 1 ≤ 2 * (4 * l) + 1) 2)
      dsimp [N]
      have hh : ((ball P.centre r).card : ℝ) ≤ (2 * (4 * (l : ℝ)) + 1) ^ 2 := by
        exact_mod_cast ht
      linarith
    have hsub := P.massSquare_subset (r := r) (by omega)
    unfold squarePower
    refine (abs_sum_on_bonds (A := ball P.centre r) (div_nonneg hE.le hN.le) ?_ ?_).trans ?_
    · intro f _
      split_ifs with hf
      · exact h₁ _ (chord_mem v f) _ (chord_mem q f)
          ((hclose f (hsub hf.1) (hsub hf.2)).trans hwa)
      · rw [sub_self, abs_zero]
        positivity
    · intro f hf
      have h : ¬ (f.1 ∈ ball P.centre r ∧ f.tip ∈ ball P.centre r) := by
        intro hh
        exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hh.1⟩)
      simp only [h, ite_false, and_self]
    · exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp)
  · intro x hx
    have hcard : 4 * ((ball x d.rcut).card : ℝ) ≤ M := by
      have hh : ((ball x d.rcut).card : ℝ) ≤ (2 * (d.rcut : ℝ) + 1) ^ 2 := by
        exact_mod_cast MovesMixture.card_ball_le x d.rcut
      dsimp [M]
      linarith
    unfold Tests.Ezero
    refine (abs_sum_on_bonds (A := ball x d.rcut) (div_nonneg he.le hM.le) ?_ ?_).trans ?_
    · intro f _
      split_ifs with hf
      · obtain ⟨hA, hB⟩ := P.switch_bond_subset hx f (by rwa [hdP])
        have hL := h₂ _ (chord_mem v f) _ (chord_mem q f)
          ((hclose f hA hB).trans hwb)
        have hcoeff : Real.exp (-d.rate * bondDistance x f) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Nat.cast_nonneg _)
        simp only [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hcoeff).trans hL
      · rw [sub_self, abs_zero]
        positivity
    · intro f hf
      have h : ¬ bondDistance x f ≤ d.rcut := fun hh => hf (switch_touching hh)
      simp only [h, ite_false, and_self]
    · exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp)

end
end SigmaModel.CompactObservationSelectors
