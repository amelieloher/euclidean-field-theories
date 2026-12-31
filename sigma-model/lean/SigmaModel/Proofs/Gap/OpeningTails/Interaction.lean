module

public import SigmaModel.Defs.Gap.Vertex
import SigmaModel.Proofs.Gap.CutDensity.InteractionSums
import Mathlib.Tactic.Positivity

/-!
# An interaction bound and a lower bound for cyclic distances (towards `GapOpeningTails`)

P2:L5922–5929. The sites of one set of an interaction are either far from the whole other set,
or they belong to a parametrised family, with a distance for every parameter.
-/

public section

namespace SigmaModel.GapOpeningTails

open Gap

variable {w : ℕ}

/-- A cyclic distance is at least `d` if the lifted difference and its complement in the period
are at least `d`. -/
theorem le_natAbs_valMinAbs_intCast [NeZero w] (δ : ℤ) (d : ℕ) (h1 : (d : ℤ) ≤ |δ|)
    (h2 : |δ| + d ≤ w) : d ≤ ((δ : ZMod w).valMinAbs).natAbs := by
  set v := (δ : ZMod w).valMinAbs with hv
  have hmod : (w : ℤ) ∣ δ - v := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hv, ZMod.coe_valMinAbs]
  obtain ⟨m, hm⟩ := hmod
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0, mul_zero, sub_eq_zero] at hm
    rw [← hm]
    rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  · have h3 : (w : ℤ) ≤ |δ - v| := by
      rw [hm, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (Int.natCast_nonneg w) (Int.one_le_abs h0)
    have h4 : |δ - v| ≤ |δ| + |v| := abs_sub δ v
    rw [Int.abs_eq_natAbs v] at h4
    omega

private theorem comm_siteDist (x y : Site w w) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

/-- The interaction of `A` with `B`, when every site of `A` is at distance `L` from `B` or is
one of the points `φ i`, `i ∈ I`, at distance `δ i` from `B`. -/
theorem interaction_le_far_add_family [NeZero w] {ι : Type*} {C c ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρc : 2 * ρ ≤ c) (A B : Finset (Site w w)) (I : Finset ι)
    (φ : ι → Site w w) (δ : ι → ℕ) (L : ℕ)
    (hA : ∀ x ∈ A, (∀ b ∈ B, L ≤ siteDist x b) ∨ x ∈ I.image φ)
    (hI : ∀ i ∈ I, ∀ b ∈ B, δ i ≤ siteDist (φ i) b) :
    interaction C c A B ≤ C * (2 * (4 / ρ) ^ 2) *
      (B.card * Real.exp (-ρ * L) + ∑ i ∈ I, Real.exp (-ρ * δ i)) := by
  classical
  unfold interaction
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← Finset.sum_filter_add_sum_filter_not A (fun a => ∀ b ∈ B, L ≤ siteDist a b),
    mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    have hrow : ∀ b ∈ B,
        ∑ a ∈ A.filter (fun a => ∀ b ∈ B, L ≤ siteDist a b),
          Real.exp (-c * siteDist a b) ≤ 2 * (4 / ρ) ^ 2 * Real.exp (-ρ * L) := by
      intro b hb
      have h := GapPieceInteraction.exp_row_le_of_dist_or hρ hρ1 hρc b
        (A.filter (fun a => ∀ b ∈ B, L ≤ siteDist a b)) L L (fun a ha => by
          rw [comm_siteDist]
          exact Or.inl ((Finset.mem_filter.mp ha).2 b hb))
      simp only [comm_siteDist b] at h
      exact h.trans_eq (by ring)
    refine (Finset.sum_le_sum hrow).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  · set F : Site w w → ℝ := fun a => ∑ b ∈ B, Real.exp (-c * siteDist a b) with hF
    have hF0 : ∀ a, 0 ≤ F a := fun a => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hsub : A.filter (fun a => ¬∀ b ∈ B, L ≤ siteDist a b) ⊆ I.image φ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      exact (hA a ha.1).resolve_left ha.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hF0 a).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun a _ => hF0 a).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := GapPieceInteraction.exp_row_le_of_dist_or hρ hρ1 hρc (φ i) B (δ i) (δ i)
      (fun b hb => Or.inl (hI i hi b hb))
    exact h.trans_eq (by ring)

end SigmaModel.GapOpeningTails
