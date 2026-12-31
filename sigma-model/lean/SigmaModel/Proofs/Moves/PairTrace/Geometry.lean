module

public import SigmaModel.Statements.Moves.Trace
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-!
# Square geometry for the chord-power trace (P2:L1618–1621).
Bonds meeting the support of the cutoff lie in a larger square.
-/

public section

namespace SigmaModel.PairTrace

open Compact CostTuples

theorem mem_ball_offsets {R r : ℕ} {x y : Site R R} :
    x ∈ ball y r ↔ ∃ i j : ℤ, -(r : ℤ) ≤ i ∧ i ≤ r ∧
      -(r : ℤ) ≤ j ∧ j ≤ r ∧ x = y + ((i : ZMod R), (j : ZMod R)) := by
  unfold ball
  rw [mem_square_coords]
  constructor
  · rintro ⟨i, hi, j, hj, hx⟩
    refine ⟨(i : ℤ)-r, (j : ℤ)-r, by omega, by omega, by omega, by omega, ?_⟩
    rw [hx]
    apply Prod.ext <;> simp [squareCorner, sub_eq_add_neg] <;> ring
  · rintro ⟨i,j,hi,hi',hj,hj',hx⟩
    refine ⟨(i+r).toNat, by omega, (j+r).toNat, by omega, ?_⟩
    have hiN := Int.toNat_of_nonneg (show 0 ≤ i + (r : ℤ) by omega)
    have hjN := Int.toNat_of_nonneg (show 0 ≤ j + (r : ℤ) by omega)
    rw [hx]
    apply Prod.ext
    · simp only [squareCorner, Prod.fst_add, Prod.fst_sub]
      have hZ := congrArg (fun z : ℤ => (z : ZMod R)) hiN
      push_cast at hZ
      rw [hZ]
      ring
    · simp only [squareCorner, Prod.snd_add, Prod.snd_sub]
      have hZ := congrArg (fun z : ℤ => (z : ZMod R)) hjN
      push_cast at hZ
      rw [hZ]
      ring

theorem ball_subset {R r s : ℕ} (y : Site R R) (h : r ≤ s) :
    ball y r ⊆ ball y s := by
  intro x hx
  obtain ⟨i,j,hi,hi',hj,hj',he⟩ := mem_ball_offsets.mp hx
  exact mem_ball_offsets.mpr ⟨i,j,by omega,by omega,by omega,by omega,he⟩

theorem bond_endpoints_ball {R r : ℕ} (y : Site R R) (e : Bond R)
    (h : e.1 ∈ ball y r ∨ e.tip ∈ ball y r) :
    e.1 ∈ ball y (r+1) ∧ e.tip ∈ ball y (r+1) := by
  rcases e with ⟨x, μ⟩
  rcases h with h | h
  · refine ⟨ball_subset y (by omega) h, ?_⟩
    obtain ⟨i,j,hi,hi',hj,hj',he⟩ := mem_ball_offsets.mp h
    change x = _ at he
    subst x
    fin_cases μ
    · refine mem_ball_offsets.mpr ⟨i+1,j,by omega,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> simp [Bond.tip, step, add_assoc]
    · refine mem_ball_offsets.mpr ⟨i,j+1,by omega,by omega,by omega,by omega,?_⟩
      apply Prod.ext <;> simp [Bond.tip, step, add_assoc]
  · refine ⟨?_, ball_subset y (by omega) h⟩
    obtain ⟨i,j,hi,hi',hj,hj',he⟩ := mem_ball_offsets.mp h
    have hx : x = y + ((i : ZMod R), (j : ZMod R)) - step R R μ := by
      exact eq_sub_of_add_eq he
    fin_cases μ
    · refine mem_ball_offsets.mpr ⟨i-1,j,by omega,by omega,by omega,by omega,?_⟩
      rw [hx]
      apply Prod.ext <;> simp [step, sub_eq_add_neg, add_assoc]
    · refine mem_ball_offsets.mpr ⟨i,j-1,by omega,by omega,by omega,by omega,?_⟩
      rw [hx]
      apply Prod.ext <;> simp [step, sub_eq_add_neg, add_assoc]

theorem square_bonds_card {R r : ℕ} [NeZero R] (y : Site R R) (hr : 2*r+1 ≤ R) :
    (Finset.univ.filter fun e : Bond R => e.1 ∈ ball y r ∧ e.tip ∈ ball y r).card ≤
      2 * (2*r+1)^2 := by
  classical
  have hsub : (Finset.univ.filter fun e : Bond R =>
      e.1 ∈ ball y r ∧ e.tip ∈ ball y r) ⊆ ball y r ×ˢ Finset.univ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_product.mpr ⟨he.1, Finset.mem_univ _⟩
  apply (Finset.card_le_card hsub).trans
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ball, square_card _ hr]
  omega

end SigmaModel.PairTrace
