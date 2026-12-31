module

public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Screen.PairScore.Geometry

/-! Square incidence estimates for P2:L1606–1616. -/

public section

namespace SigmaModel.MoveCaps

open Compact Bg.PathGeometry CompactPass ScreenChains

variable {R : ℕ} [NeZero R]

/-- Sum of arbitrary bond weights in a coordinate square. -/
@[expose] noncomputable def boxMass (w : Bond R → ℝ) (x : Site R R) (l : ℕ) : ℝ :=
  ∑ e : Bond R, if e.1 ∈ ball x l ∧ e.tip ∈ ball x l then w e else 0

theorem boxMass_nonneg (w : Bond R → ℝ) (hw : ∀ e, 0 ≤ w e)
    (x : Site R R) (l : ℕ) : 0 ≤ boxMass w x l := by
  unfold boxMass
  exact Finset.sum_nonneg fun e _ => by split <;> simp [hw]

omit [NeZero R] in
/-- A square of radius r has the stated cardinality whenever its side fits on the torus. -/
theorem coordinateBall_card (x : Site R R) (r : ℕ) (hR : 2*r+1 ≤ R) :
    (ball x r).card = (2*r+1)^2 := by
  unfold ball
  exact CostTuples.square_card _ hR

/-- A centre within max-distance l−1 of the base contains both ends of the bond. -/
theorem bond_mem_of_near_centre {e : Bond R} {z : Site R R} {l : ℕ}
    (hl : 1 ≤ l) (hz : z ∈ ball e.1 (l-1)) :
    e.1 ∈ ball z l ∧ e.tip ∈ ball z l := by
  rw [mem_ball_iff, maxDist_comm] at hz
  rw [mem_ball_iff, mem_ball_iff]
  have ht := maxDist_triangle z e.1 e.tip
  have hs := (maxDist_le_dist e.1 e.tip).trans (dist_step_le e)
  omega

theorem dist_of_mem_coordinateBall {x y : Site R R} {l : ℕ}
    (hy : y ∈ ball x l) : siteDist x y ≤ 2*l :=
  (ScreenPairScore.dist_le_twice_max x y).trans
    (Nat.mul_le_mul_left _ ((mem_ball_iff _ _ _).mp hy))

/-- Each bond contributes to at least l² squares with nearby centres.
The centre weights may dominate separate weights on the bonds. -/
theorem boxMass_incidence (w g : Bond R → ℝ) (f : Site R R → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hg : ∀ e, 0 ≤ g e) (hf : ∀ z, 0 ≤ f z)
    (B : Finset (Bond R)) (S : Finset (Site R R)) {l : ℕ}
    (hl : 1 ≤ l) (hR : 2*l+1 ≤ R)
    (hnear : ∀ e ∈ B, ∀ z ∈ ball e.1 (l-1), z ∈ S ∧ g e ≤ f z) :
    (l : ℝ)^2 * (∑ e ∈ B, g e * w e) ≤ ∑ z ∈ S, f z * boxMass w z l := by
  classical
  let F (e : Bond R) (z : Site R R) :=
    if e.1 ∈ ball z l ∧ e.tip ∈ ball z l then f z * w e else 0
  have hF (e : Bond R) (z : Site R R) : 0 ≤ F e z := by
    dsimp [F]
    split <;> simp [mul_nonneg, hf, hw]
  have he (e : Bond R) (heB : e ∈ B) : (l : ℝ)^2 * (g e * w e) ≤ ∑ z ∈ S, F e z := by
    let D := ball e.1 (l-1)
    have hcard : l^2 ≤ D.card := by
      rw [coordinateBall_card _ _ (by omega)]
      exact Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ (D.card : ℝ) * (g e * w e) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hg e) (hw e))
        exact_mod_cast hcard
      _ = ∑ _z ∈ D, g e * w e := by simp
      _ ≤ ∑ z ∈ D, F e z := by
        apply Finset.sum_le_sum
        intro z hz
        dsimp [F]
        rw [ite_eq_left (bond_mem_of_near_centre hl hz)]
        exact mul_le_mul_of_nonneg_right (hnear e heB z hz).2 (hw e)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => (hnear e heB z hz).1) (fun z _ _ => hF e z)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ B, ∑ z ∈ S, F e z := Finset.sum_le_sum he
    _ = ∑ z ∈ S, ∑ e ∈ B, F e z := Finset.sum_comm
    _ ≤ ∑ z ∈ S, ∑ e : Bond R, F e z := by
      apply Finset.sum_le_sum
      intro z _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun e _ _ => hF e z)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [boxMass, Finset.mul_sum, F, mul_ite, mul_zero]

end SigmaModel.MoveCaps
