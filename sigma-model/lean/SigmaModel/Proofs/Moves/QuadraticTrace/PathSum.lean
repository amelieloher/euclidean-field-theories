module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Bg.Lattice.Paths.Counting
public import SigmaModel.Proofs.Lift.Edge.Radial
public import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-! Squared translated path sums for CompactQuadraticTrace, P2:L1553–1557,
using the paths of L4044–4048 and L4121–4124. -/

public section

namespace SigmaModel.QuadraticTrace

open Bg Bg.PathGeometry

variable {R : ℕ} [NeZero R] {E : Type} [NormedAddCommGroup E]

private theorem leg_sum (f : Site R R → E) (d : Site R R)
    (j : Fin (coordinatePath (centeredSite d)).length) :
    ∑ x : Site R R, ‖pathIncrement f x (x + d) (Fin.cast (by simp) j)‖ ^ 2 ≤
      ∑ e : Site R R × Fin 2, ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2 := by
  classical
  let p (x : Site R R) := pathBond x (x + d) (Fin.cast (by simp) j)
  refine Finset.sum_le_sum_of_injOn p ?_ (Finset.subset_univ _) ?_ (fun _ _ _ => sq_nonneg _)
  · intro x _ y _ h
    obtain ⟨z, _, hu⟩ := (TorusPathCounting.proof R R).1 d j (p x).1
    exact (hu x rfl).trans (hu y (congrArg Prod.fst h.symm)).symm
  · intro x _
    unfold pathIncrement p
    split
    · exact le_rfl
    · rw [norm_neg]

private theorem displacement_sum (f : Site R R → E) (d : Site R R) :
    ∑ x : Site R R, ‖f (x+d) - f x‖ ^ 2 ≤
      (siteDist 0 d : ℝ)^2 *
        ∑ e : Site R R × Fin 2, ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2 := by
  let l := (coordinatePath (centeredSite d)).length
  have hl : l = siteDist 0 d := by simpa [l] using path_length (0 : Site R R) d
  have h (x : Site R R) : ‖f (x+d) - f x‖ ^ 2 ≤
      (l : ℝ) * ∑ j : Fin l, ‖pathIncrement f x (x + d) (Fin.cast (by simp [l]) j)‖ ^ 2 := by
    have hh := ((TorusPaths.proof R R x (x+d)).2.2.2.2.2.2.2.2.2 E f).2.2
    have he : l = (coordinatePath (centeredSite (x+d-x))).length := by simp [l]
    have hs := Equiv.sum_comp (finCongr he)
      (fun j => ‖pathIncrement f x (x+d) j‖ ^ 2)
    simp only [finCongr_apply] at hs
    rw [hs]
    exact_mod_cast (by rw [he]; exact hh : ‖f (x+d) - f x‖ ^ 2 ≤
      (l : ℝ) * ∑ j, ‖pathIncrement f x (x+d) j‖ ^ 2)
  calc
    _ ≤ ∑ x : Site R R, (l : ℝ) *
        ∑ j : Fin l, ‖pathIncrement f x (x+d) (Fin.cast (by simp [l]) j)‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => h x
    _ = (l : ℝ) * ∑ j : Fin l, ∑ x : Site R R,
        ‖pathIncrement f x (x+d) (Fin.cast (by simp [l]) j)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (l : ℝ) * ∑ _j : Fin l, ∑ e : Site R R × Fin 2,
        ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => leg_sum f d j) (by positivity)
    _ = _ := by simp [hl, pow_two, mul_assoc]

/-- Exponentially weighted squared differences are bounded by the nearest-neighbour
Dirichlet sum uniformly on finite square tori. -/
theorem exp_squared_path_sum {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R : ℕ) [NeZero R] (E : Type) [NormedAddCommGroup E]
      (f : Site R R → E),
      ∑ x, ∑ y, Real.exp (-c * siteDist x y) * ‖f y - f x‖ ^ 2 ≤
        A * ∑ e : Site R R × Fin 2, ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2 := by
  obtain ⟨B, hB, hmass⟩ := Tools.sum_exp_dist (half_pos hc)
  let P := (Nat.factorial 2 : ℝ) / (c/2)^2 * Real.exp (c/2)
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨P*B, by positivity, ?_⟩
  intro R _ E _ f
  have hrad (d : Site R R) :
      Real.exp (-c * siteDist 0 d) * (siteDist 0 d : ℝ)^2 ≤
        P * Real.exp (-(c/2) * (SquareTorus.squarePeriods R).dist 0 d) := by
    let r : ℝ := siteDist 0 d
    have hr : 0 ≤ r := by positivity
    have he := LiftEdge.pow_le_exp (half_pos hc) 2 r hr
    have hdist : (SquareTorus.squarePeriods R).dist 0 d ≤ r := by
      obtain ⟨z, hz, hd⟩ := ObsLoads.graphDist_witness (SquareTorus.squarePeriods R) 0 d
      rw [SquareTorus.graphDist_eq] at hd
      refine (ObsTorus.dist_le _ hz).trans ?_
      dsimp [r]
      rw [← hd]
      exact ObsLoads.euclNorm_le_stepNorm z
    calc
      _ ≤ Real.exp (-c*r) * (1+r)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ Real.exp (-c*r) * (P * Real.exp (c/2*r)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = P * Real.exp (-(c/2)*r) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hP.le
  calc
    _ = ∑ x : Site R R, ∑ d : Site R R,
        Real.exp (-c * siteDist 0 d) * ‖f (x+d) - f x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Equiv.sum_comp (Equiv.addLeft x)
        (fun y => Real.exp (-c * siteDist x y) * ‖f y - f x‖ ^ 2)]
      apply Finset.sum_congr rfl
      intro d _
      have h : siteDist x (x+d) = siteDist 0 d := by
        rw [dist_centered, dist_centered (0 : Site R R) d]
        simp
      simp [Equiv.addLeft, h]
    _ = ∑ d : Site R R, Real.exp (-c * siteDist 0 d) *
        ∑ x : Site R R, ‖f (x+d) - f x‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ d : Site R R, (P * Real.exp (-(c/2) *
        (SquareTorus.squarePeriods R).dist 0 d)) *
        ∑ e : Site R R × Fin 2, ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d _
      calc
        _ ≤ Real.exp (-c * siteDist 0 d) * ((siteDist 0 d : ℝ)^2 *
            ∑ e : Site R R × Fin 2, ‖f (e.1 + step R R e.2) - f e.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (displacement_sum f d) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrad d) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hmass (SquareTorus.squarePeriods R) 0) hP.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SigmaModel.QuadraticTrace
