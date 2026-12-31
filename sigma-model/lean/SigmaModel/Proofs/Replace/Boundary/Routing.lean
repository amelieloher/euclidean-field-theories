module

public import SigmaModel.Proofs.Replace.Boundary.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.RoutingSums

/-! Exponentially weighted quadratic routing, P2:L1411–1420. -/

public section

namespace SigmaModel.Replace
open Compact Bg Bg.PathGeometry Bg.PathRouting

noncomputable section

private theorem path_sq {R : ℕ} (f : Site R R → Amb 3) (x y : Site R R) :
    ‖f x - f y‖ ^ 2 ≤ (siteDist x y : ℝ) *
      ∑ j, ‖diff f (pathBond x y j)‖ ^ 2 := by
  have h := ((TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 (Amb 3) f).2.2
  rw (occs := .pos [1]) [path_length] at h
  -- Keep the path index type fixed when replacing the length factor.
  rw [norm_sub_rev]
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  unfold pathIncrement diff Bond.tip
  split
  · rfl
  · rw [norm_neg]

private theorem leg_base {R : ℕ} (x y : Site R R)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    siteDist x (pathBond x y j).1 ≤ siteDist x y := by
  apply base_dist_le_of_multiplicity
  exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, by simp⟩)

private theorem path_weight {R : ℕ} (η : ℝ) (hη : 0 < η)
    (x y o : Site R R) (m : ℕ) (hxy : x ∈ ball o m ∨ y ∈ ball o m)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    let e := pathBond x y j
    (siteDist x y : ℝ)^2 * Real.exp (-8*η*siteDist x y) ≤
      (2/η^2) * (Real.exp (-η*siteDist x e.1) *
        Real.exp (-η*siteDist y e.1) * Real.exp (-η*edgeBoxDistance o m e)) := by
  let e := pathBond x y j
  let h := siteDist x y
  have hx : siteDist x e.1 ≤ h := leg_base x y j
  have hy : siteDist y e.1 ≤ 2*h := by
    have ht := dist_triangle y x e.1
    rw [dist_comm y x] at ht
    omega
  have he : edgeBoxDistance o m e ≤ 2*h := by
    rcases hxy with h₁ | h₂
    · exact (edgeBoxDistance_le o m e h₁).trans ((min_le_left _ _).trans (by omega))
    · exact (edgeBoxDistance_le o m e h₂).trans ((min_le_left _ _).trans hy)
  have hsum : (siteDist x e.1 : ℝ) + siteDist y e.1 + edgeBoxDistance o m e ≤ 5*h := by
    exact_mod_cast (show siteDist x e.1 + siteDist y e.1 + edgeBoxDistance o m e ≤ 5*h by
      omega)
  have hpow : (h : ℝ)^2 ≤ (2/η^2) * Real.exp (η*h) := by
    have hp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ η * (h : ℝ) by positivity)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < η^2 by positivity)).mpr
    nlinarith [show 0 ≤ η * (h : ℝ) by positivity]
  dsimp only
  change (h : ℝ)^2 * Real.exp (-8*η*h) ≤ _
  calc
    _ ≤ ((2/η^2) * Real.exp (η*h)) * Real.exp (-8*η*h) := by gcongr
    _ = (2/η^2) * Real.exp (-7*η*h) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsum hη.le]

private theorem pair_bound {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (o : Site R R) (m : ℕ) (f : Site R R → Amb 3)
    (x y : Site R R) (hxy : x ∈ ball o m ∨ y ∈ ball o m) :
    Real.exp (-8*η*siteDist x y) * ‖f x - f y‖^2 ≤
      (2/η^2) * ∑ e : Bond R, (Real.exp (-η*siteDist x e.1) *
        Real.exp (-η*siteDist y e.1) * Real.exp (-η*edgeBoxDistance o m e)) *
        ‖diff f e‖^2 := by
  let h := siteDist x y
  let g := fun e : Bond R => (Real.exp (-η*siteDist x e.1) *
        Real.exp (-η*siteDist y e.1) * Real.exp (-η*edgeBoxDistance o m e)) *
        ‖diff f e‖^2
  have hg (e : Bond R) : 0 ≤ g e := by dsimp [g]; positivity
  by_cases hz : h = 0
  · have hxy' := (dist_zero_iff x y).mp hz
    subst y
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hg e)
  · have hp : 0 < (h : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ (∑ j, (h : ℝ)^2 * Real.exp (-8*η*h) * ‖diff f (pathBond x y j)‖^2) := by
        rw [← Finset.mul_sum]
        have hh := mul_le_mul_of_nonneg_left (path_sq f x y) (Real.exp_nonneg (-8*η*h))
        have hh' := mul_le_mul_of_nonneg_right hh hp.le
        dsimp [h] at hh' ⊢
        convert hh' using 1
        ring
      _ ≤ ∑ _j : Fin (coordinatePath (centeredSite (y-x))).length,
          (2/η^2) * ∑ e : Bond R, g e := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ (2/η^2)*g (pathBond x y j) := by
            have hh := mul_le_mul_of_nonneg_right (path_weight η hη x y o m hxy j)
              (sq_nonneg ‖diff f (pathBond x y j)‖)
            dsimp [g, h] at hh ⊢
            convert hh using 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun e _ => hg e) (Finset.mem_univ _)) (by positivity)
      _ = _ := by
        simp [path_length, nsmul_eq_mul, h, g]
        ring

/-- Exponential pair routing for arbitrary vector fields and a coordinate square.
The endpoint restriction permits the distance weight to be retained on each edge. -/
theorem weighted_pair_routing {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (o : Site R R) (m : ℕ) (f : Site R R → Amb 3) :
    (∑ x, ∑ y, if x ∈ ball o m ∨ y ∈ ball o m then
      Real.exp (-8*η*siteDist x y) * ‖f x - f y‖^2 else 0) ≤
      (2/η^2 * (CompactMargins.expMass η)^2) *
        ∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff f e‖^2 := by
  classical
  let g := fun e : Bond R => Real.exp (-η*edgeBoxDistance o m e) * ‖diff f e‖^2
  let w := fun (x : Site R R) (e : Bond R) => Real.exp (-η*siteDist x e.1)
  have hg (e : Bond R) : 0 ≤ g e := by dsimp [g]; positivity
  have hw (x : Site R R) (e : Bond R) : 0 ≤ w x e := Real.exp_nonneg _
  have hmass (e : Bond R) : ∑ x, w x e ≤ CompactMargins.expMass η := by
    simpa only [w, dist_comm] using CompactMargins.site_exp_sum hη e.1
  calc
    _ ≤ ∑ x, ∑ y, (2/η^2) * ∑ e : Bond R, (w x e * w y e) * g e := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      split
      · rename_i h
        refine (pair_bound η hη o m f x y h).trans_eq ?_
        congr 1
        apply Finset.sum_congr rfl
        intro e _
        dsimp [g, w]
        ring
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ =>
          mul_nonneg (mul_nonneg (hw _ _) (hw _ _)) (hg _))
    _ = (2/η^2) * ∑ e : Bond R, ((∑ x, w x e)^2 * g e) := by
      simp only [← Finset.mul_sum]
      congr 1
      have hswap (x : Site R R) :
          (∑ y, ∑ e : Bond R, w x e * w y e * g e) =
            ∑ e : Bond R, ∑ y, w x e * w y e * g e := Finset.sum_comm
      simp only [hswap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ e : Bond R, (CompactMargins.expMass η)^2 * g e := by
          apply Finset.sum_le_sum
          intro e _
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun x _ => hw x e) (hmass e) 2) (hg e)
        _ = _ := by rw [← Finset.mul_sum]

end
end SigmaModel.Replace
