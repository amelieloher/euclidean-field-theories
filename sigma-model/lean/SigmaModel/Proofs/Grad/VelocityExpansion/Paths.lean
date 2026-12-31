module

public import SigmaModel.Statements.Grad.Velocity
public import SigmaModel.Proofs.Grad.PathEstimates.Local
public import SigmaModel.Proofs.Grad.PositiveForms.Geometry
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry

/-!
# Coarse path estimates for GradVelocityExpansion
P2:L3324–3342,L3363. Control the variation of the rotation generator and
the coarse velocity in the local scales of the expansion.
-/

public section

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact GradPathEstimates

noncomputable section

variable {R n : ℕ} [NeZero R] {τ α : ℝ} {V : Config (Site R R) n}
    {w : Site R R → Amb n}

theorem coarse_paths (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 ≤ α) (hτα : τ ≤ α)
    (hV : V ∈ chart τ) (hw : Tangent V w) (X Y : Site R R)
    {l : ℝ} (hl : edgeAverage α (ambientConfig V) X ≤ l) (hl1 : l ≤ 1) :
    let G := Real.exp (4*α*siteDist X Y)
    let U := bvar α V w X + l*‖w X‖
    ‖(V Y : Amb n)-V X‖ ≤ G*l ∧
      ‖w Y-w X‖ ≤ 4*G*U ∧
      ‖spinGenerator (V Y : Amb n) (w Y)-spinGenerator (V X : Amb n) (w X)‖ ≤ 10*G*U := by
  intro G U
  have h1 (x y : Site R R) (h : siteDist x y = 1) : ‖(V x : Amb n)-V y‖ ≤ 1 :=
    (norm_sub_lt_of_dist_one hV h).le.trans hτ1
  obtain ⟨hp, hn, hc⟩ := local_bounds hτ hw hV h1 hα X Y hl hl1
  have hG : Real.exp ((3*α+τ)*siteDist X Y) ≤ G := by
    dsimp [G]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hd : 0 ≤ l := (GradCoordinateMoments.edgeAverage_nonneg ..).trans hl
  have hB := bvar_nonneg (V := V) (w := w) α X
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hx : ‖(V Y : Amb n)-V X‖ ≤ G*l :=
    hc.trans (mul_le_mul_of_nonneg_right hG hd)
  have hL : (bvar α V w X + l^2 * ‖w X‖) ≤ U := by
    dsimp [U]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (w X))
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hl1)]
  have hproj : ‖spinProj (V X : Amb n) (w Y-w X)‖ ≤ 2*G*U := by
    refine hp.trans ?_
    gcongr
  have hchord : ‖(V Y : Amb n)-V X‖ ≤ Real.exp (α * siteDist X Y) * l := by
    obtain ⟨v, hv₀, hvY, hvD, P⟩ := exists_pathData hw hV h1 X Y
    have h := P.spin_sub_le (le_refl (siteDist X Y))
    rw [hv₀, hvY] at h
    exact h.trans ((sum_path_le hα X v _ hvD _ edgeVar_nonneg).trans
      (mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)))
  have hnor : |inner ℝ (V X : Amb n) (w Y-w X)| ≤ G*U := by
    have h := abs_normal_le (hw X) (hw Y)
    rw [norm_sub_rev (V X : Amb n)] at h
    refine h.trans ?_
    calc
      _ ≤ (Real.exp (α*siteDist X Y)*l) *
          (Real.exp ((τ+α)*siteDist X Y)*(‖w X‖+bvar α V w X)) :=
        mul_le_mul hchord (norm_velocity_le hτ hw hV h1 hα X Y) (norm_nonneg _) (by positivity)
      _ = Real.exp ((2*α+τ)*siteDist X Y)*(l*(‖w X‖+bvar α V w X)) := by
        rw [show (2*α+τ)*siteDist X Y =
          α*siteDist X Y + (τ+α)*siteDist X Y by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        have hh : l*(‖w X‖+bvar α V w X) ≤ U := by
          have hh := mul_le_of_le_one_left hB hl1
          dsimp [U]
          linarith only [hh, show l*(‖w X‖+bvar α V w X) =
            l*‖w X‖+l*bvar α V w X by ring]
        have hExp : Real.exp ((2*α+τ)*siteDist X Y) ≤ G :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        exact mul_le_mul hExp hh (by positivity) (Real.exp_nonneg _)
  have hw' : ‖w Y-w X‖ ≤ 4*G*U := by
    rw [← proj_add_normal (V X : Amb n) (w Y-w X)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Tools.spin_norm, mul_one, Real.norm_eq_abs]
    linarith only [hproj, hnor, show 0 ≤ G*U by positivity]
  refine ⟨hx, hw', ?_⟩
  have hgen := GradVelocityPositiveForms.generator_sub_bound (V X) (V Y) (w X) (w Y)
  refine hgen.trans ?_
  have hmul := mul_le_mul_of_nonneg_right hx (norm_nonneg (w X))
  have hpart : G*l*‖w X‖ ≤ G*U := by
    dsimp [U]
    nlinarith only [show 0 ≤ G*bvar α V w X by positivity]
  linarith only [hw', hmul, hpart]

theorem localScale_shift {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (hb : 0 ≤ D.b) (hα : 0 ≤ α) (V : Config g.Y (d+1)) (x y : g.X) :
    localScale D α V y ≤ Real.exp (α*siteDist (g.index x) (g.index y))*localScale D α V x := by
  unfold localScale
  have he : 1 ≤ Real.exp (α*siteDist (g.index x) (g.index y)) := Real.one_le_exp (by positivity)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hb _) he)
    (GradCoordinateMoments.edgeAverage_shift hα _ _ _)

theorem generator_average_le (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 ≤ α) (hτα : τ ≤ α)
    (hV : V ∈ chart τ) (hw : Tangent V w) {ρ S S₁ : ℝ} (hρ : 8*α ≤ ρ)
    (hS : ∀ X : Site R R, ∑ Y, Real.exp (-(ρ/2)*siteDist X Y) ≤ S)
    (hS₁ : ∀ X : Site R R, ∑ Y, Real.exp (-1*siteDist X Y) ≤ S₁)
    (X : Site R R) {l : ℝ} (hl : edgeAverage α (ambientConfig V) X ≤ l) (hl1 : l ≤ 1) :
    edgeAverage ρ (fun Y => spinGenerator (V Y : Amb n) (w Y)) X ≤
      (20*Real.exp (4*α)*Real.sqrt (Real.exp 1*S₁)*S) * (bvar α V w X+l*‖w X‖) := by
  let h := fun Y => spinGenerator (V Y : Amb n) (w Y)
  set U := bvar α V w X+l*‖w X‖
  have hl0 : 0 ≤ l := (GradCoordinateMoments.edgeAverage_nonneg ..).trans hl
  have hB := bvar_nonneg (V := V) (w := w) α X
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have h₁ : 0 ≤ S₁ :=
    (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans (hS₁ X)
  have hdist (Y Z : Site R R) (hYZ : siteDist Y Z = 1) :
      (siteDist X Z : ℝ) ≤ siteDist X Y+1 := by
    have h := PathGeometry.dist_triangle X Y Z
    rw [hYZ] at h
    exact_mod_cast h
  have hpath (Y : Site R R) : ‖h Y - h X‖ ≤ 10 * Real.exp (4*α*siteDist X Y)*U :=
    (coarse_paths hτ hτ1 hα hτα hV hw X Y hl hl1).2.2
  have hbound (Y Z : Site R R) (hYZ : siteDist Y Z = 1) :
      ‖h Z-h Y‖ ≤ (20*Real.exp (4*α)*U)*Real.exp (4*α*siteDist X Y) := by
    let A := Real.exp (4*α*siteDist X Y)
    have hAZ : Real.exp (4*α*siteDist X Z) ≤ A*Real.exp (4*α) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (hdist Y Z hYZ)
        (show 0 ≤ 4*α by positivity)]
    have hAY : A ≤ A*Real.exp (4*α) :=
      le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp (by positivity))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (h X) _).trans ?_
    rw [norm_sub_rev (h X) (h Y)]
    calc
      _ ≤ 10*Real.exp (4*α*siteDist X Z)*U + 10*A*U :=
        add_le_add (hpath Z) (hpath Y)
      _ ≤ 10*(A*Real.exp (4*α))*U + 10*(A*Real.exp (4*α))*U := by
        gcongr
      _ = _ := by dsimp [A]; ring
  have hev (Y : Site R R) : edgeVariation h Y ≤
      (20*Real.exp (4*α)*U*Real.sqrt (Real.exp 1*S₁))*Real.exp (4*α*siteDist X Y) := by
    set c := (20*Real.exp (4*α)*U)*Real.exp (4*α*siteDist X Y)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hv : ∑ Z, (if siteDist Y Z = 1 then ‖h Z-h Y‖^2 else 0) ≤
        c^2*(Real.exp 1*S₁) := by
      refine (Finset.sum_le_sum (g := fun Z => c^2*Real.exp 1*Real.exp (-1*siteDist Y Z))
        fun Z _ => ?_).trans ?_
      · split_ifs with hz
        · rw [hz, Nat.cast_one, mul_assoc, ← Real.exp_add]
          simp only [add_neg_cancel, Real.exp_zero, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbound Y Z hz) 2
        · positivity
      · rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hS₁ Y) (by positivity)).trans_eq (by ring)
    refine (Real.sqrt_le_sqrt hv).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    dsimp [c]
    ring
  unfold edgeAverage
  refine (Finset.sum_le_sum
    (g := fun Y => (20*Real.exp (4*α)*U*Real.sqrt (Real.exp 1*S₁)) *
      Real.exp (-(ρ/2)*siteDist X Y)) fun Y _ => ?_).trans ?_
  · refine (mul_le_mul_of_nonneg_left (hev Y) (Real.exp_nonneg _)).trans ?_
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (show 4*α ≤ ρ/2 by linarith)
      (Nat.cast_nonneg (siteDist X Y))]
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hS X) (by positivity)).trans_eq (by ring)

end
end SigmaModel.GradVelocityExpansion
