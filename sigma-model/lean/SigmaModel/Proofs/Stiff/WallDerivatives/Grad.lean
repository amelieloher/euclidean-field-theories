module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Sums
public import SigmaModel.Proofs.Stiff.Convexity.Bounds
public import SigmaModel.Proofs.Stiff.Convexity.History

/-!
# ConditionalWallDerivatives: the force at one site after removing its own term

P2:L2552–2557. The terms of the other sites do not depend on the coordinate of this site, so
the force which is left is that of the potential without penalties and of the history term.
-/

public section

open MeasureTheory

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity

variable {g : Grid} {d : ℕ}

/-- The force at one site of the potential with its own site term removed. -/
theorem site_grad (S : Setup g d) (hD : S.D.tests.Valid)
    (hA : (g.A S.D.φ S.D.incoming.K).transpose = g.A S.D.φ S.D.incoming.K)
    {CT rate Ch ch vh K₁ K₂ : ℝ} (hCT : 0 ≤ CT) (hrate : 0 ≤ rate) (hjets : S.JetBounds CT rate)
    (hCh : 0 ≤ Ch) (hch : 0 ≤ ch) (hvh : 0 ≤ vh) (hH : S.D.HistoryControl Ch ch vh)
    (hV : S.V ∈ chart (2*S.D.tests.τ)) (hb : 1 ≤ S.D.b) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖)
    (N : ℕ) (x : g.X) (z : EuclidCoords g.X d) :
    ‖euclidSite (euclidGrad (fun z => S.D.WM S.V S.E N z -
        S.D.b⁻¹ * wallSite S.D.radial S.D.tests S.D.wallCut N
          (fun y => S.D.centreCoord S.V S.E y) x z -
        penExtension S.D.tests S.D.penCut
          (radialChord S.D.radial (euclidSite z x) (S.D.centreCoord S.V S.E x))) z) x‖ ≤
      CT * S.D.tests.τ^3 + Ch * K₁ +
        ∑ y, |g.A S.D.φ S.D.incoming.K x y| * ‖euclidSite z y‖ := by
  set v : g.X → Amb d := fun y => S.D.centreCoord S.V S.E y with hv
  have hb0 : 0 < S.D.b := lt_of_lt_of_le one_pos hb
  set Φ := siteProfile S.D.tests S.D.penCut S.D.wallCut N S.D.b with hΦ
  have hΦd : Differentiable ℝ Φ :=
    (contDiff_twicePrim (site_density hD S.D.penCut S.D.wallCut N hb0).smooth).differentiable
      (by simp)
  set F : g.X → Amb d → ℝ := fun y w => Φ (chordFun S.D.radial (v y) w) with hF
  have hFd : ∀ y, Differentiable ℝ (F y) := fun y =>
    hΦd.comp ((chordFun_contDiff S.D.radial (v y)).differentiable (by simp))
  have hFz : ∀ y, DifferentiableAt ℝ (fun z : EuclidCoords g.X d => F y (siteL y z)) z :=
    fun y => ((hFd y).comp (siteL y).differentiable) z
  set G : EuclidCoords g.X d → ℝ := fun z => S.D.W S.V S.E z - S.hist z / S.D.b +
    ∑ y ∈ Finset.univ.erase x, F y (siteL y z) with hG
  have he : (fun z => S.D.WM S.V S.E N z -
      S.D.b⁻¹ * wallSite S.D.radial S.D.tests S.D.wallCut N v x z -
      penExtension S.D.tests S.D.penCut
        (radialChord S.D.radial (euclidSite z x) (S.D.centreCoord S.V S.E x))) = G := by
    funext w
    have hJ : S.D.J S.V S.E N w = -(S.hist w) / S.D.b + ∑ y, F y (siteL y w) := by
      unfold ConditionalData.J
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun y _ => ?_)
      change _ = Φ (chordFun S.D.radial (v y) (euclidSite w y))
      rw [hΦ, siteProfile_eq hD, radialChord_eq]
    have hx : F x (siteL x w) = penExtension S.D.tests S.D.penCut
        (radialChord S.D.radial (euclidSite w x) (S.D.centreCoord S.V S.E x)) +
        wallSite S.D.radial S.D.tests S.D.wallCut N v x w / S.D.b := by
      change Φ (chordFun S.D.radial (v x) (euclidSite w x)) = _
      rw [hΦ, siteProfile_eq hD, wallSite, radialChord_eq]
    change S.D.W S.V S.E w + S.D.J S.V S.E N w - _ - _ = _
    rw [hJ, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx, hG]
    ring
  rw [he]
  have hWd : DifferentiableAt ℝ (S.D.W S.V S.E) z :=
    S.W_jets.1.differentiable (by simp) z
  have hhd : DifferentiableAt ℝ S.hist z :=
    (S.hist_jets hH hV).1.differentiable (by simp) z
  have h0 : 0 ≤ CT * S.D.tests.τ^3 + Ch * K₁ +
      ∑ y, |g.A S.D.φ S.D.incoming.K x y| * ‖euclidSite z y‖ :=
    add_nonneg (add_nonneg (mul_nonneg hCT (pow_nonneg S.tau_pos.le 3)) (mul_nonneg hCh hK₁))
      (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  refine norm_grad_le G z x h0 fun u => ?_
  have hsum : HasFDerivAt (fun z => ∑ y ∈ Finset.univ.erase x, F y (siteL y z))
      (∑ y ∈ Finset.univ.erase x,
        fderiv ℝ (fun z : EuclidCoords g.X d => F y (siteL y z)) z) z :=
    HasFDerivAt.fun_sum fun y _ => (hFz y).hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ (S.D.W S.V S.E) z - S.D.b⁻¹ • fderiv ℝ S.hist z +
      ∑ y ∈ Finset.univ.erase x,
        fderiv ℝ (fun z : EuclidCoords g.X d => F y (siteL y z)) z) z := by
    refine (hWd.hasFDerivAt.sub ?_).add hsum
    have h := hhd.hasFDerivAt.const_mul S.D.b⁻¹
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => div_eq_inv_mul _ _)
  have hzero : (∑ y ∈ Finset.univ.erase x,
      fderiv ℝ (fun z : EuclidCoords g.X d => F y (siteL y z)) z) (insL x u) = 0 := by
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [fderiv_site (hFd y), ite_eq_right (Finset.ne_of_mem_erase hy), map_zero]
  have hrest := S.rest_grad_bound hCT hrate hjets z x u
  have hhist := (S.hist_bounds hH hCh hvh hV hK₁ hK₂ hK z).1 x u
  rw [hGd.fderiv, _root_.add_apply, hzero, add_zero, _root_.sub_apply,
    S.fderiv_W hA, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have ha : S.aform z (insL x u) ≤
      (∑ y, |g.A S.D.φ S.D.incoming.K x y| * ‖euclidSite z y‖) * ‖u‖ := by
    rw [S.aform_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [siteL_insL, ite_eq_left rfl]
      have h1 : g.A S.D.φ S.D.incoming.K y x = g.A S.D.φ S.D.incoming.K x y :=
        congrFun (congrFun hA x) y
      rw [h1]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
      rw [(S.e y).norm_map, (S.e x).norm_map]
      rfl
    · intro w _ hw
      rw [siteL_insL, ite_eq_right hw, map_zero, inner_zero_right, mul_zero]
    · simp
  have hh : -(S.D.b⁻¹ * fderiv ℝ S.hist z (insL x u)) ≤ Ch * K₁ * ‖u‖ := by
    have h1 : |S.D.b⁻¹ * fderiv ℝ S.hist z (insL x u)| ≤
        Ch * Real.exp (-ch * S.D.b) * K₁ * ‖u‖ := by
      rw [abs_mul, abs_inv, abs_of_pos hb0]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hb)).trans hhist
    refine (neg_le_abs _).trans (h1.trans ?_)
    have h2 : Real.exp (-ch * S.D.b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hch) hb0.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCh h2) hK₁) (norm_nonneg _)
  have hr := (le_abs_self _).trans hrest
  linarith

end SigmaModel.ConditionalWallDerivatives
