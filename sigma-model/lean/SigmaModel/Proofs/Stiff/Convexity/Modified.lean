module

public import SigmaModel.Proofs.Stiff.Convexity.Site
public import SigmaModel.Proofs.Stiff.Convexity.Penalty
public import SigmaModel.Proofs.Stiff.Convexity.History
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# The modified potential

p.cpt.inverse, P2:L2483–2489, L2559–2562: the regular potential, minus the history
logarithm over `b`, plus one convex site term of the chord to the centre at each site.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

/-- The sum of the site terms. -/
@[expose] noncomputable def siteSum {ι : Type} [Fintype ι]
    (χ : PassProfile (1/4) (1/2)) (k : ℝ → ℝ) (v : ι → Amb d) (z : EuclidCoords ι d) : ℝ :=
  ∑ x, siteFun χ k (v x) (siteL x z)

section Sites

variable {ι : Type} [Fintype ι] [DecidableEq ι] (χ : PassProfile (1/4) (1/2))
  {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) (v : ι → Amb d)

include hk

omit [DecidableEq ι] in
theorem siteSum_jets : Bg.HasPolynomialJets (siteSum χ k v) := by
  have h := Bg.Homotopy.jets_sum univ
    (f := fun (x : ι) (z : EuclidCoords ι d) => siteFun χ k (v x) (siteL x z)) fun x _ =>
      polynomialJets_of_temperate
        ((siteFun_temperate χ hk (v x)).comp (siteL x).hasTemperateGrowth)
  have e : siteSum χ k v = ∑ x, fun z => siteFun χ k (v x) (siteL x z) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact h

omit [DecidableEq ι] in
private theorem term_contDiff (x : ι) :
    ContDiff ℝ 2 (fun z : EuclidCoords ι d => siteFun χ k (v x) (siteL x z)) :=
  ((siteFun_contDiff χ hk (v x)).of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp
    (siteL x).contDiff

omit [DecidableEq ι] in
theorem fderiv_siteSum (z h : EuclidCoords ι d) :
    fderiv ℝ (siteSum χ k v) z h =
      ∑ x, fderiv ℝ (siteFun χ k (v x)) (siteL x z) (siteL x h) := by
  unfold siteSum
  rw [fderiv_fun_sum fun x _ => (term_contDiff χ hk v x).differentiable (by simp) z,
    _root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  have hf : DifferentiableAt ℝ (siteFun χ k (v x)) (0 + siteL x z) :=
    (siteFun_contDiff χ hk (v x)).differentiable (by simp) _
  have h1 := fderiv_comp_affine (siteL x) 0 hf h
  simp only [zero_add] at h1
  exact h1

omit [DecidableEq ι] in
theorem fderiv2_siteSum (z h h' : EuclidCoords ι d) :
    fderiv ℝ (fderiv ℝ (siteSum χ k v)) z h h' =
      ∑ x, fderiv ℝ (fderiv ℝ (siteFun χ k (v x))) (siteL x z) (siteL x h) (siteL x h') := by
  have hd : ∀ x : ι, DifferentiableAt ℝ
      (fderiv ℝ fun z : EuclidCoords ι d => siteFun χ k (v x) (siteL x z)) z := fun x =>
    ((term_contDiff χ hk v x).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have e : fderiv ℝ (siteSum χ k v) = fun z =>
      ∑ x, fderiv ℝ (fun z : EuclidCoords ι d => siteFun χ k (v x) (siteL x z)) z := by
    funext w
    exact fderiv_fun_sum fun x _ => (term_contDiff χ hk v x).differentiable (by simp) w
  rw [e, fderiv_fun_sum fun x _ => hd x, _root_.sum_apply, _root_.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  have hf : ContDiffAt ℝ 2 (siteFun χ k (v x)) (0 + siteL x z) :=
    ((siteFun_contDiff χ hk (v x)).of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have h1 := fderiv2_comp_affine (siteL x) 0 hf h h'
  simp only [zero_add] at h1
  exact h1

omit [DecidableEq ι] in
theorem siteSum_hess_nonneg (z h : EuclidCoords ι d) :
    0 ≤ fderiv ℝ (fderiv ℝ (siteSum χ k v)) z h h := by
  rw [fderiv2_siteSum χ hk]
  exact sum_nonneg fun x _ => siteFun_hess_nonneg χ hk _ _ _

/-- The site terms have diagonal blocks, bounded uniformly in the coordinates. -/
theorem siteSum_blocks (hv : ∀ x, ‖v x‖ ≤ 1/4) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z x y (a a' : Amb d),
      |fderiv ℝ (fderiv ℝ (siteSum χ k v)) z (insL x a) (insL y a')| ≤
        (if x = y then κ else 0) * ‖a‖ * ‖a'‖ := by
  have h := fun x => siteFun_hess_le χ hk (hv x)
  choose κ hκ0 hκ using h
  refine ⟨∑ x, κ x, sum_nonneg fun x _ => hκ0 x, fun z x y a a' => ?_⟩
  have h2 : ∀ c : ι, ContDiff ℝ 2 (siteFun χ k (v c)) := fun c =>
    (siteFun_contDiff χ hk (v c)).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have e : fderiv ℝ (fderiv ℝ (siteSum χ k v)) z (insL x a) (insL y a') =
      if x = y then fderiv ℝ (fderiv ℝ (siteFun χ k (v x))) (siteL x z) a a' else 0 := by
    rw [fderiv2_siteSum χ hk, sum_eq_single x]
    · rw [siteL_insL, ite_eq_left rfl, siteL_insL]
      split_ifs with h1
      · rfl
      · rw [map_zero]
    · intro c _ hc
      rw [siteL_insL, ite_eq_right hc, map_zero, _root_.zero_apply]
    · simp
  rw [e]
  split_ifs with hxy
  · have hb := form_bound (fderiv ℝ (fderiv ℝ (siteFun χ k (v x))) (siteL x z))
      (fun a b => fderiv2_symm (h2 x) _ a b) (fun w => siteFun_hess_nonneg χ hk _ _ w)
      (hκ0 x) (fun w => hκ x _ w) a a'
    refine hb.trans ?_
    gcongr
    exact single_le_sum (fun c _ => hκ0 c) (mem_univ x)
  · simp

omit [DecidableEq ι] in
/-- The force of the site terms vanishes when every chord is below the flat radius. -/
theorem fderiv_siteSum_zero (z h : EuclidCoords ι d)
    (hz : ∀ x, chordFun χ (v x) (siteL x z) ≤ s₀) : fderiv ℝ (siteSum χ k v) z h = 0 := by
  rw [fderiv_siteSum χ hk]
  refine sum_eq_zero fun x _ => ?_
  rw [siteFun_flat χ hk (hz x), _root_.zero_apply]

end Sites

/-- The density of the site term of the wall index `m`. -/
@[expose] noncomputable def modDensity (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (m : ℕ) (b : ℝ) : ℝ → ℝ :=
  fun t => penDensity D χ t + wallDensity D ψ m t / b

theorem modDensity_density (D : Tests) (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) :
    Density (modDensity D χ ψ m b) (min (D.kpen*D.δ) (D.σ^2/4))
      (max (max (D.kpen*D.δ) (4*D.σ^2)) (2*D.σ^2)) := by
  have hζ : 0 < D.ζ := hD.2.2.1
  have hs : 0 < D.kpen*D.δ := mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact (penDensity_density D χ hζ hs).add_div (wallDensity_density D hD ψ hm) hb

namespace Setup

variable (S : Setup g d)

/-- The centre coordinates of all sites. -/
@[expose] noncomputable def centre (x : g.X) : Amb d := S.D.centreCoord S.V S.E x

theorem WM_eq (m : ℕ)
    (hk : Continuous (penDensity S.D.tests S.D.penCut))
    (hl : Continuous (wallDensity S.D.tests S.D.wallCut m)) :
    S.D.WM S.V S.E m = fun z => (S.D.W S.V S.E z - S.hist z / S.D.b) +
      siteSum S.D.radial (modDensity S.D.tests S.D.penCut S.D.wallCut m S.D.b) S.centre z := by
  funext z
  change S.D.W S.V S.E z + S.D.J S.V S.E m z = _
  have h : S.D.J S.V S.E m z = -(S.hist z) / S.D.b +
      siteSum S.D.radial (modDensity S.D.tests S.D.penCut S.D.wallCut m S.D.b) S.centre z := by
    unfold ConditionalData.J siteSum
    congr 1
    refine sum_congr rfl fun x _ => ?_
    change penExtension S.D.tests S.D.penCut
        (radialChord S.D.radial (euclidSite z x) (S.centre x)) +
      wallApprox S.D.tests S.D.wallCut m
        (radialChord S.D.radial (euclidSite z x) (S.centre x)) / S.D.b = _
    rw [radialChord_eq, penExtension_eq, wallApprox_eq, twicePrim_add hk hl]
    rfl
  rw [h]
  ring

end Setup

end SigmaModel.ConditionalConvexity
