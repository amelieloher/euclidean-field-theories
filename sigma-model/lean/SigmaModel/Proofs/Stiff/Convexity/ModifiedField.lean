module

public import SigmaModel.Proofs.Stiff.Convexity.Field
public import SigmaModel.Proofs.Stiff.Convexity.Modified

/-!
# The modified potential at one field

p.cpt.inverse, P2:L2559–2564: convexity of the modified potential, and an exponentially
small gradient at the minimiser of the regular one.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset Set SigmaModel.Compact SigmaModel.Stiff

variable {g : Grid} {d : ℕ}

private theorem fderiv2_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h k : E → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (hk : ContDiff ℝ 2 k)
    (c : ℝ) :
    (∀ z, fderiv ℝ (fun z => (f z - h z / c) + k z) z =
      fderiv ℝ f z - c⁻¹ • fderiv ℝ h z + fderiv ℝ k z) ∧
    ∀ z, fderiv ℝ (fderiv ℝ fun z => (f z - h z / c) + k z) z =
      fderiv ℝ (fderiv ℝ f) z - c⁻¹ • fderiv ℝ (fderiv ℝ h) z + fderiv ℝ (fderiv ℝ k) z := by
  have h1 : ∀ z, fderiv ℝ (fun z => (f z - h z / c) + k z) z =
      fderiv ℝ f z - c⁻¹ • fderiv ℝ h z + fderiv ℝ k z := by
    intro z
    have e : (fun z => (f z - h z / c) + k z) = fun z => (f z - c⁻¹ * h z) + k z := by
      funext w
      rw [div_eq_inv_mul]
    rw [e]
    exact (((hf.differentiable (by simp) z).hasFDerivAt.sub
      ((hh.differentiable (by simp) z).hasFDerivAt.const_mul c⁻¹)).add
      (hk.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨h1, fun z => ?_⟩
  have d1 : ∀ {u : E → ℝ}, ContDiff ℝ 2 u → DifferentiableAt ℝ (fderiv ℝ u) z := fun hu =>
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  rw [show fderiv ℝ (fun z => (f z - h z / c) + k z) =
    fun z => fderiv ℝ f z - c⁻¹ • fderiv ℝ h z + fderiv ℝ k z from funext h1]
  exact (((d1 hf).hasFDerivAt.sub ((d1 hh).hasFDerivAt.const_smul c⁻¹)).add
    (d1 hk).hasFDerivAt).fderiv

private theorem two_of_jets {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ}
    (hu : Bg.HasPolynomialJets u) : ContDiff ℝ 2 u :=
  hu.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)

variable {S : Setup g d} {cP B a rate r CT cstar : ℝ}

/-- The modified potential is convex with a Hessian envelope, and its gradient at a point
where every chord is flat comes from the history term only. -/
theorem Small.modified (h : Small S cP B a rate r CT cstar) {Ch ch vh K₁ K₂ η : ℝ}
    (hCh : 0 < Ch) (hvh : 0 < vh) (hrv : r ≤ vh)
    (hηdef : η = Ch * Real.exp (-ch * S.D.b) * (K₁^2 + K₂ + K₁))
    (hηm : η * momentConst g.L r ≤ 1/2)
    (hηr : η * (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤
      cP / (g.L : ℝ)^2 / 4)
    (hb : 1 ≤ S.D.b) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK : ∀ x z v w, ‖fderiv ℝ (S.spinSite x) z v‖ ≤ K₁ * ‖v‖ ∧
      ‖fderiv ℝ (fderiv ℝ (S.spinSite x)) z v w‖ ≤ K₂ * ‖v‖ * ‖w‖)
    (hHist : S.D.HistoryControl Ch ch vh) (hV : S.V ∈ chart (2 * S.D.tests.τ))
    {k : ℝ → ℝ} {s₀ s₁ : ℝ} (hk : Density k s₀ s₁) (hv : ∀ x, ‖S.centre x‖ ≤ 1/4) :
    let F := fun z => (S.D.W S.V S.E z - S.hist z / S.D.b) +
      siteSum S.D.radial k S.centre z
    (∃ Bm : g.X → g.X → ℝ, EuclidPotential F (cstar / (g.L : ℝ)^2) ∧
      ConditionalRange cstar (B+1) F ∧
      (letI := CompactMinimumTools.siteMetric g.fine
       EuclidRange F Bm (cstar / g.L) (B+1))) ∧
    ∀ zstar : EuclidCoords g.X d, fderiv ℝ (S.D.W S.V S.E) zstar = 0 →
      (∀ x, chordFun S.D.radial (S.centre x) (siteL x zstar) ≤ s₀) →
      ∀ x, ‖euclidSite (euclidGrad F zstar) x‖ ≤ η / S.D.b := by
  intro F
  set b := S.D.b with hbdef
  have hb0 : 0 < b := by linarith
  obtain ⟨hAs, hco, hmomA, _, _, _⟩ := h.precision
  have hη0 : 0 ≤ η := by
    rw [hηdef]
    have := (Real.exp_pos (-ch * b)).le
    positivity
  have hhj : Bg.HasPolynomialJets (fun z => S.hist z / b) := by
    have e : (fun z => S.hist z / b) = fun z => S.hist z * b⁻¹ := by
      funext z
      rw [div_eq_mul_inv]
    rw [e]
    exact Bg.Homotopy.jets_mul (S.hist_jets hHist hV) (Bg.Homotopy.jets_const _)
  have hsj := siteSum_jets S.D.radial hk S.centre
  have hFj : Bg.HasPolynomialJets F :=
    Bg.Homotopy.jets_add (Bg.Homotopy.jets_sub S.W_jets hhj) hsj
  obtain ⟨hF1, hF2⟩ := fderiv2_three (two_of_jets S.W_jets)
    (two_of_jets (S.hist_jets hHist hV)) (two_of_jets hsj) b
  obtain ⟨κ, hκ, hP⟩ := siteSum_blocks S.D.radial hk S.centre hv
  have hhb := S.hist_bounds hHist hCh.le hvh.le hV hK₁ hK₂ hK
  set e := Ch * Real.exp (-ch * b) with hedef
  have he : 0 ≤ e := mul_nonneg hCh.le (Real.exp_pos _).le
  have hbi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hbi0 : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  have he2 : e * (K₁^2 + K₂) ≤ η := by
    rw [hηdef]
    exact mul_le_mul_of_nonneg_left (by linarith) he
  have he1 : e * K₁ ≤ η := by
    rw [hηdef]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg K₁]) he
  have hR : ∀ z x y (v w : Amb d),
      |(fderiv ℝ (fderiv ℝ S.rest) z - b⁻¹ • fderiv ℝ (fderiv ℝ S.hist) z)
        (insL x v) (insL y w)| ≤
      (CT * S.D.tests.τ^2 + η) * Real.exp (-r * siteDist (g.index x) (g.index y)) *
        ‖v‖ * ‖w‖ := by
    intro z x y v w
    rw [_root_.sub_apply, _root_.sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have h1 : |b⁻¹ * fderiv ℝ (fderiv ℝ S.hist) z (insL x v) (insL y w)| ≤
        η * Real.exp (-r * siteDist (g.index x) (g.index y)) * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_of_nonneg hbi0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hbi).trans (((hhb z).2 x y v w).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul he2 (exp_rate_mono hrv x y) (Real.exp_pos _).le hη0)
        (norm_nonneg v)) (norm_nonneg w)
    refine (abs_sub _ _).trans ((add_le_add (h.rest_block z x y v w) h1).trans_eq ?_)
    ring
  have hεT : 0 ≤ CT * S.D.tests.τ^2 := mul_nonneg h.CT_pos.le (sq_nonneg _)
  have hmom : (CT * S.D.tests.τ^2 + η) * momentConst g.L r ≤ 1 := by
    rw [add_mul]
    linarith [h.mom]
  have hrow : (CT * S.D.tests.τ^2 + η) *
      (((g.L : ℝ)+1)^2 * DriftHighPrediction.latticeExpSum r) ≤ cP / (g.L : ℝ)^2 / 2 := by
    rw [add_mul]
    linarith [h.row]
  have hHess : ∀ z u w, fderiv ℝ (fderiv ℝ F) z u w = S.aform u w +
      (fderiv ℝ (fderiv ℝ S.rest) z - b⁻¹ • fderiv ℝ (fderiv ℝ S.hist) z) u w +
      fderiv ℝ (fderiv ℝ (siteSum S.D.radial k S.centre)) z u w := by
    intro z u w
    rw [hF2 z, _root_.add_apply, _root_.add_apply, _root_.sub_apply, _root_.sub_apply,
      S.fderiv2_W hAs, _root_.sub_apply, _root_.sub_apply]
    ring
  have hfacts := S.potential_facts h.legal hAs (r := r) (ε := CT * S.D.tests.τ^2 + η) (κ := κ)
    h.r_pos (add_nonneg hεT hη0) hκ h.cstar_pos h.cstar_r h.cstar_a h.cstar_cP h.B_pos.le hco
    hmomA hmom hrow F hFj _ _ hHess hR hP
    (fun z u => siteSum_hess_nonneg S.D.radial hk S.centre z u)
  refine ⟨⟨_, hfacts⟩, fun zstar hd0 hflat x => ?_⟩
  refine norm_grad_le _ _ _ (div_nonneg hη0 hb0.le) fun u => (le_abs_self _).trans ?_
  have hz : fderiv ℝ (siteSum S.D.radial k S.centre) zstar (insL x u) = 0 :=
    fderiv_siteSum_zero S.D.radial hk S.centre zstar _ hflat
  rw [hF1 zstar, _root_.add_apply, _root_.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hz, hd0, _root_.zero_apply, zero_sub, add_zero, abs_neg, abs_mul,
    abs_of_nonneg hbi0, div_mul_eq_mul_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (((hhb zstar).1 x u).trans ?_) hbi0
  exact mul_le_mul_of_nonneg_right he1 (norm_nonneg _)

end SigmaModel.ConditionalConvexity
