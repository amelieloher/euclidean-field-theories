module

public import SigmaModel.Proofs.Stiff.Interpolation.Shape
public import SigmaModel.Proofs.Stiff.Interpolation.Site
public import SigmaModel.Proofs.Stiff.Interpolation.Moments
public import SigmaModel.Proofs.Euclid.Radius.Penalty

/-!
# ConditionalInterpolation: the wall integral
P2:L2552–2557: the penalty moment estimate applied to the smoothed wall of one site, with
the other site terms pairing nonnegatively with the radial displacement.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The radial pairing at one site. -/
theorem sum_grad_eq (F : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) (x : ι)
    (w : Amb d) :
    ∑ k, w k * euclidGrad F z (x,k) = fderiv ℝ F z (ins x w) := by
  rw [ins_eq_sum x w, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private theorem fderiv_site {f : Amb d → ℝ} (hf : Differentiable ℝ f) (z : EuclidCoords ι d)
    (x : ι) (w : Amb d) :
    fderiv ℝ (fun z => f (siteL x z)) z (ins x w) = fderiv ℝ f (euclidSite z x) w := by
  rw [first_comp (hf _) (siteL x).differentiableAt, (siteL x).fderiv, siteL_ins,
    ite_eq_left rfl]
  rfl

/-- The moment of one plus the smoothed wall at one site. -/
theorem wall_moment (S : Shape ι d) {lam β β₁ M₂ : ℝ} {P : ι → ι → ℝ}
    (hS : S.Good lam β β₁ M₂ P) {γ b : ℝ} (hb : 0 < b) (hW : EuclidPotential S.W γ)
    (x : ι) (z0 : EuclidCoords ι d) (hv : ∀ y, ‖euclidSite z0 y‖ ≤ 1/8)
    (χ : PassProfile (1/4) (1/2)) {ηp ηw : ℝ → ℝ} {cp Sp cw Sw : ℝ}
    (hηp : Hump ηp cp Sp) (hηw : Hump ηw cw Sw)
    (hs : ∀ y u, S.s y u = siteFn ηp χ (euclidSite z0 y) u +
      b⁻¹ * siteFn ηw χ (euclidSite z0 y) u)
    (j : ℕ) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ s, ramp ηw s ≤ 2 * j → slope ηw s ≤ A)
    {F D₁ A₀ : ℝ} (hF : 0 ≤ F)
    (hlp : ∀ y, eLpNorm (fun z => siteDev z0 y z ^ 2) ((j+1 : ℕ) : ℝ≥0∞) (euclidLaw b S.W) ≤
      ENNReal.ofReal F)
    (hint : ∫ z, siteDev z0 x z ^ 2 ∂euclidLaw b S.W ≤ F)
    (hA₀ : ∑ y, |S.A x y| ≤ A₀) (hD₁ : β₁ + (∑ y, |S.A x y|) / 8 ≤ D₁) :
    let f := fun z => 1 + siteFn ηw χ (euclidSite z0 x) (euclidSite z x)
    MemLp f ((j+1 : ℕ) : ℝ≥0∞) (euclidLaw b S.W) ∧
      euclidLp (euclidLaw b S.W) ((j+1 : ℕ) : ℝ≥0) f ≤
        2 * (d + 1 + b * (D₁ + (D₁ + 2 * A₀) * F)) +
          (((2*j : ℕ) + 1 : ℝ)^(j+1) +
            2*j*((2*j : ℕ) + 1 : ℝ)^j*(3*A)*(1+F)) ^ (1 / ((j+1 : ℕ) : ℝ)) := by
  intro f
  set μ := euclidLaw b S.W with hμ
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b S.W hb hW).2.2.1
  set g : EuclidCoords ι d → ℝ :=
    fun z => siteFn ηw χ (euclidSite z0 x) (siteL x z) with hg
  set G : EuclidCoords ι d → ℝ := fun z => S.form z z / 2 + S.R z with hG
  have hsw : Differentiable ℝ (siteFn ηw χ (euclidSite z0 x)) :=
    (site_polyJets hηw).1.differentiable (by simp)
  have hsp : Differentiable ℝ (siteFn ηp χ (euclidSite z0 x)) :=
    (site_polyJets hηp).1.differentiable (by simp)
  have hgj : PolyJets g := polyJets_comp (site_polyJets hηw) (polyJets_clm (siteL x))
  have hGj : PolyJets G := polyJets_add (half_form_polyJets S.form) hS.R_jets
  have hsub : ∀ z, euclidSite (z - z0) x = euclidSite z x - euclidSite z0 x := fun z => by
    rw [← siteL_apply, map_sub]
    rfl
  have hdot : ∀ (F : EuclidCoords ι d → ℝ) z,
      (∑ k, (z (x,k) - z0 (x,k)) * euclidGrad F z (x,k)) =
        fderiv ℝ F z (ins x (euclidSite z x - euclidSite z0 x)) := by
    intro F z
    rw [← sum_grad_eq]
    rfl
  have h1 : ∀ z, 0 ≤ g z ∧ g z ≤ ∑ k, (z (x,k) - z0 (x,k)) * euclidGrad g z (x,k) := by
    intro z
    refine ⟨site_nonneg hηw _, ?_⟩
    rw [hdot, hg, fderiv_site hsw]
    exact site_le_pairing hηw (hv x) _
  have h2 : ∀ z, 0 ≤ ∑ k, (z (x,k) - z0 (x,k)) *
      euclidGrad (fun u => S.W u - b⁻¹ * g u - G u) z (x,k) := by
    intro z
    have e : (fun u => S.W u - b⁻¹ * g u - G u) =
        fun u => (∑ y, S.s y (siteL y u)) - b⁻¹ * g u := by
      funext u
      simp only [Shape.W, hG]
      ring
    have hsum : DifferentiableAt ℝ (fun u => ∑ y, S.s y (siteL y u)) z :=
      (siteSum_smooth (Shape.s_smooth hS)).differentiable (by simp) z
    have hgd : DifferentiableAt ℝ g z := hgj.1.differentiable (by simp) z
    have hx : S.s x = fun u => siteFn ηp χ (euclidSite z0 x) u +
        b⁻¹ * siteFn ηw χ (euclidSite z0 x) u := funext (hs x)
    have hpair : fderiv ℝ (fun u => ∑ y, S.s y (siteL y u)) z
          (ins x (euclidSite z x - euclidSite z0 x)) =
        fderiv ℝ (S.s x) (euclidSite z x) (euclidSite z x - euclidSite z0 x) := by
      rw [siteSum_fderiv (Shape.s_smooth hS), Finset.sum_eq_single x]
      · rw [← siteL_apply x (ins x _), siteL_ins, ite_eq_left rfl]
      · intro y _ hy
        rw [← siteL_apply y (ins x _), siteL_ins, ite_eq_right hy, map_zero]
      · simp
    rw [hdot, e, fderiv_fun_sub hsum (hgd.const_mul _), fderiv_const_mul hgd,
      sub_apply, smul_apply, hpair, hg,
      fderiv_site hsw, hx, fderiv_fun_add (hsp _) ((hsw _).const_mul _),
      fderiv_const_mul (hsw _), add_apply, smul_apply, add_sub_cancel_right]
    exact (site_nonneg hηp _).trans (site_le_pairing hηp (hv x) _)
  have h3 : ∀ z, g z ≤ 2*j →
      |∑ k, (z (x,k) - z0 (x,k)) * euclidGrad g z (x,k)| ≤
        (3*A) * (1 + ‖euclidSite (z - z0) x‖ ^ 2) := by
    intro z hz
    rw [hdot, hg, fderiv_site hsw, hsub]
    exact site_pairing_le hηw (hv x) (hA _ hz)
  have hpen := EuclidPenaltyMoment.proof d j γ b (3*A) S.W g G z0 x hb (by positivity) hW
    hgj hGj h1 h2 h3
  obtain ⟨hm, hle⟩ := hpen
  refine ⟨hm, hle.trans (add_le_add ?_ ?_)⟩
  swap
  · have h0 : 0 ≤ ∫ z, ‖euclidSite (z - z0) x‖ ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint) (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  -- the norm of the source of the estimate
  set L : EuclidCoords ι d → ℝ := fun z =>
    (d : ℝ) + 1 + b * ‖euclidSite (z - z0) x‖ * ‖euclidSite (euclidGrad G z) x‖ with hL
  have hA₀0 : 0 ≤ ∑ y, |S.A x y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD₁0 : 0 ≤ D₁ := by
    have := hS.β₁_nonneg
    linarith
  have hA₀' : 0 ≤ A₀ := hA₀0.trans hA₀
  have hgrad : ∀ z, ‖euclidSite (euclidGrad G z) x‖ ≤
      D₁ + ∑ y, |S.A x y| * siteDev z0 y z := by
    intro z
    have h0 : 0 ≤ D₁ + ∑ y, |S.A x y| * siteDev z0 y z :=
      add_nonneg hD₁0 (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    refine grad_site_le h0 fun v => (Shape.base_grad_le hS z x v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hz : ∀ y, ‖euclidSite z y‖ ≤ siteDev z0 y z + 1/8 := fun y => by
      have e : euclidSite (z - z0) y = euclidSite z y - euclidSite z0 y := by
        rw [← siteL_apply, map_sub]
        rfl
      unfold siteDev
      rw [e]
      have := norm_le_norm_sub_add (euclidSite z y) (euclidSite z0 y)
      linarith [hv y]
    have hsum : ∑ y, |S.A x y| * ‖euclidSite z y‖ ≤
        (∑ y, |S.A x y| * siteDev z0 y z) + (∑ y, |S.A x y|) / 8 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      refine (mul_le_mul_of_nonneg_left (hz y) (abs_nonneg _)).trans_eq ?_
      ring
    linarith
  set c₀ : ℝ := d + 1 + b * D₁ with hc₀
  set c₁ : ℝ := b * (D₁ + ∑ y, |S.A x y|) with hc₁
  set e : ι → ℝ := fun y => b * |S.A x y| with he
  have hpoint : ∀ z, ‖L z‖ ≤
      c₀ + c₁ * siteDev z0 x z ^ 2 + ∑ y, e y * siteDev z0 y z ^ 2 := by
    intro z
    have hr : 0 ≤ siteDev z0 x z := norm_nonneg _
    have h0 : 0 ≤ L z := by
      rw [hL]
      positivity
    rw [Real.norm_of_nonneg h0]
    have h4 : siteDev z0 x z * (D₁ + ∑ y, |S.A x y| * siteDev z0 y z) ≤
        D₁ + (D₁ + ∑ y, |S.A x y|) * siteDev z0 x z ^ 2 +
          ∑ y, |S.A x y| * siteDev z0 y z ^ 2 := by
      have hD : siteDev z0 x z * D₁ ≤ D₁ + D₁ * siteDev z0 x z ^ 2 := by
        have : siteDev z0 x z ≤ 1 + siteDev z0 x z ^ 2 := by
          nlinarith [sq_nonneg (siteDev z0 x z - 1)]
        refine (mul_le_mul_of_nonneg_right this hD₁0).trans_eq ?_
        ring
      have hAs : siteDev z0 x z * (∑ y, |S.A x y| * siteDev z0 y z) ≤
          (∑ y, |S.A x y|) * siteDev z0 x z ^ 2 + ∑ y, |S.A x y| * siteDev z0 y z ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have h5 : siteDev z0 x z * siteDev z0 y z ≤ siteDev z0 x z ^ 2 + siteDev z0 y z ^ 2 := by
          nlinarith [sq_nonneg (siteDev z0 x z - siteDev z0 y z), sq_nonneg (siteDev z0 x z),
            sq_nonneg (siteDev z0 y z)]
        refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h5 (abs_nonneg (S.A x y))).trans_eq
          (mul_add _ _ _))
        ring
      rw [mul_add, add_mul]
      linarith
    have h6 : L z ≤ d + 1 + b * (siteDev z0 x z * (D₁ + ∑ y, |S.A x y| * siteDev z0 y z)) := by
      simp only [hL]
      rw [mul_assoc]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgrad z) hr) hb.le)
    have h9 : ∑ y, e y * siteDev z0 y z ^ 2 = b * ∑ y, |S.A x y| * siteDev z0 y z ^ 2 := by
      rw [Finset.mul_sum, he]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    refine h6.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hb.le)).trans_eq ?_)
    rw [h9, hc₀, hc₁]
    ring
  have hp1 : (1 : ℝ≥0∞) ≤ ((j+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos j
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hc₁0 : 0 ≤ c₁ := mul_nonneg hb.le (add_nonneg hD₁0 hA₀0)
  have he0 : ∀ y, 0 ≤ e y := fun y => mul_nonneg hb.le (abs_nonneg _)
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ y,
      eLpNorm (c • fun z => siteDev z0 y z ^ 2) ((j+1 : ℕ) : ℝ≥0∞) μ ≤
        ENNReal.ofReal (c * F) := by
    intro c hc y
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hc, ENNReal.ofReal_mul hc]
    exact mul_le_mul' le_rfl (hlp y)
  set T₀ : EuclidCoords ι d → ℝ := fun _ => c₀ with hT₀
  set T₁ : EuclidCoords ι d → ℝ := c₁ • fun z => siteDev z0 x z ^ 2 with hT₁
  set T₂ : ι → EuclidCoords ι d → ℝ := fun y => e y • fun z => siteDev z0 y z ^ 2 with hT₂
  have hm0 : AEStronglyMeasurable T₀ μ := aestronglyMeasurable_const
  have hLc : Continuous L := by
    have hd : Continuous (fderiv ℝ G) := hGj.1.continuous_fderiv (by simp)
    have hgr : Continuous fun z => euclidSite (euclidGrad G z) x :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => hd.clm_apply continuous_const)
    exact continuous_const.add
      ((continuous_const.mul (siteDev_continuous z0 x)).mul hgr.norm)
  have hbound : eLpNorm L ((j+1 : ℕ) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (c₀ + c₁ * F + ∑ y, e y * F) := by
    have hmono : eLpNorm L ((j+1 : ℕ) : ℝ≥0∞) μ ≤
        eLpNorm (T₀ + T₁ + ∑ y, T₂ y) ((j+1 : ℕ) : ℝ≥0∞) μ := by
      refine eLpNorm_mono_real hLc.aestronglyMeasurable fun z => (hpoint z).trans_eq ?_
      simp only [Pi.add_apply, Finset.sum_apply, hT₀, hT₁, hT₂, Pi.smul_apply, smul_eq_mul]
    have h0 : eLpNorm T₀ ((j+1 : ℕ) : ℝ≥0∞) μ = ENNReal.ofReal c₀ := by
      rw [hT₀, eLpNorm_const c₀ (by positivity) (IsProbabilityMeasure.ne_zero μ),
        measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hc₀0]
    refine hmono.trans ((eLpNorm_add_le hp1).trans ?_)
    rw [ENNReal.ofReal_add (add_nonneg hc₀0 (mul_nonneg hc₁0 hF))
      (Finset.sum_nonneg fun y _ => mul_nonneg (he0 y) hF),
      ENNReal.ofReal_add hc₀0 (mul_nonneg hc₁0 hF),
      ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (he0 y) hF]
    refine add_le_add ((eLpNorm_add_le hp1).trans (add_le_add h0.le (hsm c₁ hc₁0 x))) ?_
    exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun y _ => hsm (e y) (he0 y) y)
  have hfin : c₀ + c₁ * F + ∑ y, e y * F ≤ d + 1 + b * (D₁ + (D₁ + 2 * A₀) * F) := by
    have e1 : ∑ y, e y * F = b * (∑ y, |S.A x y|) * F := by
      rw [he, ← Finset.sum_mul, ← Finset.mul_sum]
    have h7 : b * (∑ y, |S.A x y|) * F ≤ b * A₀ * F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ hb.le) hF
    rw [e1, hc₀, hc₁]
    nlinarith
  have h8 : 0 ≤ c₀ + c₁ * F + ∑ y, e y * F :=
    add_nonneg (add_nonneg hc₀0 (mul_nonneg hc₁0 hF))
      (Finset.sum_nonneg fun y _ => mul_nonneg (he0 y) hF)
  exact (ENNReal.toReal_le_of_le_ofReal h8 hbound).trans hfin

end SigmaModel.ConditionalInterpolation
