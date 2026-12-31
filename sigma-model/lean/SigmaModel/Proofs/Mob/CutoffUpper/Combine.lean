module

public import SigmaModel.Proofs.Mob.CutoffUpper.Local

/-! Assemble the local cutoff trial, L5666–L5669. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobCutoffUpperProof

open FormCalc Bg

noncomputable section

private theorem mismatch_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℂ} (hUm : AEStronglyMeasurable U μ) (hVm : AEStronglyMeasurable V μ)
    (hU : Integrable (fun q => ‖U q‖ ^ 2) μ)
    (hV : Integrable (fun q => ‖V q‖ ^ 2) μ)
    {e w C D a : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hw : 0 ≤ w)
    (hC : 0 ≤ C) (ha : a ≤ 1)
    (hu : w * (∫ q, ‖U q‖ ^ 2 ∂μ) ≤ a + C*e)
    (hv : w * (∫ q, ‖V q‖ ^ 2 ∂μ) ≤ D^2*e^2) :
    w * (∫ q, ‖U q + V q‖ ^ 2 ∂μ) ≤ a + (1+2*C+2*D^2)*e := by
  have hpoint (q : Ω) :
      ‖U q + V q‖ ^ 2 ≤ (1+e)*‖U q‖ ^ 2 + (1+e⁻¹)*‖V q‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    apply (le_of_mul_le_mul_left ?_ he)
    rw [mul_add, ← mul_assoc e (1+e⁻¹)]
    have hh : e*(1+e⁻¹) = e+1 := by field_simp
    rw [hh]
    nlinarith [sq_nonneg (e*‖U q‖ - ‖V q‖)]
  have hsum : Integrable (fun q => (1+e)*‖U q‖^2 + (1+e⁻¹)*‖V q‖^2) μ :=
    (hU.const_mul (1+e)).add (hV.const_mul (1+e⁻¹))
  have hInt : Integrable (fun q => ‖U q + V q‖ ^ 2) μ := by
    have hUl := (memLp_two_iff_integrable_sq_norm hUm).mpr hU
    have hVl := (memLp_two_iff_integrable_sq_norm hVm).mpr hV
    exact (memLp_two_iff_integrable_sq_norm (hUm.add hVm)).mp (hUl.add hVl)
  have hbound := mul_le_mul_of_nonneg_left (integral_mono hInt hsum hpoint) hw
  rw [integral_add (hU.const_mul _) (hV.const_mul _), integral_const_mul,
    integral_const_mul] at hbound
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+e by positivity)
  have hv' := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+e⁻¹ by positivity)
  have ha' : (1+e)*(a+C*e) ≤ a+(1+2*C)*e := by
    nlinarith [mul_le_mul_of_nonneg_left ha he.le,
      mul_le_mul_of_nonneg_left he1 (show 0 ≤ C*e by positivity)]
  have hd' : (1+e⁻¹)*(D^2*e^2) ≤ 2*D^2*e := by
    have heq : (1+e⁻¹)*(D^2*e^2) = D^2*e*(1+e) := by field_simp; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (show 1+e ≤ 2 by linarith)
      (show 0 ≤ D^2*e by positivity)).trans_eq (by ring)
  linarith only [hbound, hu', hv', ha', hd']

/-- Combining the integrated value and gradient errors gives the cutoff response estimate. -/
theorem cutoff_trial {R n : ℕ} [NeZero R] (hn : 3 ≤ n) (β z θ e Cp Cv Cg : ℝ)
    (hz : 0 < z) (hθ : 0 < θ) (he : 0 < e) (he1 : e ≤ 1)
    (hCp : 0 ≤ Cp) (hCv : 0 ≤ Cv) (hCg : 0 ≤ Cg)
    (a : Site R R) (s : ℕ) (hs : 0 < s) (hsR : s ≤ R)
    (b c : Site R R → ℂ) (hc : Function.support c ⊆ square a s)
    (u : ℝ) (hu : 0 ≤ u)
    (F : (square a s → Amb n) → ℂ) (hF : ContDiff ℝ FiniteGap.SmoothOrder F)
    (hprof : |(∑ x, ‖c x‖ ^ 2) - (1+u)⁻¹ ^ 2| ≤ Cp*e)
    (hvar : |z/θ * (∫ q : Config (Site R R) n,
      ‖∑ x, b x * (firstCoord (q x : Amb n) : ℂ)‖^2 ∂torusLaw β R R n) -
        (((n : ℝ)-1)/n)*(1+u)⁻¹ ^ 2*u| ≤ Cp*e)
    (hv : MobExteriorBound β (square a s) 2 (Cv*e) (fun η E =>
      Real.sqrt (z/θ) * ‖funCls (condLaw β (square a s) η)
        (fun q => mobTrialWave (square a s) c q - F (ambient q))‖ ≤ E))
    (hg : MobExteriorBound β (square a s) 2 (Cg*e) (fun η E =>
      |θ⁻¹ * ‖mobTrialGradient (condLaw β (square a s) η) F‖^2 -
        ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a s η))
          (mobRightDir a s η)‖^2 * ∑ x ∈ square a s, ‖c x‖^2| ≤ E)) :
    responseMin (torusLaw β R R n) (fun q => ∑ x, (b x+c x) *
      (firstCoord (q x : Amb n) : ℂ)) z / θ ≤
      (((n : ℝ)-1)/n)/(1+u) + (1+3*Cp+Cg+2*Cv^2)*e := by
  classical
  let μ := torusLaw β R R n
  have hn' : 0 < n := by omega
  let := isProbabilityMeasure_torusLaw hn' β R R
  let Q := square a s
  let d := ((n : ℝ)-1)/n
  let α := (1+u)⁻¹
  let A (η : Config (Site R R) n) :=
    ‖Matrix.toEuclideanLin (mobTrialRotation (mobRightDir a s η)) (mobRightDir a s η)‖^2
  let T := ∑ x ∈ Q, ‖c x‖^2
  let F₀ : LocalFun (Site R R) n := ⟨Q,F,hF⟩
  let X (v : Site R R → ℂ) (q : Config (Site R R) n) :=
    ∑ x, v x * (firstCoord (q x : Amb n) : ℂ)
  have hQ : (square (a+((s : ZMod R),0)) s).Nonempty := by
    have hcard := (SquareGeometry.proof R s (a+((s : ZMod R),0)) hsR).1
    exact Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨hAi, hAmean⟩ := meanDir_rotation_average (n := n) (R := R) (by omega)
    β (square (a+((s : ZMod R),0)) s) hQ
  change Integrable A μ at hAi
  change (∫ η, A η ∂μ) = d at hAmean
  have hT : T = ∑ x, ‖c x‖^2 := by
    apply Finset.sum_subset (Finset.subset_univ Q)
    intro x _ hx
    have heq : c x = 0 := by
      by_contra! h
      exact hx (hc h)
    simp [heq]
  have hTle : T ≤ α^2+Cp*e := by rw [hT]; linarith only [(le_abs_self _).trans hprof]
  have hd₀ : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by exact_mod_cast
    (show 1 ≤ n by omega))) (by positivity)
  have hd₁ : d ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hn')).mpr
    linarith
  have hg' := gradient_average hn' β F₀ hθ (mul_nonneg hCg he.le) A hAi hg
  rw [hAmean] at hg'
  have hgrad : θ⁻¹ * (∫ η, ‖mobTrialGradient (condLaw β Q η) F‖^2 ∂μ) ≤
      d*α^2+(Cp+Cg)*e := by
    exact hg'.trans (by
      have hh := mul_le_mul_of_nonneg_left hTle hd₀
      have hh' := mul_le_mul_of_nonneg_right hd₁ (mul_nonneg hCp he.le)
      nlinarith only [hh, hh'])
  have hv' := value_average hn' β F₀ c hc (Real.sqrt_pos.2 (div_pos hz hθ))
    (mul_nonneg hCv he.le) hv
  rw [Real.sq_sqrt (div_nonneg hz.le hθ.le), mul_pow] at hv'
  have hX (v : Site R R → ℂ) : Continuous (X v) :=
    (wave_smooth (n := n) v).continuous.comp
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  have hU : Integrable (fun q => ‖X b q‖^2) μ :=
    ((hX b).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVc : Continuous (fun q => X c q - F₀.val q) :=
    (hX c).sub (ModelClosable.continuous_val F₀)
  have hV : Integrable (fun q => ‖X c q-F₀.val q‖^2) μ :=
    (hVc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hα : 0 ≤ α := inv_nonneg.mpr (by linarith)
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hαeq : α*(1+u) = 1 := inv_mul_cancel₀ (by linarith)
  have ha : d*α^2*u ≤ 1 := by
    have hh : α*u ≤ 1 := by nlinarith only [hαeq, hα]
    calc
      _ = d*α*(α*u) := by ring
      _ ≤ 1*1*1 := by gcongr
      _ = _ := by ring
  have hpen := mismatch_bound (hX b).aestronglyMeasurable hVc.aestronglyMeasurable
    hU hV he he1 (div_nonneg hz.le hθ.le) hCp ha
    (by linarith only [(le_abs_self _).trans hvar]) hv'
  have hXe (q : Config (Site R R) n) :
      (∑ x, (b x+c x)*(firstCoord (q x : Amb n) : ℂ)) - F₀.val q =
        X b q + (X c q - F₀.val q) := by
    simp only [X, add_mul, Finset.sum_add_distrib]
    ring
  have hresp := response_trial hn' β z hz.le
    (fun q => ∑ x, (b x+c x)*(firstCoord (q x : Amb n) : ℂ)) F₀
  simp_rw [hXe] at hresp
  have hresp' := mul_le_mul_of_nonneg_left hresp (inv_nonneg.mpr hθ.le)
  have hsum : d*α^2 + d*α^2*u = d/(1+u) := by
    calc
      _ = d*α*(α*(1+u)) := by ring
      _ = _ := by rw [hαeq, mul_one, div_eq_mul_inv]
  rw [mul_add, ← mul_assoc, show θ⁻¹*z = z/θ by ring] at hresp'
  rw [div_eq_inv_mul]
  change θ⁻¹ * _ ≤ d/(1+u) + (1+3*Cp+Cg+2*Cv^2)*e
  refine hresp'.trans ((add_le_add hgrad hpen).trans_eq ?_)
  calc
    _ = (d*α^2+d*α^2*u)+(1+3*Cp+Cg+2*Cv^2)*e := by ring
    _ = _ := by rw [hsum]

end

end SigmaModel.MobCutoffUpperProof

