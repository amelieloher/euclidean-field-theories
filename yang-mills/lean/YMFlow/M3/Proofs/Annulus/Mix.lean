module

public import YMFlow.M3.Proofs.Annulus.TwoSum

/-!
# l.annulus, helper: the mixed derivative `∂_s∂_{s'}` (B:988-992)

`mix f = ∂_s∂_{s'}f(0,0)` in the order of x.lineframe (iii); the leading term `lead g x u u'` of `two_sum` is
`mix` of `(s, s') ↦ g(x, su, s'u')`; `mix` depends only on the germ at `0`; partial derivatives `pd` of smooth
functions commute, so that `[t²]` commutes with `mix` for functions smooth in `(t, s, s')`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

/-- `∂_s∂_{s'}f(0,0)`, the outer derivative in `s`. -/
def mix (f : ℝ → ℝ → ℝ) : ℝ := deriv (fun s => deriv (fun s' => f s s') 0) 0

section Lead

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {g : Sp E₁ E₂ → ℝ}

/-- **The leading term is a mixed derivative.** -/
lemma lead_eq_mix (hg : ContDiff ℝ 3 g) (x : Dir → ℝ) (u : E₁) (u' : E₂) :
    lead g x u u' = mix (fun s s' => g (x, s • u, s' • u')) := by
  set P : Sp E₁ E₂ := (x, 0, 0)
  set G : ℝ × ℝ → ℝ := (fun w => g (w + P)) ∘ offL u u'
  have hgP : ContDiff ℝ 3 (fun w => g (w + P)) := hg.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ 3 G := hgP.comp (offL u u').contDiff
  have e2 : mixQ G 0 = lead g x u u' := by
    rw [mixQ, show G = (fun w => g (w + P)) ∘ offL u u' from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right _ hgP 0 (by norm_num), iteratedFDeriv_comp_add_right]
    simp only [map_zero, zero_add, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    unfold lead
    congr 1
    funext i; fin_cases i <;> simp [offL_apply]
  have e3 : ∀ a b : ℝ, G (a, b) = g (x, a • u, b • u') := fun a b => by
    simp [G, offL_apply, P]
  rw [← e2, mixQ_zero_eq hG, mix]
  simp only [e3]

lemma lead_smul_smul (x : Dir → ℝ) (a a' : ℝ) (u : E₁) (u' : E₂) :
    lead g x (a • u) (a' • u') = a * a' * lead g x u u' := by
  rw [lead_eq1 x (a • u), map_smul, ← lead_eq1, lead_eq2 x u (a' • u'), map_smul, ← lead_eq2, smul_eq_mul,
    smul_eq_mul]; ring

lemma lead_sum_left {ι : Type} (s : Finset ι) (x : Dir → ℝ) (u : ι → E₁) (u' : E₂) :
    lead g x (∑ k ∈ s, u k) u' = ∑ k ∈ s, lead g x (u k) u' := by
  rw [lead_eq1, map_sum]; simp only [lead_eq1]

lemma lead_sum_right {ι : Type} (s : Finset ι) (x : Dir → ℝ) (u : E₁) (u' : ι → E₂) :
    lead g x u (∑ k ∈ s, u' k) = ∑ k ∈ s, lead g x u (u' k) := by
  rw [lead_eq2, map_sum]; simp only [lead_eq2]

end Lead

/-! ## `mix` -/

lemma mix_congr {f g : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s s', |s| < ε → |s'| < ε → f s s' = g s s') : mix f = mix g := by
  unfold mix
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s' hs'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs hs'
  exact h s s' hs hs'

lemma mix_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) : mix (fun s s' => c * f s s') = c * mix f := by
  unfold mix
  simp only [deriv_const_mul_field']

lemma mix_mul_const (c : ℝ) (f : ℝ → ℝ → ℝ) : mix (fun s s' => f s s' * c) = mix f * c := by
  unfold mix
  simp only [deriv_mul_const_field']

lemma mix_div_const (c : ℝ) (f : ℝ → ℝ → ℝ) : mix (fun s s' => f s s' / c) = mix f / c := by
  simp only [div_eq_mul_inv]; exact mix_mul_const _ _

/-- A product of a function of `s`, a function of `s'` and a constant. -/
lemma mix_sep (a b : ℝ → ℝ) (c : ℝ) : mix (fun s s' => a s * b s' * c) = deriv a 0 * deriv b 0 * c := by
  unfold mix
  have h1 : ∀ s, deriv (fun s' => a s * b s' * c) 0 = a s * (deriv b 0 * c) := fun s => by
    rw [deriv_mul_const_field', deriv_const_mul_field']; ring
  simp only [h1, deriv_mul_const_field']
  ring

/-! ## Partial derivatives -/

section PD

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative along `v`. -/
def pd (v : E) (F : E → ℝ) (p : E) : ℝ := fderiv ℝ F p v

lemma cd_pd {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (v : E) : ContDiff ℝ ∞ (pd v F) :=
  (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

lemma hasDerivAt_pd {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (p v : E) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => F (p + τ • v)) (pd v F (p + τ • v)) τ := by
  have h : HasDerivAt (fun τ : ℝ => p + τ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add p
  exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ h

lemma pd_pd_eq {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (v w p : E) :
    pd v (pd w F) p = fderiv ℝ (fderiv ℝ F) p v w := by
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (contDiff_infty_iff_fderiv.1 hF).2.differentiable (by simp)
  unfold pd
  rw [fderiv_clm_apply (hd p) (differentiableAt_const w)]
  simp

lemma pd_comm {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (v w : E) : pd v (pd w F) = pd w (pd v F) := by
  funext p
  rw [pd_pd_eq hF, pd_pd_eq hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) v w

end PD

/-! ## Three real variables -/

section Three

/-- The coordinate vectors of `ℝ³ = ℝ × ℝ × ℝ`. -/
def eT : ℝ × ℝ × ℝ := (1, 0, 0)
/-- The second coordinate vector. -/
def eS : ℝ × ℝ × ℝ := (0, 1, 0)
/-- The third coordinate vector. -/
def eS' : ℝ × ℝ × ℝ := (0, 0, 1)

variable {F : ℝ × ℝ × ℝ → ℝ}

lemma deriv_T (hF : ContDiff ℝ ∞ F) (s s' : ℝ) :
    deriv (fun t => F (t, s, s')) = fun t => pd eT F (t, s, s') := by
  funext t
  have h := (hasDerivAt_pd hF ((0 : ℝ), s, s') eT t).deriv
  have e : (fun τ : ℝ => F (((0 : ℝ), s, s') + τ • eT)) = fun t => F (t, s, s') := by
    funext τ; simp [eT]
  have e' : ((0 : ℝ), s, s') + t • eT = (t, s, s') := by simp [eT]
  rw [e, e'] at h
  exact h

lemma deriv_S (hF : ContDiff ℝ ∞ F) (t s' : ℝ) :
    deriv (fun s => F (t, s, s')) = fun s => pd eS F (t, s, s') := by
  funext s
  have h := (hasDerivAt_pd hF (t, (0 : ℝ), s') eS s).deriv
  have e : (fun τ : ℝ => F ((t, (0 : ℝ), s') + τ • eS)) = fun s => F (t, s, s') := by
    funext τ; simp [eS]
  have e' : (t, (0 : ℝ), s') + s • eS = (t, s, s') := by simp [eS]
  rw [e, e'] at h
  exact h

lemma deriv_S' (hF : ContDiff ℝ ∞ F) (t s : ℝ) :
    deriv (fun s' => F (t, s, s')) = fun s' => pd eS' F (t, s, s') := by
  funext s'
  have h := (hasDerivAt_pd hF (t, s, (0 : ℝ)) eS' s').deriv
  have e : (fun τ : ℝ => F ((t, s, (0 : ℝ)) + τ • eS')) = fun s' => F (t, s, s') := by
    funext τ; simp [eS']
  have e' : (t, s, (0 : ℝ)) + s' • eS' = (t, s, s') := by simp [eS']
  rw [e, e'] at h
  exact h

lemma mix_eq_pd (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    mix (fun s s' => F (t, s, s')) = pd eS (pd eS' F) (t, 0, 0) := by
  unfold mix
  simp only [deriv_S' hF t]
  rw [deriv_S (cd_pd hF eS') t 0]

lemma iteratedDeriv_two_T (hF : ContDiff ℝ ∞ F) (s s' : ℝ) :
    iteratedDeriv 2 (fun t => F (t, s, s')) 0 = pd eT (pd eT F) (0, s, s') := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_T hF, deriv_T (cd_pd hF eT)]

lemma taylorCoeff_two_T (hF : ContDiff ℝ ∞ F) (s s' : ℝ) :
    taylorCoeff 2 (fun t => F (t, s, s')) = pd eT (pd eT F) (0, s, s') / 2 := by
  rw [taylorCoeff, iteratedDeriv_two_T hF]; norm_num

lemma cd_mix_t (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun t => mix (fun s s' => F (t, s, s'))) := by
  simp only [mix_eq_pd hF]
  exact (cd_pd (cd_pd hF eS') eS).comp (contDiff_id.prodMk contDiff_const)

/-- **`[t²]` commutes with `mix`** for functions smooth in `(t, s, s')`. -/
theorem mix_taylorCoeff_two (hF : ContDiff ℝ ∞ F) :
    mix (fun s s' => taylorCoeff 2 (fun t => F (t, s, s'))) =
      taylorCoeff 2 (fun t => mix (fun s s' => F (t, s, s'))) := by
  simp only [taylorCoeff_two_T hF]
  rw [mix_div_const]
  have hF2 := cd_pd (cd_pd hF eT) eT
  rw [mix_eq_pd hF2 0]
  simp only [mix_eq_pd hF]
  rw [taylorCoeff_two_T (F := pd eS (pd eS' F)) (cd_pd (cd_pd hF eS') eS) 0 0]
  have h1 : pd eS' (pd eT (pd eT F)) = pd eT (pd eT (pd eS' F)) := by
    rw [pd_comm (cd_pd hF eT) eS' eT, pd_comm hF eS' eT]
  have h2 : pd eS (pd eT (pd eT (pd eS' F))) = pd eT (pd eT (pd eS (pd eS' F))) := by
    rw [pd_comm (cd_pd (cd_pd hF eS') eT) eS eT, pd_comm (cd_pd hF eS') eS eT]
  rw [h1, h2]

end Three

end YMFlow.M3.Proofs.Annulus
