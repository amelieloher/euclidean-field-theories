module

public import SigmaModel.Proofs.Bg.Oper.Heat.HeatSemigroup
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SpectrumInitialDerivative and SpectrumSmoothing

The right derivative on the generator domain (L219–L226, L8170–L8207), and the
positive-time generator and form bounds (L7448–L7485, L7709–L7722).
-/

public section

open Filter RCLike
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg

open Spectrum HeatCalculus

private noncomputable def scalarHeat (m : ℝ≥0 → ℂ) (t : ℝ) (r : ℝ≥0) : ℂ :=
  (Real.exp (-t * (r : ℝ)) : ℂ) * m r

private theorem scalarHeat_eq (m : ℝ≥0 → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    scalarHeat m t = fun r => heatSymbol t r * m r := by
  funext r
  simp only [scalarHeat, heatSymbol, max_eq_left ht]

private theorem scalarHeat_deriv (m : ℝ≥0 → ℂ) (t : ℝ) (r : ℝ≥0) :
    HasDerivAt (fun s => scalarHeat m s r) (-(r : ℂ) * scalarHeat m t r) t := by
  have h : HasDerivAt (fun s : ℝ => -s * (r : ℝ)) (-(r : ℝ)) t := by
    simpa only [id_eq, Pi.neg_apply, neg_mul, one_mul] using
      (hasDerivAt_id t).neg.mul_const (r : ℝ)
  convert h.exp.ofReal_comp.mul_const (m r) using 1
  · rfl
  · simp only [scalarHeat, Complex.ofReal_mul, Complex.ofReal_neg]
    ring

private theorem heat_deriv_within {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsCalculus P) {m : ℝ≥0 → ℂ} (hm : IsSymbol m) (f : E)
    {S : Set ℝ} (hS : Convex ℝ S) (hS₀ : S ⊆ Set.Ici 0) {t : ℝ} (ht : t ∈ S)
    {C : ℝ} (hC : ∀ s ∈ S, ∀ r : ℝ≥0, ‖-(r : ℂ) * scalarHeat m s r‖ ≤ C) :
    HasDerivWithinAt (fun s => heat P s (P m f))
      (P (fun r => -(r : ℂ) * scalarHeat m t r) f) S t := by
  let a (r : ℝ≥0) := -(r : ℂ) * scalarHeat m t r
  let b (s : ℝ) (r : ℝ≥0) := slope (fun u => scalarHeat m u r) t s
  have hsym (s : ℝ) (hs : s ∈ S) : IsSymbol (scalarHeat m s) := by
    rw [scalarHeat_eq m (hS₀ hs)]
    exact symbolMul (heatSymbol_isSymbol _) hm
  have ha : IsSymbol a := by
    have hmeas := (hsym t ht).1
    exact ⟨by unfold a; fun_prop, C, hC t ht⟩
  have hb (s : ℝ) (hs : s ∈ S) : IsSymbol (b s) := by
    unfold b
    simp only [slope_def_module, Complex.real_smul]
    exact symbolMul (symbolConst _) (symbolSub (hsym s hs) (hsym t ht))
  have hb_bound (s : ℝ) (hs : s ∈ S \ {t}) (r : ℝ≥0) : ‖b s r‖ ≤ C := by
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    have hdiff := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (scalarHeat_deriv m u r).hasDerivWithinAt) (fun u hu => hC u hu r) ht hs.1
    rw [show b s r = (s - t)⁻¹ • (scalarHeat m s r - scalarHeat m t r) by
      simp only [b, slope_def_module], norm_smul, norm_inv]
    calc
      ‖s - t‖⁻¹ * ‖scalarHeat m s r - scalarHeat m t r‖ ≤ ‖s - t‖⁻¹ * (C * ‖s - t‖) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = C := by rw [mul_comm C, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]
  have hl (r : ℝ≥0) : Tendsto (fun s => b s r) (𝓝[S \ {t}] t) (𝓝 (a r)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (scalarHeat_deriv m t r).hasDerivWithinAt
  have hmem : ∀ᶠ s in 𝓝[S \ {t}] t, s ∈ S \ {t} := self_mem_nhdsWithin
  have hlim := strong_tendsto hP ha (hmem.mono fun s hs => ⟨hb s hs.1, hb_bound s hs⟩) hl f
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hlim.congr' (hmem.mono fun s hs => ?_)
  have he (u : ℝ) (hu : u ∈ S) : P (scalarHeat m u) f = heat P u (P m f) := by
    rw [scalarHeat_eq m (hS₀ hu), hP.mul _ _ (heatSymbol_isSymbol u) hm, mul_apply_eq_comp, heat]
  simp only [b, slope_def_module, Complex.real_smul]
  rw [hP.smul _ _ (symbolSub (hsym s hs.1) (hsym t ht)), smul_apply,
    calculusSub hP (hsym s hs.1) (hsym t ht), sub_apply, he s hs.1, he t ht]
  exact Complex.coe_smul _ _

private theorem scalarHeat_resolvent_bound (s : ℝ) (hs : 0 ≤ s) (r : ℝ≥0) :
    ‖-(r : ℂ) * scalarHeat (resolventSymbol 1) s r‖ ≤ 1 := by
  have hr : 0 ≤ (r : ℝ) := r.2
  have he : -(r : ℂ) * scalarHeat (resolventSymbol 1) s r =
      (↑(-((r : ℝ) / (1 + (r : ℝ))) * Real.exp (-s * (r : ℝ))) : ℂ) := by
    simp only [scalarHeat, resolventSymbol, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, one_mul]
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) / (1 + (r : ℝ))),
    abs_of_pos (Real.exp_pos _)]
  have hle : (r : ℝ) / (1 + (r : ℝ)) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hexp : Real.exp (-s * (r : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr)
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (by simpa using hexp)

theorem SpectrumInitialDerivative.proof : SpectrumInitialDerivative.Stmt := by
  intro E _ _ _ F _ _ _ G P hP
  change ∀ f h : E, IsGenerator G f h →
    HasDerivWithinAt (fun s => heat P s f) (-h) (Set.Ici 0) 0
  intro f h hf
  have hR := generator_resolvent hP hf
  have hd := heat_deriv_within hP.calculus (resolvent_isSymbol zero_le_one) (f + h)
    (convex_Ici (0 : ℝ)) (fun _ hs => hs) (Set.mem_Ici.mpr le_rfl)
    (fun s hs r => scalarHeat_resolvent_bound s hs r)
  have he : (fun r : ℝ≥0 => -(r : ℂ) * scalarHeat (resolventSymbol 1) 0 r) =
      fun r => resolventSymbol 1 r - 1 := by
    funext r
    have hr : 0 ≤ (r : ℝ) := r.2
    have hn : (1 : ℂ) + (r : ℂ) ≠ 0 := by
      have hz : (1 + (r : ℝ)) ≠ 0 := by positivity
      exact_mod_cast hz
    simp only [scalarHeat, resolventSymbol, neg_zero, zero_mul, Real.exp_zero,
      Complex.ofReal_one, one_mul]
    field_simp
    ring
  rw [hR, he, calculusSub hP.calculus (resolvent_isSymbol zero_le_one) (symbolConst 1),
    sub_apply, hP.calculus.one, one_apply_eq_self, hR, sub_add_cancel_left] at hd
  exact hd

private theorem exp_rate_bound {s : ℝ} (hs : 0 < s) (r : ℝ≥0) :
    (r : ℝ) * Real.exp (-s * (r : ℝ)) ≤ s⁻¹ := by
  have h : s * (r : ℝ) ≤ Real.exp (s * (r : ℝ)) := by
    linarith [Real.add_one_le_exp (s * (r : ℝ))]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    (r : ℝ) = s⁻¹ * (s * (r : ℝ)) := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ ≤ s⁻¹ * Real.exp (s * (r : ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)

private noncomputable def rateHeat (t : ℝ) (r : ℝ≥0) : ℂ := (r : ℂ) * heatSymbol t r

private theorem rateHeat_real {t : ℝ} (ht : 0 ≤ t) (r : ℝ≥0) :
    rateHeat t r = (↑((r : ℝ) * Real.exp (-t * (r : ℝ))) : ℂ) := by
  simp only [rateHeat, heatSymbol, max_eq_left ht, Complex.ofReal_mul]

private theorem rateHeat_bound {t : ℝ} (ht : 0 < t) (r : ℝ≥0) :
    ‖rateHeat t r‖ ≤ t⁻¹ := by
  have hr : 0 ≤ (r : ℝ) := r.2
  rw [rateHeat_real ht.le, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact exp_rate_bound ht r

private theorem rateHeat_isSymbol {t : ℝ} (ht : 0 < t) : IsSymbol (rateHeat t) :=
  ⟨by
    have hm := (heatSymbol_isSymbol t).1
    unfold rateHeat
    fun_prop, _, rateHeat_bound ht⟩

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private theorem heat_generator (hP : IsFormCalculus G P) {t : ℝ} (ht : 0 < t) (f : E) :
    ∃ d : F, WithLp.toLp 2 (heat P t f, d) ∈ G ∧ GraphAdjoint G d (P (rateHeat t) f) := by
  let m (r : ℝ≥0) := heatSymbol t r + rateHeat t r
  have hm : IsSymbol m :=
    ⟨(heatSymbol_isSymbol t).1.add (rateHeat_isSymbol ht).1, 1 + t⁻¹, fun r =>
      (norm_add_le _ _).trans (add_le_add (heatSymbol_bound t r) (rateHeat_bound ht r))⟩
  have hmul : (fun r => resolventSymbol 1 r * m r) = heatSymbol t := by
    funext r
    have hn : (1 : ℂ) + (r : ℂ) ≠ 0 := by
      have hr : 0 ≤ (r : ℝ) := r.2
      have hz : (1 + (r : ℝ)) ≠ 0 := by positivity
      exact_mod_cast hz
    simp only [m, rateHeat, resolventSymbol, Complex.ofReal_one, one_mul]
    field_simp
  have hres : P (resolventSymbol 1) (P m f) = heat P t f := by
    rw [← mul_apply_eq_comp, ← hP.calculus.mul _ _ (resolvent_isSymbol zero_le_one) hm, hmul, heat]
  have hadd : P m f = heat P t f + P (rateHeat t) f := by
    change P (fun r => heatSymbol t r + rateHeat t r) f = _
    rw [hP.calculus.add _ _ (heatSymbol_isSymbol t) (rateHeat_isSymbol ht), add_apply, heat]
  obtain ⟨d, hd, ha⟩ := resolvent_generator hP (P m f)
  rw [hres] at hd ha
  rw [hadd, add_sub_cancel_left] at ha
  exact ⟨d, hd, ha⟩

private theorem heat_energy_identity (hP : IsCalculus P) {t : ℝ} (ht : 0 < t)
    {f : E} {d : F} (hd : WithLp.toLp 2 (heat P t f, d) ∈ G)
    (hadj : GraphAdjoint G d (P (rateHeat t) f)) :
    ‖d‖ ^ 2 = re ⟪f, P (rateHeat (2 * t)) f⟫_ℂ := by
  have he : ⟪P (rateHeat t) f, heat P t f⟫_ℂ = ⟪d, d⟫_ℂ := hadj _ hd
  have hstar : (heat P t).adjoint = heat P t :=
    realSymbolAdjoint hP (heatSymbol_isSymbol t)
  have hi := ContinuousLinearMap.adjoint_inner_left (heat P t) (P (rateHeat t) f) f
  rw [hstar, heat, ← mul_apply_eq_comp,
    ← hP.mul _ _ (heatSymbol_isSymbol t) (rateHeat_isSymbol ht)] at hi
  have hm : (fun r => heatSymbol t r * rateHeat t r) = rateHeat (2 * t) := by
    funext r
    rw [rateHeat, rateHeat, two_mul, heatSymbol_add ht.le ht.le]
    ring
  rw [hm] at hi
  change ⟪heat P t f, P (rateHeat t) f⟫_ℂ = _ at hi
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← he, inner_re_symm, hi]

private theorem heat_energy_bound (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) (f : E) :
    t * re ⟪f, P (rateHeat (2 * t)) f⟫_ℂ ≤ ‖f‖ ^ 2 := by
  have ht' : 0 < 2 * t := by positivity
  have he := funext (rateHeat_real ht'.le)
  have hle := calculusRealOrder hP (he ▸ rateHeat_isSymbol ht')
    (symbolConst (((2 * t)⁻¹ : ℝ) : ℂ)) (exp_rate_bound ht') f
  rw [← he] at hle
  have hconst : P (fun _ => (((2 * t)⁻¹ : ℝ) : ℂ)) = (((2 * t)⁻¹ : ℝ) : ℂ) • 1 := by
    simpa only [mul_one, hP.one] using hP.smul (((2 * t)⁻¹ : ℝ) : ℂ) _ (symbolConst 1)
  rw [hconst, smul_apply, one_apply_eq_self, inner_smul_right] at hle
  change _ ≤ (((2 * t)⁻¹ : ℝ) * (⟪f, f⟫_ℂ : ℂ)).re at hle
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq] at hle
  calc
    _ ≤ t * ((2 * t)⁻¹ * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hle ht.le
    _ = ‖f‖ ^ 2 / 2 := by field_simp
    _ ≤ ‖f‖ ^ 2 := by nlinarith [sq_nonneg ‖f‖]

private theorem heat_deriv_at (hP : IsCalculus P) {t : ℝ} (ht : 0 < t) (f : E) :
    HasDerivAt (fun s => heat P s f) (-P (rateHeat t) f) t := by
  have hhalf : 0 < t / 2 := by positivity
  have hlt : t / 2 < t := by linarith
  have hb (s : ℝ) (hs : s ∈ Set.Ici (t / 2)) (r : ℝ≥0) :
      ‖-(r : ℂ) * scalarHeat (fun _ => 1) s r‖ ≤ (t / 2)⁻¹ := by
    have hs' : 0 < s := hhalf.trans_le hs
    simp only [scalarHeat_eq _ hs'.le, mul_one, neg_mul, norm_neg]
    exact (rateHeat_bound hs' r).trans ((inv_le_inv₀ hs' hhalf).mpr hs)
  have hd := heat_deriv_within hP (symbolConst 1) f (convex_Ici (t / 2))
    (fun s (hs : t / 2 ≤ s) => hhalf.le.trans hs) (Set.mem_Ici.mpr hlt.le) hb
  have he : (fun r : ℝ≥0 => -(r : ℂ) * scalarHeat (fun _ => 1) t r) =
      fun r => (-1 : ℂ) * rateHeat t r := by
    funext r
    simp only [scalarHeat_eq _ ht.le, mul_one, rateHeat, one_mul, neg_mul]
  rw [hP.one, one_apply_eq_self, he, hP.smul _ _ (rateHeat_isSymbol ht), smul_apply,
    neg_one_smul] at hd
  exact hd.hasDerivAt (Ici_mem_nhds hlt)

end

theorem SpectrumSmoothing.proof : SpectrumSmoothing.Stmt := by
  intro E _ _ _ F _ _ _ G P hP
  change ∀ (t : ℝ) (f : E), 0 < t → ∃ d : F,
    WithLp.toLp 2 (heat P t f, d) ∈ G ∧ t * ‖d‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
    ‖d‖ ^ 2 = re ⟪f, P (rateHeat (2 * t)) f⟫_ℂ ∧
    IsGenerator G (heat P t f) (P (rateHeat t) f) ∧
    HasDerivAt (fun s => heat P s f) (-P (rateHeat t) f) t
  intro t f ht
  obtain ⟨d, hd, ha⟩ := heat_generator hP ht f
  have he := heat_energy_identity hP.calculus ht hd ha
  refine ⟨d, hd, ?_, he, ⟨d, hd, ha⟩, heat_deriv_at hP.calculus ht f⟩
  rw [he]
  exact heat_energy_bound hP.calculus ht f

end SigmaModel.Bg
