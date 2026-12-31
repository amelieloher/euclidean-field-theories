module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-!
# SpectrumKernelProjection

The multiplier at zero projects onto the graph kernel (L6277–L6281, L6377).
-/

public section

open Filter
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg

open Spectrum HeatCalculus

private noncomputable def zeroAtom (r : ℝ≥0) : ℂ := if r = 0 then 1 else 0

private theorem zeroAtom_isSymbol : IsSymbol zeroAtom := by
  refine ⟨Measurable.ite (measurableSet_singleton (0 : ℝ≥0)) measurable_const measurable_const,
    1, fun r => ?_⟩
  by_cases hr : r = 0 <;> simp [zeroAtom, hr]

private theorem resolventPowers_tendsto (r : ℝ≥0) :
    Tendsto (fun n : ℕ => resolventSymbol 1 r ^ n) atTop (𝓝 (zeroAtom r)) := by
  by_cases hr : r = 0
  · subst r
    simp [zeroAtom, resolventSymbol]
  · rw [zeroAtom, ite_eq_right hr]
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    have h : (0 : ℝ) < (r : ℝ) := by exact_mod_cast pos_of_ne_zero hr
    have he : resolventSymbol 1 r = (((1 + (r : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [resolventSymbol]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)

private theorem zeroAtom_fixed {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {G : Submodule ℂ (WithLp 2 (E × F))}
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P) {w : E}
    (hw : WithLp.toLp 2 (w, (0 : F)) ∈ G) : P zeroAtom w = w := by
  let R := resolventSymbol 1
  have hR : IsSymbol R := resolvent_isSymbol zero_le_one
  have hRw : P R w = w := by
    have hgen : IsGenerator G w 0 := ⟨0, hw, fun v _ => by simp⟩
    simpa [R] using generator_resolvent hP hgen
  have hpow : ∀ n : ℕ, IsSymbol (fun r => R r ^ n) := by
    intro n
    induction n with
    | zero => simpa using symbolConst 1
    | succ n ih => simpa [pow_succ] using symbolMul ih hR
  have happ : ∀ n : ℕ, P (fun r => R r ^ n) w = w := by
    intro n
    induction n with
    | zero => simp [hP.calculus.one]
    | succ n ih =>
      simp only [pow_succ, hP.calculus.mul _ _ (hpow n) hR, mul_apply_eq_comp,
        hRw, ih]
  have hlim := hP.calculus.strong_limit (fun n r => R r ^ n) zeroAtom 1 hpow
    zeroAtom_isSymbol (fun n r => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (resolvent_bound zero_le_one r))
    resolventPowers_tendsto w
  exact tendsto_nhds_unique (hlim.congr (fun n => happ n)) tendsto_const_nhds

theorem SpectrumKernelProjection.proof : SpectrumKernelProjection.Stmt := by
  intro E _ _ _ F _ _ _ G P hP f
  change WithLp.toLp 2 (P zeroAtom f, (0 : F)) ∈ G ∧
    ∀ w : E, WithLp.toLp 2 (w, (0 : F)) ∈ G → ⟪f - P zeroAtom f, w⟫_ℂ = 0
  have hv : P (resolventSymbol 1) (P zeroAtom f) = P zeroAtom f := by
    rw [← mul_apply_eq_comp,
      ← hP.calculus.mul _ _ (resolvent_isSymbol zero_le_one) zeroAtom_isSymbol]
    congr 2
    funext r
    by_cases hr : r = 0 <;> simp [zeroAtom, hr, resolventSymbol]
  constructor
  · obtain ⟨d, hd, hadj⟩ := resolvent_generator hP (P zeroAtom f)
    rw [hv] at hd hadj
    have h := hadj _ hd
    simp only [sub_self, inner_zero_left, WithLp.toLp_snd] at h
    have hd0 : d = 0 := inner_self_eq_zero.mp h.symm
    simpa only [hd0] using hd
  · intro w hw
    have hstar : (P zeroAtom).adjoint = P zeroAtom := by
      have he : (fun r => star (zeroAtom r)) = zeroAtom := by
        funext r
        by_cases hr : r = 0 <;> simp [zeroAtom, hr]
      simpa only [he] using (hP.calculus.star _ zeroAtom_isSymbol).symm
    have hi := ContinuousLinearMap.adjoint_inner_left (P zeroAtom) w f
    rw [hstar, zeroAtom_fixed hP hw] at hi
    rw [inner_sub_left, hi, sub_self]

end SigmaModel.Bg
