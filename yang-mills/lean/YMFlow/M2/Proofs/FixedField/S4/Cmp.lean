module

public import YMFlow.M2.Proofs.FixedField.S4.Slice
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# l.fixedfield, helper: from the comparison bounds to convergence

`dirDeriv` is multilinear in the directions (`dirDeriv_smul`), so a bound `C₂e^{-L_c/C₂}` for directions of norm
`≤ 1` gives convergence of the torus slice derivatives along `p(fs)` to the `ℤ⁴` one along `fs` for all directions
(`tendsto_of_unit`). `dirDeriv` at `0` depends only on the germ at `0` (`dirDeriv_congr`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- `t ↦ (λ_i t_i)_i`. -/
def diagL {k : ℕ} (lam : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => lam i • ContinuousLinearMap.proj i

omit [CommRing R] in
theorem dirDeriv_smul {k : ℕ} (F : Field R (Lie N) → ℝ) (es : Fin k → Link R) (Xs : Fin k → Lie N)
    (lam : Fin k → ℝ)
    (hF : ContDiffAt ℝ k (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) 0) :
    dirDeriv F 0 es (fun i => lam i • Xs i) = (∏ i, lam i) * dirDeriv F 0 es Xs := by
  have hcomp : (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (lam i • Xs i))) =
      (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) ∘ diagL lam := by
    funext t
    simp only [Function.comp_apply, diagL, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [atLink, ← Pi.single_smul', smul_smul, mul_comm]
  have hF' : ContDiffAt ℝ k (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) (diagL lam 0) := by
    rw [map_zero]; exact hF
  unfold dirDeriv
  rw [hcomp, iteratedFDeriv_comp_clm_at (diagL lam) hF' le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hd : (fun i => diagL lam (Pi.single i 1)) = fun i => lam i • (Pi.single i 1 : Fin k → ℝ) := by
    funext i j
    simp only [diagL, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hd, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

theorem tendsto_exp_decay {C₂ : ℝ} (hC₂ : 0 < C₂) :
    Tendsto (fun Lc : ℕ+ => C₂ * Real.exp (-((Lc : ℝ) / C₂))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Lc : ℕ+ => ((Lc : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨⟨⌈b⌉₊ + 1, by omega⟩, fun a ha => ?_⟩
    have ha' : ⌈b⌉₊ + 1 ≤ (a : ℕ) := ha
    calc b ≤ ⌈b⌉₊ := Nat.le_ceil b
      _ ≤ ((a : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈b⌉₊ ≤ (a : ℕ))
  have h2 : Tendsto (fun Lc : ℕ+ => -(((Lc : ℕ) : ℝ) / C₂)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (h1.atTop_div_const hC₂)
  have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul C₂
  simpa using h3

/-- **From the bounds in unit directions to convergence.** -/
theorem tendsto_of_unit {k : ℕ} (Fz : Field ℤ (Lie N) → ℝ) (FT : (Lc : ℕ+) → Field (Torus Lc) (Lie N) → ℝ)
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) {C₂ : ℝ} (hC₂ : 0 < C₂) (hz : SmoothSlicesAt k Fz 0)
    (hT : ∀ᶠ Lc in atTop, SmoothSlicesAt k (FT Lc) 0)
    (hb : ∀ᶠ Lc in atTop, ∀ Ys' : Fin k → Lie N, (∀ i, ‖Ys' i‖ ≤ 1) →
      |dirDeriv Fz 0 es Ys' - dirDeriv (FT Lc) 0 (fun j => projLink Lc (es j)) Ys'| ≤
        C₂ * Real.exp (-((Lc : ℝ) / C₂))) :
    Tendsto (fun Lc => dirDeriv (FT Lc) 0 (fun j => projLink Lc (es j)) Ys) atTop
      (𝓝 (dirDeriv Fz 0 es Ys)) := by
  set lam : Fin k → ℝ := fun i => 1 + ‖Ys i‖ with hlam
  have hl : ∀ i, 0 < lam i := fun i => by positivity
  set Ys' : Fin k → Lie N := fun i => (lam i)⁻¹ • Ys i with hYs'
  have hY : Ys = fun i => lam i • Ys' i := by
    funext i
    simp only [hYs', smul_smul, mul_inv_cancel₀ (hl i).ne', one_smul]
  have hY1 : ∀ i, ‖Ys' i‖ ≤ 1 := fun i => by
    simp only [hYs', norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hl i)]
    rw [inv_mul_le_iff₀ (hl i)]
    simp [hlam]
  set P := ∏ i, lam i
  rw [hY, dirDeriv_smul Fz es Ys' lam (hz k es Ys')]
  have hlim := (tendsto_exp_decay hC₂).const_mul P
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hT, hb] with Lc h1 h2
  rw [dirDeriv_smul (FT Lc) _ Ys' lam (h1 k _ Ys'), ← mul_sub, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ => hl i), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (h2 Ys' hY1) (Finset.prod_pos fun i _ => hl i).le

omit [CommRing R] in
/-- `dirDeriv` at `0` depends only on the germ at `0`. -/
theorem dirDeriv_congr {k : ℕ} {F F' : Field R (Lie N) → ℝ} (h : F =ᶠ[𝓝 0] F')
    (es : Fin k → Link R) (Xs : Fin k → Lie N) : dirDeriv F 0 es Xs = dirDeriv F' 0 es Xs := by
  have hc : Tendsto (fun t : Fin k → ℝ => (0 : Field R (Lie N)) + ∑ i, t i • atLink (es i) (Xs i)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : Fin k → ℝ => (0 : Field R (Lie N)) + ∑ i, t i • atLink (es i) (Xs i)) := by
      fun_prop
    simpa using this.tendsto 0
  have h2 : (fun t : Fin k → ℝ => F (0 + ∑ i, t i • atLink (es i) (Xs i))) =ᶠ[𝓝 0]
      fun t => F' (0 + ∑ i, t i • atLink (es i) (Xs i)) := hc.eventually h
  unfold dirDeriv
  rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds]

end YMFlow.M2.Proofs.FixedField.S4
