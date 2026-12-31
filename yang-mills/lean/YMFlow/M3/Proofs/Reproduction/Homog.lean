module

public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.CPolynomialDef
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Taylor.RU1

/-!
# The derivatives at `0` of a Taylor coefficient along rays

For a smooth `γ`, `B ↦ taylorCoeff n (s ↦ γ(sB)) = D^nγ(0)[B,…,B]/n!` is a homogeneous polynomial of degree `n`;
its mixed derivative of order `l` at `0` is `D^lγ(0)` if `l = n` and `0` otherwise (`dirDeriv_taylorCoeff`).
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Reproduction

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `taylorCoeff n (s ↦ γ(sB)) = D^nγ(0)[B,…,B]/n!`. -/
theorem taylorCoeff_slice {γ : E → ℝ} (hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ) (n : ℕ) (B : E) :
    taylorCoeff n (fun s : ℝ => γ (s • B)) = (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n γ 0 (fun _ => B) := by
  set g : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) B with hg
  have hf : (fun s : ℝ => γ (s • B)) = γ ∘ g := by funext s; simp [hg]
  rw [taylorCoeff, hf, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right g hγ 0 (by exact_mod_cast le_top)]
  simp [hg, div_eq_inv_mul]

/-- The finite power series with the single term `M'/n!` of degree `n`. -/
private def homogSeries {l n : ℕ} (M' : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin l → ℝ) ℝ) :
    FormalMultilinearSeries ℝ (Fin l → ℝ) ℝ := fun m =>
  if h : m = n then (((n.factorial : ℝ)⁻¹) • M').domDomCongr (finCongr h.symm) else 0

private theorem homogSeries_eq_zero {l n : ℕ} (M' : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin l → ℝ) ℝ)
    (m : ℕ) (hm : n + 1 ≤ m) : homogSeries M' m = 0 := by
  unfold homogSeries; rw [dif_neg (by omega)]

private theorem homogSeries_sum {l n : ℕ} (M' : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin l → ℝ) ℝ)
    (t : Fin l → ℝ) : (homogSeries M').sum t = (n.factorial : ℝ)⁻¹ * M' (fun _ => t) := by
  rw [FormalMultilinearSeries.sum_of_finite _ (homogSeries_eq_zero M') t,
    FormalMultilinearSeries.partialSum, Finset.sum_eq_single n (fun m _ hm => by unfold homogSeries; rw [dif_neg hm]; rfl)
      (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h)]
  unfold homogSeries
  rw [dif_pos rfl]
  simp

/-- **The mixed derivative at `0` of a Taylor coefficient along rays**, in the coordinates `t ↦ Lm t`. -/
theorem iteratedFDeriv_taylorCoeff {γ : E → ℝ} (hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ) (n l : ℕ)
    (Lm : (Fin l → ℝ) →L[ℝ] E) (v : Fin l → Fin l → ℝ) :
    iteratedFDeriv ℝ l (fun t => taylorCoeff n (fun s : ℝ => γ (s • Lm t))) 0 v =
      if n = l then iteratedFDeriv ℝ l (γ ∘ Lm) 0 v else 0 := by
  set M' : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin l → ℝ) ℝ :=
    (iteratedFDeriv ℝ n γ 0).compContinuousLinearMap fun _ => Lm with hM'
  have hfun : (fun t => taylorCoeff n (fun s : ℝ => γ (s • Lm t))) = (homogSeries M').sum := by
    funext t
    rw [taylorCoeff_slice hγ, homogSeries_sum]
    rfl
  rw [hfun, ((homogSeries M').hasFiniteFPowerSeriesOnBall_of_finite
    (homogSeries_eq_zero M')).toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  by_cases hnl : n = l
  · subst hnl
    rw [if_pos rfl, ContinuousLinearMap.iteratedFDeriv_comp_right Lm hγ 0 (by exact_mod_cast le_top),
      map_zero]
    have hσ : ∀ σ : Equiv.Perm (Fin n), homogSeries M' n (fun i => v (σ i)) =
        (n.factorial : ℝ)⁻¹ * M' v := by
      intro σ
      unfold homogSeries
      rw [dif_pos rfl]
      simp only [ContinuousMultilinearMap.domDomCongr_apply, smul_apply,
        smul_eq_mul, finCongr_refl, Equiv.refl_apply, hM',
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      exact YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm n γ 0
        (hγ.contDiffAt.of_le (by exact_mod_cast le_top)) σ (fun i => Lm (v i))
    rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, hM']
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · rw [if_neg hnl]
    refine Finset.sum_eq_zero fun σ _ => ?_
    unfold homogSeries
    rw [dif_neg (Ne.symm hnl)]
    rfl

end General

section Fields

variable {N : ℕ} {L : ℕ+}

end Fields

end YMFlow.M3.Proofs.Reproduction
