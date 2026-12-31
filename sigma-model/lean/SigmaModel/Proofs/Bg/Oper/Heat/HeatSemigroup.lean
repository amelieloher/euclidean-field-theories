module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-!
# SpectrumHeatSemigroup

The form heat operators are a strongly continuous positive contraction semigroup, and the
autocorrelations are antitone (L217–L226, L458–L462, L7856–L7869).
-/

public section

open Filter
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg

open Spectrum

namespace HeatCalculus

theorem heatSymbol_bound (t : ℝ) (r : ℝ≥0) : ‖heatSymbol t r‖ ≤ 1 := by
  rw [heatSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) r.2

theorem heatSymbol_isSymbol (t : ℝ) : IsSymbol (heatSymbol t) :=
  ⟨by unfold heatSymbol; fun_prop, 1, heatSymbol_bound t⟩

theorem heatSymbol_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ≥0) :
    heatSymbol (s + t) r = heatSymbol s r * heatSymbol t r := by
  simp only [heatSymbol, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht),
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

end HeatCalculus

open HeatCalculus

theorem SpectrumHeatSemigroup.proof : SpectrumHeatSemigroup.Stmt := by
  intro E _ _ _ F _ _ _ G P hP
  change (∀ f : E, Continuous (fun t : ℝ => heat P t f)) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → heat P (s + t) = heat P s * heat P t) ∧
    (∀ t : ℝ, (heat P t).IsPositive ∧ ‖heat P t‖ ≤ 1) ∧
    (∀ f : E, Antitone (fun t : ℝ => RCLike.re ⟪f, heat P t f⟫_ℂ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    rw [continuous_iff_continuousAt]
    intro t
    exact strong_tendsto hP.calculus (heatSymbol_isSymbol t)
      (Eventually.of_forall fun s => ⟨heatSymbol_isSymbol s, heatSymbol_bound s⟩)
      (fun r => by
        have hc : Continuous (fun s => heatSymbol s r) := by unfold heatSymbol; fun_prop
        exact hc.continuousAt) f
  · intro s t hs ht
    simp only [heat]
    rw [← hP.calculus.mul _ _ (heatSymbol_isSymbol s) (heatSymbol_isSymbol t)]
    exact congrArg P (funext (heatSymbol_add hs ht))
  · intro t
    exact ⟨hP.calculus.positive _ (heatSymbol_isSymbol t) (fun r => by
      exact ⟨Real.exp_nonneg _, Complex.ofReal_im _⟩), hP.calculus.norm_le _ (heatSymbol_isSymbol t)
      1 zero_le_one (heatSymbol_bound t)⟩
  · intro f s t hst
    exact calculusRealOrder hP.calculus (heatSymbol_isSymbol t) (heatSymbol_isSymbol s)
      (fun r => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_max_right 0 hst)) r.2)) f

end SigmaModel.Bg
