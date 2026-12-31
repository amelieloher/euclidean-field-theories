module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.Tangent.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The derivative of a flow in its initial value

`flow_tangent`: let `U(p,t) = p + c(t) + ∫₀ᵗ F(s, U(p,s)) ds` with `U` continuous in `(p,t)`, and let `F` have a derivative in the field that is continuous in `(s,x)`. Then `U`
has a derivative `D(p,t)` in `p`, continuous in `(p,t)`, with `D(p,t) = 1 + ∫₀ᵗ ∂F(s, U(p,s)) D(p,s) ds`.

The proof does not need an estimate of a remainder. With `A(q,s) = ∫₀¹ ∂F(s, U(p,s) + θ (U(q,s) - U(p,s))) dθ` the difference `U(q,·) - U(p,·)` solves the linear equation with the
coefficient `A(q,·)`. So it is `N(q,t) (q - p)`, where `N(q,·)` is the solution with the initial value `1`, and `N` is continuous in `q`.
-/

public section

open MeasureTheory Set Function

namespace Phi44Eps.Proofs.Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean value formula with the derivative averaged over the segment. -/
private theorem sub_eq_integral [CompleteSpace E] {F : E → E} {F' : E → E →L[ℝ] E} (hF : ∀ x, HasFDerivAt F (F' x) x) (hF' : Continuous F') (x y : E) :
    F y - F x = (∫ θ in (0 : ℝ)..1, F' (x + θ • (y - x))) (y - x) := by
  have hc : Continuous fun θ : ℝ => F' (x + θ • (y - x)) := hF'.comp (by fun_prop)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => F (x + θ • (y - x))) (F' (x + θ • (y - x)) (y - x)) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => x + θ • (y - x)) (y - x) θ := by
      simpa using ((hasDerivAt_id θ).smul_const (y - x)).const_add x
    exact (hF _).comp_hasDerivAt θ h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp

theorem flow_tangent [FiniteDimensional ℝ E] {F : ℝ → E → E} {F' : ℝ → E → E →L[ℝ] E} {c : ℝ → E} {U : E → ℝ → E} (hF : Continuous (uncurry F))
    (hFd : ∀ s x, HasFDerivAt (F s) (F' s x) x) (hF' : Continuous (uncurry F')) (hU : Continuous (uncurry U))
    (h : ∀ p t, 0 ≤ t → U p t = p + c t + ∫ s in (0 : ℝ)..t, F s (U p s)) :
    ∃ D : E → ℝ → E →L[ℝ] E, Continuous (uncurry D) ∧ (∀ p t, 0 ≤ t → HasFDerivAt (fun q => U q t) (D p t) p) ∧
      ∀ p t, 0 ≤ t → D p t = ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, F' s (U p s) ∘L D p s := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  -- the solution operator of a linear equation with a parameter
  have hop : ∀ A : E → ℝ → E →L[ℝ] E, Continuous (uncurry A) → ∃ N : E → ℝ → E →L[ℝ] E, Continuous (uncurry N) ∧
      ∀ p t, 0 ≤ t → N p t = ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, A p s ∘L N p s := fun A hA =>
    linear_exists (A := fun p s => ContinuousLinearMap.compL ℝ E E E (A p s)) ((ContinuousLinearMap.compL ℝ E E E).continuous.comp hA) _
  have hslice : ∀ {G : Type _} [TopologicalSpace G] {N : E → ℝ → G}, Continuous (uncurry N) → ∀ p, Continuous (N p) := fun hN p =>
    hN.comp (continuous_const.prodMk continuous_id)
  obtain ⟨D, hD, hDe⟩ := hop (fun p s => F' s (U p s)) (hF'.comp (continuous_snd.prodMk hU))
  refine ⟨D, hD, fun p t ht => ?_, hDe⟩
  -- the averaged derivative
  set A : E → ℝ → E →L[ℝ] E := fun q s => ∫ θ in (0 : ℝ)..1, F' s (U p s + θ • (U q s - U p s)) with hAdef
  have hA : Continuous (uncurry A) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (X := E × ℝ)
      (f := fun r θ => F' r.2 (U p r.2 + θ • (U r.1 r.2 - U p r.2))) ?_ 0 1
    have h1 : Continuous fun r : (E × ℝ) × ℝ => U p r.1.2 := (hslice hU p).comp (by fun_prop)
    have h2 : Continuous fun r : (E × ℝ) × ℝ => U r.1.1 r.1.2 := hU.comp continuous_fst
    exact hF'.comp ((continuous_snd.comp continuous_fst).prodMk (h1.add (continuous_snd.smul (h2.sub h1))))
  obtain ⟨N, hN, hNe⟩ := hop A hA
  -- the difference of two solutions
  have hdiff : ∀ q s, 0 ≤ s → U q s - U p s = N q s (q - p) := by
    intro q s hs
    refine sub_eq_zero.1 (linear_unique (A := A q) (hslice hA q) (g := fun s => U q s - U p s - N q s (q - p))
      (((hslice hU q).sub (hslice hU p)).sub ((hslice hN q).clm_apply continuous_const)) (fun r hr => ?_) s hs)
    have hi : ∀ q, IntervalIntegrable (fun s => F s (U q s)) volume 0 r := fun q =>
      (hF.comp (continuous_id.prodMk (hslice hU q))).intervalIntegrable _ _
    have hAN : Continuous fun s => A q s ∘L N q s := (hslice hA q).clm_comp (hslice hN q)
    have h1 : N q r (q - p) = (q - p) + ∫ s in (0 : ℝ)..r, A q s (N q s (q - p)) := by
      rw [hNe q r hr, add_apply, ContinuousLinearMap.intervalIntegral_apply (hAN.intervalIntegrable _ _)]
      rfl
    have h2 : U q r - U p r = (q - p) + ∫ s in (0 : ℝ)..r, A q s (U q s - U p s) := by
      rw [h q r hr, h p r hr]
      have : ∀ s, A q s (U q s - U p s) = F s (U q s) - F s (U p s) := fun s =>
        (sub_eq_integral (hFd s) (hF'.comp (continuous_const.prodMk continuous_id)) (U p s) (U q s)).symm
      simp only [this]
      rw [intervalIntegral.integral_sub (hi q) (hi p)]
      abel
    rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · simp only [map_sub]
    · exact ((hslice hA q).clm_apply ((hslice hU q).sub (hslice hU p))).intervalIntegrable _ _
    · exact ((hslice hA q).clm_apply ((hslice hN q).clm_apply continuous_const)).intervalIntegrable _ _
  -- at `q = p` the two operators agree
  have hND : N p t = D p t := by
    have hA0 : ∀ s, A p s = F' s (U p s) := fun s => by simp [hAdef]
    have hFU : Continuous fun s => F' s (U p s) := hF'.comp (continuous_id.prodMk (hslice hU p))
    refine sub_eq_zero.1 (linear_unique (A := fun s => ContinuousLinearMap.compL ℝ E E E (F' s (U p s)))
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp hFU) (g := fun s => N p s - D p s) ((hslice hN p).sub (hslice hD p)) (fun r hr => ?_) t ht)
    rw [hNe p r hr, hDe p r hr, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · simp only [hA0, map_sub, ContinuousLinearMap.compL_apply]
    · exact ((hslice hA p).clm_comp (hslice hN p)).intervalIntegrable _ _
    · exact (hFU.clm_comp (hslice hD p)).intervalIntegrable _ _
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hNt : Continuous fun q => N q t := hN.comp (continuous_id.prodMk continuous_const)
  filter_upwards [Metric.continuousAt_iff'.1 hNt.continuousAt ε hε] with q hq
  rw [hdiff q t ht, ← hND, ← sub_apply]
  rw [dist_eq_norm] at hq
  exact (N q t - N p t).le_of_opNorm_le hq.le _

end Phi44Eps.Proofs.Tangent
