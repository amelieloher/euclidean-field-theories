module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Test functions and the error at late lengths

Proposition 11.5, paper lines 3944–3949, 4064 and 4074.
The auxiliary test radius and bounds are independent of the model.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.AverageRates

theorem length_pos {Rstar ε : ℝ} {g : ℝ≥0∞} (hR : 0 < Rstar) :
    0 < lateLength Rstar ε g := mul_pos hR (Real.exp_pos _)

theorem length_mono {R₀ Rstar ε : ℝ} {g : ℝ≥0∞} (hR : R₀ ≤ Rstar) :
    lateLength R₀ ε g ≤ lateLength Rstar ε g :=
  mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le

theorem error_mono {c₀ c₁ R₀ Rstar ε R : ℝ} {g : ℝ≥0∞}
    (hR₀ : 0 < R₀) (hR : R₀ ≤ Rstar) (hc : c₀ ≤ c₁)
    (h0 : 0 ≤ rateExp c₀ ε) (hRg : lateLength Rstar ε g ≤ R) :
    lateError c₀ R₀ ε g R ≤ lateError c₁ Rstar ε g R := by
  have h1 : 0 < lateLength R₀ ε g := length_pos hR₀
  have h2 : 0 < lateLength Rstar ε g := length_pos (hR₀.trans_le hR)
  have h3 : lateLength R₀ ε g ≤ lateLength Rstar ε g := length_mono hR
  have h4 : 1 ≤ R / lateLength Rstar ε g := (one_le_div h2).2 hRg
  have h5 : R / lateLength Rstar ε g ≤ R / lateLength R₀ ε g :=
    div_le_div_of_nonneg_left (h2.le.trans hRg) h1 h3
  have h6 : -rateExp c₀ ε ≤ -rateExp c₁ ε := by
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg ε)
    unfold rateExp
    linarith
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_nonpos (one_pos.trans_le h4) h5 (neg_nonpos.mpr h0)).trans
      (Real.rpow_le_rpow_of_exponent_le h4 h6)) (sq_nonneg ε)

theorem error_tendsto {c Rstar ε : ℝ} {g : ℝ≥0∞} (hR : 0 < Rstar)
    (hc : 0 < rateExp c ε) :
    Tendsto (lateError c Rstar ε g) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hc).comp
    (tendsto_id.atTop_div_const (length_pos (g := g) (ε := ε) hR))
  change Tendsto (fun R => ε ^ 2 * (R / lateLength Rstar ε g) ^ (-rateExp c ε)) atTop (𝓝 0)
  simpa only [mul_zero, Function.comp_apply, id_eq] using h.const_mul (ε ^ 2)

theorem limit_of_pair_bound {F D : ℝ → ℝ} {C L A : ℝ}
    (hF : Tendsto F atTop (𝓝 L)) (hD : Tendsto D atTop (𝓝 0))
    (h : ∀ R S, A ≤ R → A ≤ S → |F R - F S| ≤ C * (D R + D S)) :
    ∀ R, A ≤ R → |F R - L| ≤ C * D R := by
  intro R hR
  have H := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hF).abs)
    ((tendsto_const_nhds.add hD).const_mul C)
    ((eventually_ge_atTop A).mono fun S hS => h R S hR hS)
  simpa only [add_zero] using H

theorem coord_le_opNorm {k : ℕ} (i : Fin k → Fin 3) (f : Space → ℝ)
    (z : Space) : |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ k f z‖ := by
  simpa only [coordDeriv, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single,
    norm_one, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ k f z).le_opNorm fun t => EuclideanSpace.single (i t) 1

theorem abs_le_of_jet {B : ℝ} {f : Space → ℝ}
    (hB : ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ∀ x, |f x| ≤ B := by
  intro x
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB 0 (by omega) x

theorem cube_of_test {a : ℝ} {f : Space → ℝ} (h : IsC2Test a f) :
    SupportedInCube a f := by
  intro x
  rintro ⟨k, hk⟩
  exact h.2.1 x (hk.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k))

theorem cc_of_cube {a : ℝ} {f : Space → ℝ} (hf : Continuous f)
    (hs : SupportedInCube a f) : IsCc f := by
  refine ⟨hf, HasCompactSupport.intro (isCompact_closedBall (0 : Space) (3 * max a 1)) ?_⟩
  intro x hx
  apply hs
  by_contra hn
  push Not at hn
  have hnorm : ‖x‖ ≤ 3 * max a 1 := by
    have hsum : ‖x‖ ^ 2 = ∑ k, (x k) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp only [Real.norm_eq_abs, sq_abs]
    have hsq : ∑ k : Fin 3, (x k) ^ 2 ≤ 3 * max a 1 ^ 2 := by
      calc
        _ ≤ ∑ _k : Fin 3, max a 1 ^ 2 := Finset.sum_le_sum fun k _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((hn k).trans (le_max_left a 1)) 2
        _ = _ := by simp
    have hmax : 1 ≤ max a 1 := le_max_right _ _
    nlinarith only [hsum, hsq, norm_nonneg x, hmax, sq_nonneg (max a 1)]
  exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm)

theorem local_test_of_ball {a : ℝ} {f : Space → ℝ} (hf : IsC2Test a f)
    (ha : 1 ≤ a) : IsLocalTest a 0 (a⁻¹ • f) := by
  refine ⟨(show ContDiff ℝ 2 (a⁻¹ • f) from hf.1.const_smul a⁻¹), fun z hz => ?_, fun k hk i z => ?_⟩
  · simp only [sub_zero] at hz
    simp [hf.2.1 z hz]
  · have e := iteratedFDeriv_const_smul_apply (a := a⁻¹) (hf.1.of_le (by exact_mod_cast hk)).contDiffAt (x := z)
    refine (coord_le_opNorm i _ z).trans ?_
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hf.2.2 k hk z) (by positivity)).trans_eq
      (inv_mul_cancel₀ (one_pos.trans_le ha).ne')

end Phi44Eps.Proofs.AverageRates
