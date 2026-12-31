module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.S8.Profile.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The normalized free transform

Paper lines 4307, 4312, 4501. The second symbol formula shows that
`1 - d_r Ĝ_r(q) = O(r²)` for fixed parameters. Its derivative is `O(r)`
by the free flow equation.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Bounds

public theorem freeNormalized {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) (q : Space) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ G' : ℝ → ℝ, ContinuousOn G' (Ioi 0) ∧
      ∀ t > 0, HasDerivAt (fun t => cutMass ε t * freeCutFourier ε t q) (G' t) t ∧
        |cutMass ε t * freeCutFourier ε t q - 1| ≤ K * t ^ 2 ∧ |G' t| ≤ K * t := by
  let β := alphaExp ε / 2
  let c := subordConst ε
  let Γ := Real.Gamma (1 - β)
  let g : ℝ → ℝ := fun t => cutMass ε t * freeCutFourier ε t q
  let e : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 * ‖q‖ ^ 2))
  have hβ : 0 < β := by dsimp [β, alphaExp]; linarith
  have hβ' : β < 1 := by dsimp [β, alphaExp]; linarith
  have hc : 0 < c := FreeField.subordConst_pos he he'
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by linarith)
  have hg (t : ℝ) (ht : 0 < t) : 0 < g t ∧ g t ≤ 1 := by
    have hd := FreeField.cutMass_pos he' ht
    refine ⟨mul_pos hd (FreeField.freeCutFourier_pos he he' ht q), ?_⟩
    calc g t ≤ cutMass ε t * (cutMass ε t)⁻¹ := mul_le_mul_of_nonneg_left (FreeField.freeCutFourier_le he he' ht q) hd.le
      _ = 1 := mul_inv_cancel₀ hd.ne'
  let K := c * Γ * ‖q‖ ^ 2 / (1 - β)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnear (t : ℝ) (ht : 0 < t) : |g t - 1| ≤ K * t ^ 2 := by
    let I := ∫ u in Ioc 0 (t ^ 2), (1 - Real.exp (-u * ‖q‖ ^ 2)) * u ^ (-1 - β)
    let d := cutMass ε t
    have hd : 0 < d := FreeField.cutMass_pos he' ht
    have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun u hu => mul_nonneg (Kernels.one_sub_exp_nonneg (sq_nonneg _) hu.1.le) (Real.rpow_nonneg hu.1.le _)
    have hIbound : I ≤ ‖q‖ ^ 2 * (t ^ 2) ^ (1 - β) / (1 - β) := by
      have hint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Ioc 0 (t ^ 2)) :=
        (intervalIntegral.intervalIntegrable_rpow' (r := -β) (by linarith) (a := 0) (b := t ^ 2)).1
      have h := setIntegral_mono_on (FreeField.integrableOn_one_sub he he' (sq_nonneg ‖q‖) (t ^ 2)) (hint.const_mul (‖q‖ ^ 2)) measurableSet_Ioc (fun u hu => ?_)
      · have hv : (∫ u in Ioc 0 (t ^ 2), u ^ (-β)) = (t ^ 2) ^ (1 - β) / (1 - β) := by
          rw [← intervalIntegral.integral_of_le (sq_nonneg t), integral_rpow (Or.inl (by linarith : -1 < -β)), show -β + 1 = 1 - β by ring, Real.zero_rpow (by linarith : 1 - β ≠ 0), sub_zero]
        rw [integral_const_mul, hv, ← mul_div_assoc] at h
        exact h
      · have hb := (Kernels.one_sub_exp_le_min (s := ‖q‖ ^ 2) le_rfl hu.1.le).trans (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hu.1.le (-1 - β))
        convert hmul using 1
        have hp : u ^ (-β) = u ^ (-1 - β) * u := by
          rw [← Real.rpow_add_one hu.1.ne']; congr 1; ring
        rw [hp]; ring
    have hgEq : g t = d / (d + c * I) := by
      dsimp [g, d, c, I, β]
      rw [FreeField.freeCutFourier_eq, FreeField.cutSym_eq he he' ht (sq_nonneg _), div_eq_mul_inv]
      rfl
    have hden : 0 < d + c * I := by positivity
    rw [abs_of_nonpos (sub_nonpos.mpr (hg t ht).2), neg_sub, hgEq]
    calc 1 - d / (d + c * I) = c * I / (d + c * I) := by field_simp; ring
      _ ≤ c * I / d := div_le_div_of_nonneg_left (by positivity) hd (by linarith [mul_nonneg hc.le hI])
      _ ≤ c * (‖q‖ ^ 2 * (t ^ 2) ^ (1 - β) / (1 - β)) / d := by gcongr
      _ = K * t ^ 2 := by
        rw [div_eq_mul_inv, show d⁻¹ = Γ * t ^ alphaExp ε from FreeField.inv_cutMass ht, ← Real.rpow_natCast_mul ht.le 2 (1 - β)]
        have hp : t ^ ((2 : ℝ) * (1 - β)) * t ^ alphaExp ε = t ^ (2 : ℝ) := by
          rw [← Real.rpow_add ht]; congr 1; dsimp [β]; ring
        dsimp [K]
        calc c * (‖q‖ ^ 2 * t ^ ((2 : ℝ) * (1 - β)) / (1 - β)) * (Γ * t ^ alphaExp ε) =
              (c * Γ * ‖q‖ ^ 2 / (1 - β)) * (t ^ ((2 : ℝ) * (1 - β)) * t ^ alphaExp ε) := by ring
          _ = _ := by rw [hp, Real.rpow_two]
  let G' : ℝ → ℝ := fun t => t⁻¹ * (alphaExp ε * (e t * g t ^ 2 - g t))
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt g (G' t) t := by
    have h := (Comparison.hasDerivAt_cutMass ε ht).mul (FreeField.hasDerivAt_freeCutFourier he he' ht q)
    refine h.congr_deriv ?_
    dsimp [G', g, e, cutDensityFourier]
    ring
  have hgc : ContinuousOn g (Ioi 0) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hec : Continuous e := by dsimp [e]; fun_prop
  have hGcont : ContinuousOn G' (Ioi 0) :=
    (continuousOn_id.inv₀ (fun _ hx => hx.ne')).mul (continuousOn_const.mul ((hec.continuousOn.mul (hgc.pow 2)).sub hgc))
  let L := K + alphaExp ε * (K + ‖q‖ ^ 2)
  have hα : 0 ≤ alphaExp ε := by dsimp [alphaExp]; linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, G', hGcont, fun t ht => ⟨hder t ht, (hnear t ht).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hα (add_nonneg hK (sq_nonneg _)))) (sq_nonneg _)
  · have he0 : 0 < e t := Real.exp_pos _
    have he1 : e t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have heb : 1 - e t ≤ t ^ 2 * ‖q‖ ^ 2 := by
      dsimp [e]
      linarith [Real.add_one_le_exp (-(t ^ 2 * ‖q‖ ^ 2))]
    have hgb : 1 - g t ≤ K * t ^ 2 := by linarith [le_abs_self (-(g t - 1)), abs_neg (g t - 1), hnear t ht]
    have hh : 1 - e t * g t ≤ (K + ‖q‖ ^ 2) * t ^ 2 := by
      calc 1 - e t * g t = 1 - g t + g t * (1 - e t) := by ring
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hg t ht).2 (sub_nonneg.mpr he1), hgb, heb]
    have hnon : 0 ≤ 1 - e t * g t := by
      have := mul_le_mul_of_nonneg_right he1 (hg t ht).1.le
      linarith [(hg t ht).2]
    have heq : e t * g t ^ 2 - g t = -(g t * (1 - e t * g t)) := by ring
    dsimp [G']
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.le), abs_mul, abs_of_nonneg hα, heq, abs_neg, abs_of_nonneg (mul_nonneg (hg t ht).1.le hnon)]
    calc t⁻¹ * (alphaExp ε * (g t * (1 - e t * g t))) ≤ t⁻¹ * (alphaExp ε * ((K + ‖q‖ ^ 2) * t ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
          apply mul_le_mul_of_nonneg_left _ hα
          exact (mul_le_of_le_one_left hnon (hg t ht).2).trans hh
      _ = (alphaExp ε * (K + ‖q‖ ^ 2)) * t := by field_simp
      _ ≤ L * t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) ht.le

end Phi44Eps.Proofs.Bounds
