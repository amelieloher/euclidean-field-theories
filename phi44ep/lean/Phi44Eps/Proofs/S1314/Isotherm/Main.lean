module

public import Phi44Eps.Statements.S1314.Isotherm
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1314.CriticalMagnetisation.Main
import Phi44Eps.Proofs.S1314.Isotherm.FixedPoint
import Phi44Eps.Proofs.S1314.Isotherm.Units
import Phi44Eps.Proofs.S1314.Magnetisation.Cutoff

/-!
# The critical isotherm

Paper `paper/phi44eps.tex`, lines 4837–4853. With `r = h^{-2/(3+α)}` the magnetisation `r^{(3-α)/2} M(λ_c,h)` differs from the one with the cutoff at `R = nr` by at most `C n^{-α}`, for all small `h`
at once. For fixed `n` the second one converges to `n^{-(3-α)/2} m_*(n^{(3+α)/2})` as `h ↓ 0`, a number that does not depend on `g`. So both families converge to the same number `M_*`. The bound of `M_*` is
the limit of e.magn.isotherm, since `g_R → g_*`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open Isotherm

/-- **The critical isotherm** (e.thm.Eh, line 341, proved at lines 4837–4853). -/
theorem criticalIsotherm_of (h1 : Phi44Eps.FixedPointRate.Stmt) (h2 : Phi44Eps.FixedPointData.Stmt) (h3 : Phi44Eps.FixedPointTaylor.Stmt)
    (h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) (h5 : Phi44Eps.FixedPointCumulants.Stmt) : Phi44Eps.CriticalIsotherm.Stmt := by
  obtain ⟨ε₁, hε₁, Hm⟩ := fixedPointMagnetisation_of h1 h2 h3 h4 h5
  obtain ⟨R₀, hR₀, H⟩ := h1
  obtain ⟨c₀, -, H⟩ := H R₀ le_rfl
  obtain ⟨ε₂, C₂, _, hε₂, Hr⟩ := H c₀ le_rfl
  obtain ⟨ε₃, D, hε₃, Hd⟩ := h2
  obtain ⟨hs, C, ε₄, hhs, hε₄, Hi⟩ := criticalMagnetisationIsotherm
  have hD1 : 0 < |D| + 1 := by positivity
  refine ⟨4 * |C| + |D|, min (min ε₁ ε₂) (min (min ε₃ ε₄) (min (1 / 5) (1 / (|D| + 1)))), by positivity, fun ε h0 hε => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := hε
  obtain ⟨-, hgε, hG0, -⟩ := Hd ε h0 e3
  have hDε : |D| * ε ≤ 1 := by
    rw [lt_div_iff₀ hD1] at e6
    nlinarith only [e6, h0]
  have hα : 0 < alphaExp ε := by unfold alphaExp; positivity
  -- the numbers `m_*(k)`, and the numbers `a_n` that do not depend on the coupling
  choose! m hm using Hm ε h0 e1
  let a : ℕ → ℝ := fun n => (n : ℝ) ^ (-((3 - alphaExp ε) / 2)) * m ((n : ℝ) ^ ((3 + alphaExp ε) / 2))
  have key (g : ℝ≥0∞) (hg : 0 < g) : ∃ L, Tendsto a atTop (𝓝 L) ∧
      Tendsto (fun h : ℝ => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) 0 h) (𝓝[>] 0) (𝓝 L) ∧
      |L * fixedCoupling ε ^ (1 / 3 : ℝ) - 1| ≤ |C| * fixedCoupling ε ^ (1 / 6 : ℝ) := by
    obtain ⟨hϖ, Hr⟩ := Hr ε h0 e2
    obtain ⟨hwd, Hr⟩ := Hr g hg
    have hgb : IsFerroParam g (-criticalMass ε g) := ⟨hg, fun h => neg_pos.2 (hwd.criticalIsingMass h)⟩
    have hr := tendsto_length h0
    set F : ℝ → ℝ := fun h => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) 0 h with hF
    -- the coupling converges
    have hc : Tendsto (runningCoupling ε g (criticalMass ε g)) atTop (𝓝 (fixedCoupling ε)) := by
      have h6 := (tendsto_lateError (g := g) hR₀ hϖ).const_mul C₂
      rw [mul_zero] at h6
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h6)
      filter_upwards [eventually_ge_atTop (lateLength R₀ ε g)] with R hR
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (Hr R hR).1
    have hc' := hc.comp hr
    have hc3 := hc'.rpow_const (p := (1 / 3 : ℝ)) (.inl hG0.ne')
    have hc6 := (hc'.rpow_const (p := (1 / 6 : ℝ)) (.inl hG0.ne')).const_mul |C|
    -- e.magn.isotherm
    have hiso : ∀ᶠ h in 𝓝[>] (0 : ℝ), |F h * runningCoupling ε g (criticalMass ε g) (h ^ (-(2 / (3 + alphaExp ε)))) ^ (1 / 3 : ℝ) - 1| ≤
        |C| * runningCoupling ε g (criticalMass ε g) (h ^ (-(2 / (3 + alphaExp ε)))) ^ (1 / 6 : ℝ) := by
      filter_upwards [Ioc_mem_nhdsGT hhs] with h hh
      obtain ⟨-, -, hG, h6⟩ := Hi ε h0 e4 g hg h _ hh.1 hh.2 rfl
      have e : F h * runningCoupling ε g (criticalMass ε g) (h ^ (-(2 / (3 + alphaExp ε)))) ^ (1 / 3 : ℝ) = magnetisation ε g (criticalMass ε g) 0 h /
          (h ^ ((3 - alphaExp ε) / (3 + alphaExp ε)) * runningCoupling ε g (criticalMass ε g) (h ^ (-(2 / (3 + alphaExp ε)))) ^ (-(1 / 3 : ℝ))) := by
        have h7 := Real.rpow_pos_of_pos hh.1 ((3 - alphaExp ε) / (3 + alphaExp ε))
        have h8 := Real.rpow_pos_of_pos hG (1 / 3)
        simp only [hF]
        rw [Real.rpow_neg hh.1.le ((3 - alphaExp ε) / (3 + alphaExp ε)), Real.rpow_neg hG.le (1 / 3)]
        field_simp
      rw [e]
      exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    -- the magnetisation in units of `r` is bounded
    have hs0 : 0 < fixedCoupling ε ^ (1 / 3 : ℝ) := by positivity
    set B : ℝ := (|C| * fixedCoupling ε ^ (1 / 6 : ℝ) + 2) / (fixedCoupling ε ^ (1 / 3 : ℝ) / 2) with hB
    have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ F h ∧ F h ≤ B := by
      filter_upwards [hiso, hc3.eventually_const_lt (half_lt_self hs0), hc6.eventually_lt_const (lt_add_one _), self_mem_nhdsWithin] with h h6 h7 h8 hh
      have hF0 : 0 ≤ F h := mul_nonneg (Real.rpow_nonneg (le_of_lt hh) _)
        (uniformFieldMagnetisationCutoff ε h0.le e5.le g _ hgb 1 h one_pos hh).2.2.2.1.le
      refine ⟨hF0, ?_⟩
      rw [hB, le_div_iff₀ (by positivity)]
      have h9 := (abs_le.1 h6).2
      simp only [Function.comp_apply] at h7 h8
      linarith [mul_le_mul_of_nonneg_left h7.le hF0]
    -- the two families have the same limit
    obtain ⟨L, hL, hFL⟩ := exists_common_limit (l := 𝓝[>] (0 : ℝ)) (F := F) (a := a)
      (G := fun n h => h ^ (-((3 - alphaExp ε) / (3 + alphaExp ε))) * magnetisation ε g (criticalMass ε g) (cutKernel ε (n * h ^ (-(2 / (3 + alphaExp ε))))) h)
      (e := fun n => B ^ 2 * (cutMass ε 1 * (n : ℝ) ^ (-alphaExp ε)))
      (by simpa using ((((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul (cutMass ε 1)).const_mul (B ^ 2)))
      (fun n hn => by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h6 := ((hm ((n : ℝ) ^ ((3 + alphaExp ε) / 2)) (by positivity) g hg).comp (hr.const_mul_atTop hn0)).const_mul ((n : ℝ) ^ (-((3 - alphaExp ε) / 2)))
        refine h6.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact (cut_eq h0 hh hn0 rfl).symm)
      (fun n hn => by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        filter_upwards [hbound, self_mem_nhdsWithin] with h h6 hh
        refine (cut_close h0 e5.le hgb hh hn0 rfl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h6.1 h6.2 2) ?_)
        have h7 : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
        rw [cutMass]
        positivity)
    exact ⟨L, hL, hFL, le_of_tendsto_of_tendsto ((hFL.mul hc3).sub_const 1).abs hc6 hiso⟩
  obtain ⟨L, hL, hFL, hLb⟩ := key 1 one_pos
  have hamp : isothermAmplitude ε = L := hFL.limUnder_eq
  rw [hamp]
  refine ⟨amplitude_bound h0 (by linarith) (abs_nonneg D) hDε (abs_nonneg C) hG0 (hgε.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg ε))) hLb, fun g hg => ?_⟩
  obtain ⟨L', hL', hFL', -⟩ := key g hg
  rwa [tendsto_nhds_unique hL hL']

end Phi44Eps.Proofs
