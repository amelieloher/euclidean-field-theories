module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Proofs.P1.OU.ResponseSector
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.SlowObservables
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform approximation by normalized slow observables

At the large slow radius, (e.Wall) and momentum orthogonality bound
the replacement error in paper line 4954 uniformly in the test
coefficients of bounded rescaled energy.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- After taking the torus volume limit, the difference between
the normalized response superposition and the spin-wave test tends
to zero uniformly over bounded coefficient energies. -/
public theorem ou_tuned_slow_response_limit
    (hAll : ResponseAllMomenta.Stmt) (hComp : ResponseComparison.Stmt)
    (hFlow : CriticalFlow.Stmt) (hEx : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g),
      ∀ (a Q : ℝ), 0 < a → 0 ≤ Q → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ m : ℕ, a * R ∈ Icc (D.ell m) (D.ell (m + 1)) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop, ∀ (J : Finset (TorusSite (D.side M))) (c : TorusSite (D.side M) → ℂ),
        R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 ≤ Q ^ 2 →
        let s := a * R
        let μ := T.gibbs M
        lpNorm (fun ψ => (∑ j ∈ J, c j / (responseCoeff μ (wave j) (Z M j s) : ℂ) * Z M j s ψ) -
          ∑ j ∈ J, c j * wave j ψ) 2 μ ≤ ε := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hAll
      (MobilityAux.tunedEventually_and hComp hFlow)))
  intro D ⟨hb, ⟨C, hC, hAll⟩, ⟨_, _, hComp⟩, _, _, _, _, hFlow⟩
  filter_upwards [hAll, hComp, hFlow, self_mem_nhdsWithin] with g hAll hComp hFlow hg
  have hg₀ : 0 < g := hg
  intro T a Q ha hQ ε hε
  obtain ⟨_, _, _, _, _, hSummable, _, _⟩ := hFlow.2 T
  have hgsmall : Tendsto (fun m => |T.critG m|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSummable.tendsto_atTop_zero)
  let d := ε / (C * a * (Q + 1))
  have hd : 0 < d := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgsmall.eventually_lt_const hd)
  have hℓ : Monotone D.ell := pow_right_mono₀ (by exact_mod_cast (show 1 ≤ D.b by omega))
  filter_upwards [eventually_gt_atTop (max 1 (D.ell N / a))] with R hR m hm A Z G hResp
  have hR₀ : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  let s := a * R
  have hs : 0 < s := mul_pos ha hR₀
  have hlarge : D.ell N < s := by
    simpa only [s, mul_comm a] using (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hR)
  have hNm : N ≤ m := by
    by_contra! h
    exact hlarge.not_ge (hm.2.trans (hℓ h))
  have hCoupling : ∀ᶠ M in atTop, |T.coup M m| < d :=
    ((T.tendsto_coup m).abs).eventually_lt_const (hN m hNm)
  obtain ⟨M₀, hAll⟩ := hAll T m
  filter_upwards [hCoupling, eventually_ge_atTop (max 1 M₀)] with M hCoupling hM J c hc
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hM₀ : M₀ ≤ M := (le_max_right _ _).trans hM
  let μ := T.gibbs M
  let α := fun j => responseCoeff μ (wave j) (Z M j s)
  let K := C * |T.coup M m|
  have hK : 0 ≤ K := by positivity
  have hLp (j : TorusSite (D.side M)) : MemLp (Z M j s) 2 μ ∧ MemLp (wave j) 2 μ :=
    ⟨(hResp M hM₁ j s hs).2.1.1, (hEx _ (T.lam M) g hg₀ j).1⟩
  have hα (j : TorusSite (D.side M)) : 1 ≤ α j :=
    (hComp T M hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s s hs le_rfl).2.2.2.2.2.1
  have hShift (x : TorusSite (D.side M)) : μ.map (torusShiftField x) = μ := by
    have e : torusShiftField x = fun (φ : TorusField (D.side M)) y => φ (y + -x) := by
      funext φ y
      exact congrArg φ (sub_eq_add_neg y x)
    rw [e]
    exact (measurePreserving_torusGibbs_shift (T.lam M) g (-x)).map_eq
  have hW (j : TorusSite (D.side M)) :
      sqNorm μ (nonlinearResponse μ (wave j) (Z M j s)) ≤ ENNReal.ofReal ((K * s) ^ 2) := by
    have hh := hAll M hM₀ hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s hm
    simpa only [K, mul_pow, sq_abs] using hh
  have hII := ou_slow_response_sq_error_le hShift J (fun j => Z M j s)
    (fun j _ => (hLp j).1) (fun j _ => (hLp j).2)
    (fun j _ => ou_response_in_sector hEx (T.lam M) g hg₀ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) hs)
    (fun j _ => ou_wave_in_sector _ j) (fun j _ => hα j) c K s (fun j _ => hW j)
  let F := fun ψ => (∑ j ∈ J, c j / (α j : ℂ) * Z M j s ψ) - ∑ j ∈ J, c j * wave j ψ
  have hF : MemLp F 2 μ := by
    exact (memLp_finsetSum _ fun j _ => ((hLp j).1.const_mul _)).sub
      (memLp_finsetSum _ fun j _ => (hLp j).2.const_mul _)
  have hSq : lpNorm F 2 μ ^ 2 = (sqNorm μ F).toReal := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), sqNorm, ← integral_toReal (hF.aemeasurable.enorm.pow_const 2)
      (Eventually.of_forall fun _ => ENNReal.pow_lt_top (by simp))]
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]
  change lpNorm F 2 μ ≤ ε
  apply (sq_le_sq₀ lpNorm_nonneg hε.le).mp
  rw [hSq]
  refine hII.trans ?_
  have hProd : K * a * Q ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < C * a * (Q + 1) by positivity)).mp hCoupling.le
    have hh' : K * a * Q ≤ K * a * (Q + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num))
      (mul_nonneg hK ha.le)
    dsimp only [K] at hh' ⊢
    linarith only [hh', hh, show |T.coup M m| * (C * a * (Q + 1)) = C * |T.coup M m| * a * (Q + 1) by ring]
  calc
    _ = (K * a) ^ 2 * (R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2) := by dsimp only [s]; ring
    _ ≤ (K * a) ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (K * a * Q) ^ 2 := (mul_pow ..).symm
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hProd 2

end Phi44.Proofs
