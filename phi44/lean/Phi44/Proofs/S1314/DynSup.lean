module

public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.TunedTori
import Phi44.Proofs.S1314.DynSup.Moments
import Phi44.Proofs.S1314.DynSup.Grid
import Phi44.Proofs.S1314.DynSup.Drift

/-! The uniform supremum bound of Lemma 13.1 (paper line 4469). -/

namespace Phi44.Proofs

open Filter MeasureTheory ProbabilityTheory DynSup
open scoped ENNReal Topology

private theorem gridTime_mem {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    gridTime T n k ∈ Set.Icc 0 T := by
  unfold gridTime
  refine ⟨by positivity, mul_le_of_le_one_right hT ((div_le_one (by positivity)).2 ?_)⟩
  exact_mod_cast hk

private theorem langevin_grid_sq {a b c : ℝ} :
    ENNReal.ofReal ((a + b + √2 * c) ^ 2) ≤
      3 * (ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2) + 2 * ENNReal.ofReal (c ^ 2)) := by
  have h (d : ℝ) : (a + b + d) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) :=
    by nlinarith only [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
  have he := ENNReal.ofReal_le_ofReal (h (√2 * c))
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at he
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_mul (by norm_num)] at he
  norm_num at he ⊢
  exact he

/-- Lemma 13.1, the estimate of the expected squared path supremum. -/
public theorem criticalDynamicsSupBound_of (h1 : Phi44.CriticalLangevinStationaryReversible.Stmt)
    (h2 : Phi44.FlowExports.Stmt) (h3 : Phi44.TunedMass.Stmt) (h4 : Phi44.TunedTori.Stmt) :
    Phi44.CriticalDynamicsSupBound.Stmt := by
  obtain ⟨g₁, hg₁, hstationary⟩ := h1
  obtain ⟨A, _, hmom⟩ := critical_site_moments h2 h3 h4
  obtain ⟨g₂, hg₂, hmom⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmom
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, ?_⟩
  intro g hg Ω _ P _ ξ φ hφ t ht
  have hg1 : g ∈ Set.Ioo 0 g₁ := ⟨hg.1, hg.2.trans_le (min_le_left _ _)⟩
  have hg2 : g ∈ Set.Ioo 0 g₂ := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  have hsol : IsLangevinSolution (criticalMass g) g (criticalLaw g) ξ φ P := hφ
  have hstat := ((hstationary g hg1).2 Ω P ξ φ hφ).1
  have hLaw (s : ℝ) (hs : 0 ≤ s) : HasLaw (φ s) (criticalLaw g) P :=
    stationary_marginal hstat hsol.initial_law hs
  let B₂ := ENNReal.ofReal ((A * Real.sqrt 2) ^ 2)
  let B₆ := ENNReal.ofReal ((A * Real.sqrt 6) ^ 6)
  have h₂ (x : Site) : (∫⁻ ψ, ENNReal.ofReal (ψ x ^ 2) ∂criticalLaw g) ≤ B₂ := by
    simpa only [Nat.cast_ofNat, sq_abs] using hmom hg2 2 (by decide) x
  have h₆ (x : Site) : (∫⁻ ψ, ENNReal.ofReal ((ψ x ^ 3) ^ 2) ∂criticalLaw g) ≤ B₆ := by
    simpa only [Nat.cast_ofNat, ← pow_mul, show (3 * 2 : ℕ) = 6 by decide,
      Even.pow_abs (by decide : Even 6)] using hmom hg2 6 (by decide) x
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨D, hDt, hD⟩ := drift_majorant (m := criticalMass g) (g := g) hLaw hsol.continuous
    (B₂ := B₂) (B₆ := B₆) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top h₂ h₆ hT
  obtain ⟨N, hNt, hN⟩ := noise_grid_majorant hsol.noise hT.le
  refine ⟨3 * (B₂ + D + 2 * N), ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hDt⟩, ENNReal.mul_lt_top (by norm_num) hNt⟩), ?_⟩
  intro x
  obtain ⟨ED, hEDm, hEDi, hED⟩ := hD x
  obtain ⟨EN, hENm, hENi, hEN⟩ := hN x
  let I (ω : Ω) := ENNReal.ofReal (φ 0 ω x ^ 2)
  have hcoord : Measurable (fun ψ : Field => ENNReal.ofReal (ψ x ^ 2)) := by fun_prop
  have hIm : AEMeasurable I P := hcoord.comp_aemeasurable hsol.initial_law.aemeasurable
  have hIi : (∫⁻ ω, I ω ∂P) ≤ B₂ := by
    unfold I
    rw [hsol.initial_law.lintegral_comp hcoord.aemeasurable]
    exact h₂ x
  have heq : ∀ᵐ ω ∂P, ∀ n k : ℕ,
      φ (gridTime T n k) ω x = φ 0 ω x +
        (∫ s in (0 : ℝ)..gridTime T n k, langevinDrift (criticalMass g) g (φ s ω) x) +
        √2 * ξ (timeSiteIndicator (gridTime T n k) x) ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
      hsol.integral_eq _ (by unfold gridTime; positivity) x
  have hmajor : ∀ᵐ ω ∂P, (⨆ s ∈ Set.Icc 0 t, ENNReal.ofReal (φ s ω x ^ 2)) ≤
      3 * (I ω + ED ω + 2 * EN ω) := by
    filter_upwards [hsol.continuous, heq, hED, hEN] with ω hcont hω hDω hNω
    refine iSup_le fun s => iSup_le fun hs => ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (by dsimp [T]; linarith)⟩
    let k := gridIndex T s
    have hk (n : ℕ) := gridIndex_le hT hsT.2 n
    have ha := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun n => gridTime T n (k n)) (grid_approaches hT hsT)
      (Eventually.of_forall fun n => (gridTime_mem hT.le (hk n)).1)
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hcont x s hs.1).tendsto.comp ha).pow 2)
    apply le_of_tendsto' hlim
    intro n
    change ENNReal.ofReal (φ (gridTime T n (k n)) ω x ^ 2) ≤ _
    rw [hω n (k n)]
    exact langevin_grid_sq.trans (by gcongr; exacts [hDω _ (gridTime_mem hT.le (hk n)), hNω n _ (hk n)])
  refine (lintegral_mono_ae hmajor).trans ?_
  have hID : AEMeasurable (fun ω => I ω + ED ω) P := hIm.add hEDm
  have hAll : AEMeasurable (fun ω => I ω + ED ω + 2 * EN ω) P :=
    hID.add (aemeasurable_const.mul hENm)
  rw [lintegral_const_mul'' _ hAll, lintegral_add_left' hID, lintegral_add_left' hIm,
    lintegral_const_mul'' _ hENm]
  gcongr

end Phi44.Proofs
