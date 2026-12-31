module

public import Phi44Eps.Statements.S9.ChainStatements
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S9.ChainEquation.Calculus
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Phi44Eps.Proofs.S9.ChainEquation.Main
import Phi44Eps.Proofs.S9.ChainEquation.Time
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The solution of the equation of the chain as a function of the Brownian path

Paper `paper/phi44eps.tex`, lines 2972 and 8901. For a fixed value `k` at the length `R` the solution at the length `r` is a continuous function of the path of the Brownian motion, for the uniform convergence on
bounded intervals (`continuous_solution`): the noise is additive and the drift is Lipschitz. So it is measurable, and its law under the Wiener measure is the law of the observation `h_r` that belongs to `(R,k)`
(`map_solution`), because the paths of the noise of every chain have the Wiener law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs.LowerTangent

open Reversible Reversible.Wiener

/-! ### Dependence on the forcing -/

section General

variable {X : Type} [Fintype X]

/-- Two solutions with the same Lipschitz drift and with forcings whose distance is at most `δ`. -/
private theorem norm_sub_le_of_forcing {T L δ : ℝ} {b : ℝ → (X → ℝ) → X → ℝ} (hb : Continuous (Function.uncurry b)) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ Icc 0 T, ∀ k k', ‖b t k - b t k'‖ ≤ L * ‖k - k'‖) {k : X → ℝ} {f f' u v : ℝ → X → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hf : Continuous f) (hf' : Continuous f') (hδ : ∀ t ∈ Icc 0 T, ‖f t - f' t‖ ≤ δ)
    (eu : ∀ t ∈ Icc 0 T, ∀ x, u t x = k x + (∫ s in (0 : ℝ)..t, b s (u s) x) + f t x)
    (ev : ∀ t ∈ Icc 0 T, ∀ x, v t x = k x + (∫ s in (0 : ℝ)..t, b s (v s) x) + f' t x) : ∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ gronwallBound 0 L (L * δ) t + δ := by
  have hcb {w : ℝ → X → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x : X) : ContinuousOn (fun s => b s (w s) x) (Icc 0 T) :=
    (continuous_apply x).comp_continuousOn (hb.comp_continuousOn (continuousOn_id.prodMk hw))
  let D : ℝ → X → ℝ := fun t => (u t - f t) - (v t - f' t)
  have hD : ContinuousOn D (Icc 0 T) := (hu.sub hf.continuousOn).sub (hv.sub hf'.continuousOn)
  have eD : ∀ t ∈ Icc 0 T, ∀ x, D t x = (∫ s in (0 : ℝ)..t, b s (u s) x) - ∫ s in (0 : ℝ)..t, b s (v s) x := by
    intro t ht x
    simp only [D, Pi.sub_apply, eu t ht x, ev t ht x]
    ring
  have hle : ∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ ‖D t‖ + δ := by
    intro t ht
    have h1 : u t - v t = D t + (f t - f' t) := by simp only [D]; abel
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hδ t ht))
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt D (b t (u t) - b t (v t)) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    refine ((Forced.hasDerivWithinAt_integral (hcb hu x) ht).sub (Forced.hasDerivWithinAt_integral (hcb hv x) ht)).congr_of_eventuallyEq ?_ (eD t ⟨ht.1, ht.2.le⟩ x)
    filter_upwards [Icc_mem_nhdsGE ht.2] with r hr using eD r ⟨ht.1.trans hr.1, hr.2⟩ x
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hD hd (δ := 0) (K := L) (ε := L * δ) (by
      have : D 0 = 0 := funext fun x => by rw [eD 0 h0 x]; simp
      simp [this]) (fun s hs => by
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
        exact (hL s hs' (u s) (v s)).trans ((mul_le_mul_of_nonneg_left (hle s hs') hL0).trans_eq (by ring))) t ht
  rw [sub_zero] at h
  exact (hle t ht).trans (add_le_add h le_rfl)

/-- The integral of a smooth matrix function against a path depends continuously on the path. -/
private theorem exists_forcing_bound {a : ℝ → Matrix X X ℝ} (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (w w' : X → ℝ≥0 → ℝ), 0 ≤ δ → (∀ y, Continuous (w y)) → (∀ y, Continuous (w' y)) → (∀ y, ∀ u : ℝ≥0, (u : ℝ) ≤ T → |w y u - w' y u| ≤ δ) →
      ∀ t ∈ Icc 0 T, ‖smoothStochasticIntegral a w t - smoothStochasticIntegral a w' t‖ ≤ K * δ := by
  have h1 (x y : X) : ∃ C, ∀ t ∈ Icc 0 T, ‖a t x y‖ ≤ C := isCompact_Icc.exists_bound_of_continuousOn (ha x y).continuous.continuousOn
  have h2 (x y : X) : ∃ C, ∀ t ∈ Icc 0 T, ‖deriv (fun s => a s x y) t‖ ≤ C := isCompact_Icc.exists_bound_of_continuousOn ((ha x y).continuous_deriv le_rfl).continuousOn
  choose A hA using h1
  choose A' hA' using h2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hA0 (x y : X) : 0 ≤ A x y := (norm_nonneg _).trans (hA x y 0 h0)
  have hA0' (x y : X) : 0 ≤ A' x y := (norm_nonneg _).trans (hA' x y 0 h0)
  have hK0 (x y : X) : 0 ≤ A x y + A x y + A' x y * T := by
    have := hA0 x y; have := hA0' x y; positivity
  refine ⟨∑ x, ∑ y, (A x y + A x y + A' x y * T), Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hK0 x y, fun δ w w' hδ hw hw' h t ht => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hK0 x y) hδ)).2 fun x => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => ∑ y, (A x y + A x y + A' x y * T)) (fun x _ => Finset.sum_nonneg fun y _ => hK0 x y) (Finset.mem_univ x)) hδ)
  rw [Pi.sub_apply, smoothStochasticIntegral, smoothStochasticIntegral, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hc (w : X → ℝ≥0 → ℝ) (hw : ∀ y, Continuous (w y)) : Continuous fun s : ℝ => deriv (fun s => a s x y) s * w y s.toNNReal :=
    ((ha x y).continuous_deriv le_rfl).mul ((hw y).comp continuous_real_toNNReal)
  have e : (a t x y * w y t.toNNReal - a 0 x y * w y 0 - ∫ s in (0 : ℝ)..t, deriv (fun s => a s x y) s * w y s.toNNReal) -
      (a t x y * w' y t.toNNReal - a 0 x y * w' y 0 - ∫ s in (0 : ℝ)..t, deriv (fun s => a s x y) s * w' y s.toNNReal) =
      a t x y * (w y t.toNNReal - w' y t.toNNReal) - a 0 x y * (w y 0 - w' y 0) - ∫ s in (0 : ℝ)..t, deriv (fun s => a s x y) s * (w y s.toNNReal - w' y s.toNNReal) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub ((hc w hw).intervalIntegrable _ _) ((hc w' hw').intervalIntegrable _ _)]
    ring
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 T) : ‖w y s.toNNReal - w' y s.toNNReal‖ ≤ δ := h y _ (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
  have hdiff0 : ‖w y 0 - w' y 0‖ ≤ δ := h y 0 hT
  have i1 : ‖∫ s in (0 : ℝ)..t, deriv (fun s => a s x y) s * (w y s.toNNReal - w' y s.toNNReal)‖ ≤ A' x y * T * δ := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := A' x y * δ) (f := fun s => deriv (fun s => a s x y) s * (w y s.toNNReal - w' y s.toNNReal)) fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [norm_mul]
      exact mul_le_mul (hA' x y s hs') (hdiff s hs') (norm_nonneg _) (hA0' x y)
    refine h3.trans ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    calc _ ≤ A' x y * δ * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (hA0' x y) hδ)
      _ = _ := by ring
  rw [e]
  calc _ ≤ ‖a t x y * (w y t.toNNReal - w' y t.toNNReal)‖ + ‖a 0 x y * (w y 0 - w' y 0)‖ + A' x y * T * δ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) i1)
    _ ≤ A x y * δ + A x y * δ + A' x y * T * δ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (add_le_add (mul_le_mul (hA x y t ht) (hdiff t ht) (norm_nonneg _) (hA0 x y)) (mul_le_mul (hA x y 0 h0) hdiff0 (norm_nonneg _) (hA0 x y))) le_rfl
    _ = _ := by ring

end General

/-! ### The chain -/

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The path of the noise that a point of the Wiener space gives. -/
@[expose] def pathOf (z : WienerPath (TorusSite N)) : TorusSite N → ℝ≥0 → ℝ := fun x t => z t x

theorem continuous_pathOf (z : WienerPath (TorusSite N)) (x : TorusSite N) : Continuous (pathOf z x) := by
  unfold pathOf
  fun_prop

/-- **The solution is a continuous function of the Brownian path.** -/
theorem continuous_solution (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {k : TorusField N} {F : WienerPath (TorusSite N) → ℝ → TorusField N}
    (hF : ∀ z, IsChainPath N ε g lam R (pathOf z) k (F z)) {r : ℝ} (hr : r ∈ Ioc 0 R) : Continuous fun z => F z r := by
  set T := Real.log (R / r) with hTdef
  have hT : 0 ≤ T := ChainEquation.log_nonneg hr
  have hσ := ChainEquation.contDiff_noise (N := N) hε hε1 hR
  obtain ⟨L, hL0, hL⟩ := ChainEquation.exists_lipschitz_drift (N := N) hε hε1 hg hR T
  obtain ⟨K, hK0, hK⟩ := exists_forcing_bound hσ hT
  have hf (z : WienerPath (TorusSite N)) : Continuous (smoothStochasticIntegral (chainNoiseMatrix N ε R) (pathOf z)) :=
    continuous_pi fun x => ChainEquation.continuous_smoothStochasticIntegral hσ (continuous_pathOf z) x
  have key (z z' : WienerPath (TorusSite N)) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y, ∀ u : ℝ≥0, (u : ℝ) ≤ T → |pathOf z y u - pathOf z' y u| ≤ δ) :
      ‖F z r - F z' r‖ ≤ gronwallBound 0 L (L * (K * δ)) T + K * δ := by
    obtain ⟨c1, e1⟩ := (ChainEquation.isChainPath_iff hε hε1 hg hR).1 (hF z)
    obtain ⟨c2, e2⟩ := (ChainEquation.isChainPath_iff hε hε1 hg hR).1 (hF z')
    have hc {V : ℝ → TorusField N} (hV : ContinuousOn V (Ioc 0 R)) : ContinuousOn (fun t => V (R * Real.exp (-t))) (Icc 0 T) :=
      hV.comp (ChainEquation.continuous_length R).continuousOn fun t ht => ChainEquation.length_mem hR ht.1
    have h1 := norm_sub_le_of_forcing (ChainEquation.continuous_drift hε hε1 hg hR) hL0 hL (hc c1) (hc c2) (hf z) (hf z')
      (hK δ _ _ hδ (continuous_pathOf z) (continuous_pathOf z') h) (fun t ht x => e1 t ht.1 x) (fun t ht x => e2 t ht.1 x) T ⟨hT, le_rfl⟩
    simpa only [hTdef, ChainEquation.length_log hr] using h1
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.continuousAt_iff'.2 fun η hη => ?_
  have hlim : Tendsto (fun δ : ℝ => gronwallBound 0 L (L * (K * δ)) T + K * δ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ => gronwallBound 0 L (L * (K * δ)) T + K * δ :=
      ((gronwallBound_continuous_ε 0 L T).comp (by fun_prop)).add (by fun_prop)
    have h := hc.tendsto 0
    rwa [mul_zero, mul_zero, gronwallBound_ε0_δ0, add_zero] at h
  obtain ⟨δ, hδη, hδ⟩ := ((hlim.eventually_lt_const hη).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi 0)).exists
  have hz := Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 z₀)) (Icc 0 T.toNNReal) isCompact_Icc) δ hδ
  filter_upwards [hz] with z hz
  rw [dist_eq_norm]
  refine (key z z₀ (le_of_lt hδ) fun y u hu => ?_).trans_lt hδη
  have h1 := (hz u ⟨zero_le, (Real.le_toNNReal_iff_coe_le hT).2 hu⟩).le
  rw [dist_comm, dist_eq_norm] at h1
  exact (PiLp.norm_apply_le (z u - z₀ u) y).trans h1

/-- In a chain that belongs to `(R,k)` the observations are the solution for the path of the noise. -/
theorem ae_solution (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {k : TorusField N} {F : WienerPath (TorusSite N) → ℝ → TorusField N}
    (hF : ∀ z, IsChainPath N ε g lam R (pathOf z) k (F z)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N} {H : ℝ → Ω → TorusField N}
    (hch : IsTorusChain N ε g lam (.ofReal R) k φ H P) :
    ∃ Z : Ω → WienerPath (TorusSite N), AEMeasurable Z P ∧ P.map Z = wienerMeasure (TorusSite N) ∧ ∀ᵐ ω ∂P, ∀ r ∈ Ioc 0 R, H r ω = F (Z ω) r := by
  have hP := hch.isProbabilityMeasure
  have hb : IsChainBase (ENNReal.ofReal R) k := ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hRm : R ∈ chainLengths (ENNReal.ofReal R) := ⟨hR, le_rfl⟩
  obtain ⟨W, hW, hsol, -⟩ := observationChainEquation N ε g lam _ k hε hε1 hg hb Ω P φ H hch R hRm
  have hstart : ∀ᵐ ω ∂P, H R ω = k := by
    have h1 : P.map (H R) = Measure.dirac k := by
      rw [← ObsLaws.obsLaw_self (N := N) (ε := ε) (lam := lam) hg.1 hR k, torusObsLaw, ← observationPairLaw N ε g lam _ k hε hε1 hg hb Ω P φ H hch R hRm,
        Measure.map_map measurable_snd (hch.measurable_field.prodMk (hch.measurable_obs R hRm))]
      rfl
    have h2 : ∀ᵐ x ∂P.map (H R), x = k := by
      rw [h1, ae_dirac_iff (measurableSet_eq)]
    exact ae_of_ae_map (hch.measurable_obs R hRm).aemeasurable h2
  refine ⟨noiseDriver W, aemeasurable_noiseDriver hW, map_noiseDriver hW, ?_⟩
  filter_upwards [hsol, hstart, ae_continuous_noise hW] with ω h1 h2 h3 r hr
  have h4 : pathOf (noiseDriver W ω) = noisePath W ω := by
    funext x t
    rw [pathOf, noiseDriver_apply h3]
    rfl
  have h5 := hF (noiseDriver W ω)
  rw [h4] at h5
  rw [h2] at h1
  obtain ⟨U, -, hU⟩ := observationChainUnique N ε g lam R hε hε1 hg hR (noisePath W ω) h3 k
  exact (hU _ h1 r hr).trans (hU _ h5 r hr).symm

/-- **The law of the solution** under the Wiener measure is the law of `h_r` that belongs to `(R,k)`. -/
theorem map_solution (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {k : TorusField N} {F : WienerPath (TorusSite N) → ℝ → TorusField N}
    (hF : ∀ z, IsChainPath N ε g lam R (pathOf z) k (F z)) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    (wienerMeasure (TorusSite N)).map (fun z => F z r) = torusObsLaw N ε g lam r (.ofReal R) k := by
  have hb : IsChainBase (ENNReal.ofReal R) k := ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
  have hrm : r ∈ chainLengths (ENNReal.ofReal R) := (mem_chainLengths_ofReal hR).2 hr
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ k hε hε1 hg hb
  obtain ⟨Z, hZ, hZl, hZe⟩ := ae_solution hε hε1 hg hR hF hch
  have hm := (continuous_solution hε hε1 hg hR hF hr).measurable
  rw [← hZl, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ, torusObsLaw, ← observationPairLaw N ε g lam _ k hε hε1 hg hb Ω P φ H hch r hrm,
    Measure.map_map measurable_snd (hch.measurable_field.prodMk (hch.measurable_obs r hrm))]
  refine Measure.map_congr ?_
  filter_upwards [hZe] with ω h using (h r hr).symm

end Phi44Eps.Proofs.LowerTangent
