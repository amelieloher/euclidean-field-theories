module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Forced.ExistsUnique
import Phi44Eps.Proofs.Foundations.Forced.LinearOrder
import Phi44Eps.Proofs.Foundations.Tangent.First
import Phi44Eps.Proofs.S9.ChainEquation.Calculus
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Phi44Eps.Proofs.S9.ChainEquation.Time
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The tangent flow of the chain

Paper `paper/phi44eps.tex`, `l.src.tangent` (line 3003), the equation and the bound. The target is `chainTangentBound`.

In the time `t = log(R/r)` the drift is Lipschitz with a constant that is bounded only for bounded `t`. So for every `T` the drift is stopped at the time `T`. The stopped equation has the solutions
`U k` up to the time `T`, its tangent flow exists by `ForcedEquation.partTangent`, and it is bounded by the flow of the majorant `α d_u K_u G_u`, which is `exp ∫ α d_u K_u G_u`, because convolutions
commute (`exists_stopped`). The matrix `𝒥_r` is the derivative, so it does not depend on `T`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace SourceTangent

section General

variable {X : Type} [Fintype X]

/-- Two solutions of an equation with a Lipschitz drift agree. -/
private theorem unique_on {T L : ℝ} {b : ℝ → (X → ℝ) → X → ℝ} (hb : Continuous (Function.uncurry b)) (hL : ∀ t ∈ Icc 0 T, ∀ k k', ‖b t k - b t k'‖ ≤ L * ‖k - k'‖)
    {k : X → ℝ} {f u v : ℝ → X → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, ∀ x, u t x = k x + (∫ s in (0 : ℝ)..t, b s (u s) x) + f t x)
    (ev : ∀ t ∈ Icc 0 T, ∀ x, v t x = k x + (∫ s in (0 : ℝ)..t, b s (v s) x) + f t x) : ∀ t ∈ Icc 0 T, u t = v t := by
  have hcb {w : ℝ → X → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x : X) : ContinuousOn (fun s => b s (w s) x) (Icc 0 T) :=
    (continuous_apply x).comp_continuousOn (hb.comp_continuousOn (continuousOn_id.prodMk hw))
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => u s - v s) (b t (u t) - b t (v t)) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    refine ((Forced.hasDerivWithinAt_integral (hcb hu x) ht).sub (Forced.hasDerivWithinAt_integral (hcb hv x) ht)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE ht.2] with r hr
      simp only [Pi.sub_apply]
      rw [eu r ⟨ht.1.trans hr.1, hr.2⟩ x, ev r ⟨ht.1.trans hr.1, hr.2⟩ x]
      ring
    · simp only [Pi.sub_apply]
      rw [eu t ⟨ht.1, ht.2.le⟩ x, ev t ⟨ht.1, ht.2.le⟩ x]
      ring
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (hu.sub hv) hd (δ := 0) (K := L) (ε := 0) (by
      have : u 0 = v 0 := funext fun x => by rw [eu 0 h0 x, ev 0 h0 x]; simp
      simp [this]) (fun s hs => by simpa using hL s ⟨hs.1, hs.2.le⟩ (u s) (v s)) t ht
  rw [gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- A drift that is Lipschitz on bounded intervals of time, stopped at the time `T`. -/
private theorem isDissipativeDrift_stopped [DecidableEq X] {b : ℝ → (X → ℝ) → X → ℝ} (hb : Continuous (Function.uncurry b)) {T L : ℝ} (hT : 0 ≤ T) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ Icc 0 T, ∀ k k', ‖b t k - b t k'‖ ≤ L * ‖k - k'‖) : IsDissipativeDrift fun t : ℝ≥0 => b (min t T) := by
  have hlip (t : ℝ≥0) (φ ψ : X → ℝ) : ‖b (min t T) φ - b (min t T) ψ‖ ≤ L * ‖φ - ψ‖ := hL _ ⟨le_min t.2 hT, min_le_right _ _⟩ φ ψ
  refine ⟨?_, fun _ r => ⟨L, fun t _ φ ψ _ _ => hlip t φ ψ⟩, 1, Fintype.card X * L, Matrix.PosDef.one, fun t φ ψ => ?_⟩
  · exact hb.comp (((NNReal.continuous_coe.comp continuous_fst).min continuous_const).prodMk continuous_snd)
  · rw [Matrix.one_mulVec, Matrix.one_mulVec]
    have h1 (x : X) : (φ - ψ) x * (b (min t T) φ - b (min t T) ψ) x ≤ L * ((φ - ψ) ⬝ᵥ (φ - ψ)) := by
      obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun z => ‖(φ - ψ) z‖) ⟨x, Finset.mem_univ x⟩
      have hn : ‖φ - ψ‖ ≤ ‖(φ - ψ) z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => hz y (Finset.mem_univ y)
      calc _ ≤ ‖(φ - ψ) x‖ * ‖(b (min t T) φ - b (min t T) ψ) x‖ := by rw [← norm_mul]; exact le_abs_self _
        _ ≤ ‖(φ - ψ) z‖ * (L * ‖(φ - ψ) z‖) :=
            mul_le_mul (hz x (Finset.mem_univ x)) ((norm_le_pi_norm _ x).trans ((hlip t φ ψ).trans (mul_le_mul_of_nonneg_left hn hL0))) (norm_nonneg _) (norm_nonneg _)
        _ = L * ((φ - ψ) z * (φ - ψ) z) := by rw [Real.norm_eq_abs, ← abs_mul_abs_self ((φ - ψ) z)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun z => (φ - ψ) z * (φ - ψ) z) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ z)) hL0
    refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end General

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The tangent flow up to the time `T`. -/
private theorem exists_stopped (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {w : TorusSite N → ℝ≥0 → ℝ} (hw : ∀ x, Continuous (w x))
    {U : TorusField N → ℝ → TorusField N} (hU : ∀ k, IsChainPath N ε g lam R w k (U k)) (h : TorusField N) {T : ℝ} (hT : 0 ≤ T) :
    ∃ J : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ, Continuous J ∧
      (∀ t ∈ Icc 0 T, HasFDerivAt (fun k => U k (R * Real.exp (-t))) (Matrix.toLin' (J t)).toContinuousLinearMap h) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, J t x y = (1 : Matrix (TorusSite N) (TorusSite N) ℝ) x y +
        ∫ s in (0 : ℝ)..t, (chainResponse N ε g lam (R * Real.exp (-s)) (U h (R * Real.exp (-s))) * J s) x y) ∧
      ∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ J t x y ∧
        J t x y ≤ NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..t, chainResponse N ε g lam (R * Real.exp (-s)) 0 x y) x y := by
  let b : ℝ → TorusField N → TorusField N := fun t k => chainDrift N ε g lam (R * Real.exp (-t)) k
  let f : ℝ → TorusField N := smoothStochasticIntegral (chainNoiseMatrix N ε R) w
  let M : ℝ → TorusField N → Matrix (TorusSite N) (TorusSite N) ℝ := fun t k => chainResponse N ε g lam (R * Real.exp (-t)) k
  have hpos (t : ℝ) : 0 < R * Real.exp (-t) := ChainEquation.length_pos hR t
  have hb : Continuous (Function.uncurry b) := ChainEquation.continuous_drift hε hε1 hg hR
  have hMc : Continuous (Function.uncurry M) := continuous_response hε hε1 hg hR
  have hf : Continuous f := continuous_pi fun x => ChainEquation.continuous_smoothStochasticIntegral (ChainEquation.contDiff_noise hε hε1 hR) hw x
  have hf0 : f 0 = 0 := by
    funext x
    simp [f, smoothStochasticIntegral]
  obtain ⟨L, hL0, hL⟩ := ChainEquation.exists_lipschitz_drift (N := N) hε hε1 hg hR T
  have hdis : IsDissipativeDrift fun t : ℝ≥0 => b (min t T) := isDissipativeDrift_stopped hb hT hL0 hL
  -- the solutions of the stopped equation agree with `U k` up to the time `T`
  choose Φ hΦ using fun k => (forcedEquationExistsUnique (TorusSite N) _ hdis (fun t => f t) (hf.comp NNReal.continuous_coe) k).exists
  have hΦU (k : TorusField N) : ∀ t ∈ Icc 0 T, Φ k t.toNNReal = U k (R * Real.exp (-t)) := by
    obtain ⟨h1, h2⟩ := (ChainEquation.isChainPath_iff hε hε1 hg hR).1 (hU k)
    refine unique_on (k := k) (f := f) (u := fun t => Φ k t.toNNReal) hb hL ((hΦ k).2.continuous.comp continuous_real_toNNReal).continuousOn
      (h1.comp (ChainEquation.continuous_length R).continuousOn fun t ht => ChainEquation.length_mem hR ht.1) (fun t ht x => ?_) fun t ht x => h2 t ht.1 x
    have h3 := (hΦ k).2.integral_eq t.toNNReal x
    rw [(hΦ k).1, Real.coe_toNNReal _ ht.1, NNReal.coe_zero, hf0, Pi.zero_apply, sub_zero] at h3
    refine h3.trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [Real.coe_toNNReal _ hs.1, min_eq_left (hs.2.trans ht.2)]
  -- the derivative of the stopped drift
  have hjac (t : ℝ≥0) (φ : TorusField N) : driftJacobian (fun t : ℝ≥0 => b (min t T)) t φ = M (min t T) φ := by
    ext x y
    exact (hasFDerivAt_drift hε hε1 hg (hpos _) φ).2 x y
  have hjc : Continuous fun p : ℝ≥0 × TorusField N => driftJacobian (fun t : ℝ≥0 => b (min t T)) p.1 p.2 := by
    simp only [hjac]
    exact hMc.comp (((NNReal.continuous_coe.comp continuous_fst).min continuous_const).prodMk continuous_snd)
  obtain ⟨J, hJc, hJd, hJe⟩ := forcedEquationTangent (TorusSite N) _ hdis (fun t φ => (hasFDerivAt_drift hε hε1 hg (hpos _) φ).1) hjc (fun t => f t)
    (hf.comp NNReal.continuous_coe) Φ hΦ
  simp only [hjac] at hJe
  have hJh : Continuous (J h) := hJc.comp (continuous_const.prodMk continuous_id)
  -- the majorant
  let Mbar : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ := fun t => M (min t T) 0
  have hMbar : Continuous Mbar := hMc.comp ((continuous_id.min continuous_const).prodMk continuous_const)
  obtain ⟨hEc, hEe⟩ := exp_integral_eq hMbar fun t a x y => response_translate _ a x y
  have hMh : Continuous fun t : ℝ≥0 => M (min t T) (Φ h t) := hMc.comp ((NNReal.continuous_coe.min continuous_const).prodMk (hΦ h).2.continuous)
  have hnn := (linearFlowOrder (TorusSite N) (fun t => M (min t T) (Φ h t)) (J h) hMh hJh (fun t x y _ => response_nonneg hε hε1 hg (hpos _) _ x y) (hJe h)).1
  have hle := linearFlowOrderMajorant (TorusSite N) (fun t => M (min t T) (Φ h t)) (fun t => Mbar t) (J h)
    (fun t => NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..t, Mbar s x y)) hMh (hMbar.comp NNReal.continuous_coe) hJh (hEc.comp NNReal.continuous_coe)
    (fun t x y _ => response_nonneg hε hε1 hg (hpos _) _ x y) (fun t x y => response_le hε hε1 hg (hpos _) _ x y) (hJe h) fun t x y => by
      refine (hEe t x y).trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      simp only [Real.coe_toNNReal _ hs.1]
  refine ⟨fun t => J h t.toNNReal, hJh.comp continuous_real_toNNReal, fun t ht => ?_, fun t ht x y => ?_, fun t ht x y => ⟨hnn _ x y, ?_⟩⟩
  · have h1 := hJd h t.toNNReal
    have h2 : (fun k => Φ k t.toNNReal) = fun k => U k (R * Real.exp (-t)) := funext fun k => hΦU k t ht
    rwa [h2] at h1
  · have h1 := hJe h t.toNNReal x y
    rw [Real.coe_toNNReal _ ht.1] at h1
    refine h1.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [M, Real.coe_toNNReal _ hs.1, min_eq_left (hs.2.trans ht.2), hΦU h s ⟨hs.1, hs.2.trans ht.2⟩]
  · refine (hle t.toNNReal x y).trans_eq ?_
    rw [Real.coe_toNNReal _ ht.1]
    refine congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => NormedSpace.exp A x y) ?_
    ext x y
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [min_eq_left (hs.2.trans ht.2)]

/-- The matrices `α d_u K_u G_u(V_u)` are continuous in `u` along a continuous path `V`. -/
theorem continuousOn_response (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {V : ℝ → TorusField N} (hV : ContinuousOn V (Ioc 0 R)) :
    ContinuousOn (fun u => chainResponse N ε g lam u (V u)) (Ioc 0 R) := by
  have hlog : ContinuousOn (fun r => Real.log (R / r)) (Ioc 0 R) :=
    ContinuousOn.log (continuousOn_const.div continuousOn_id fun r hr => hr.1.ne') fun r hr => (div_pos hR hr.1).ne'
  refine ((continuous_response hε hε1 hg hR).comp_continuousOn (hlog.prodMk hV)).congr fun u hu => ?_
  simp only [Function.comp_apply, ChainEquation.length_log hu]

/-- `Π_{r,R}` in the time `t = log(R/r)`. -/
private theorem chainPropagator_eq (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    chainPropagator N ε g lam r R =
      NormedSpace.exp (Matrix.of fun x y => ∫ s in (0 : ℝ)..Real.log (R / r), chainResponse N ε g lam (R * Real.exp (-s)) 0 x y) := by
  rw [chainPropagator]
  congr 2
  ext x y
  have h1 := (continuousOn_response (N := N) (V := fun _ => 0) hε hε1 hg (hr.1.trans_le hr.2) continuousOn_const).mono fun u (hu : u ∈ Icc r R) => ⟨hr.1.trans_le hu.1, hu.2⟩
  exact ChainEquation.integral_changeTime hr.1 hr.2 (f := fun u => chainResponse N ε g lam u 0 x y)
    ((Continuous.matrix_elem continuous_id x y).comp_continuousOn h1)

end SourceTangent

open SourceTangent

/-- **Lemma 9.8, the equation and the bound** (`Phi44Eps.ChainTangent.partBound.Stmt`). -/
theorem chainTangentBound : Phi44Eps.ChainTangent.partBound.Stmt := by
  intro N _ ε g lam R hε hε1 hg hR w hw U hU h
  choose J hJc hJd hJe hJb using fun n : ℕ => exists_stopped hε hε1 hg hR hw hU h (Nat.cast_nonneg n)
  let D : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ := fun r => LinearMap.toMatrix' (fderiv ℝ (fun k => U k r) h : TorusField N →ₗ[ℝ] TorusField N)
  have hD {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) : D (R * Real.exp (-t)) = J n t := by
    simp only [D]
    rw [(hJd n t ht).fderiv]
    simp
  have hlogn {r : ℝ} (hr : r ∈ Ioc 0 R) : Real.log (R / r) ∈ Icc (0 : ℝ) ⌈Real.log (R / r)⌉₊ := ⟨ChainEquation.log_nonneg hr, Nat.le_ceil _⟩
  have hDc : ContinuousOn D (Ioc 0 R) := by
    intro r hr
    have hlog : ContinuousAt (fun r => Real.log (R / r)) r := (continuousAt_const.div continuousAt_id hr.1.ne').log (div_pos hR hr.1).ne'
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (R / r))
    refine (((hJc n).continuousAt.comp hlog).continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hlog.eventually_lt continuousAt_const hn)] with u hu hu'
      have h1 := hD (n := n) ⟨ChainEquation.log_nonneg hu, le_of_lt hu'⟩
      rwa [ChainEquation.length_log hu] at h1
    · have h1 := hD (n := n) ⟨ChainEquation.log_nonneg hr, hn.le⟩
      rwa [ChainEquation.length_log hr] at h1
  have hUc : ContinuousOn (U h) (Ioc 0 R) := continuousOn_pi.2 (hU h).continuousOn
  have hMc := continuousOn_response hε hε1 hg hR hUc
  refine ⟨D, fun r hr => ?_, fun x y => (Continuous.matrix_elem continuous_id x y).comp_continuousOn hDc,
    fun x y => (Continuous.matrix_elem continuous_id x y).comp_continuousOn hMc, fun r hr x y => ?_, fun r hr x y => ?_⟩
  · have h1 := hJd _ _ (hlogn hr)
    rwa [← hD (hlogn hr), ChainEquation.length_log hr] at h1
  · have h1 := hJe _ _ (hlogn hr) x y
    rw [← hD (hlogn hr), ChainEquation.length_log hr] at h1
    have h2 : ContinuousOn (fun u => (chainResponse N ε g lam u (U h u) * D u) x y) (Icc r R) :=
      ((Continuous.matrix_elem continuous_id x y).comp_continuousOn (hMc.mul hDc)).mono fun u hu => ⟨hr.1.trans_le hu.1, hu.2⟩
    rw [h1, ChainEquation.integral_changeTime hr.1 hr.2 h2]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (hlogn hr).1] at hs
    simp only [hD ⟨hs.1, hs.2.trans (hlogn hr).2⟩]
  · have h1 := hJb _ _ (hlogn hr) x y
    rwa [← hD (hlogn hr), ChainEquation.length_log hr, ← chainPropagator_eq hε hε1 hg hr] at h1

end Phi44Eps.Proofs
