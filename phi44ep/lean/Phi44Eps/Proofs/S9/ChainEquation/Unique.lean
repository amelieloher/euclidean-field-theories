module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Forced.ExistsUnique
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Phi44Eps.Proofs.S9.ChainEquation.Time

/-!
# The equation of the chain has exactly one solution

Paper `paper/phi44eps.tex`, `l.src.chain`(iii), lines 2972 and 2996. The target is `observationChainUnique`. In the time `t = log(R/r)` the equation is an integral equation with a continuous
forcing. The drift is Lipschitz in the field, but its constant is bounded only for `t` in a bounded interval. So for every `T` the drift is stopped at the time `T`; the solutions for two
values of `T` agree up to the smaller one, and together they give the solution on `0 < r ≤ R`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace ChainEquation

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

/-- An equation with a drift that is Lipschitz on bounded intervals of time has a solution on `[0,∞)`. -/
private theorem exists_solution [DecidableEq X] {b : ℝ → (X → ℝ) → X → ℝ} (hb : Continuous (Function.uncurry b))
    (hL : ∀ T : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ k k', ‖b t k - b t k'‖ ≤ L * ‖k - k'‖) (k : X → ℝ) {f : ℝ → X → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    ∃ u : ℝ → X → ℝ, ContinuousOn u (Ici 0) ∧ ∀ t, 0 ≤ t → ∀ x, u t x = k x + (∫ s in (0 : ℝ)..t, b s (u s) x) + f t x := by
  choose L hL0 hL using hL
  -- the drift that is stopped at the time `n`
  let c (n : ℕ) : ℝ≥0 → (X → ℝ) → X → ℝ := fun t => b (min t n)
  have hc (n : ℕ) : IsDissipativeDrift (c n) := by
    have hlip (t : ℝ≥0) (φ ψ : X → ℝ) : ‖c n t φ - c n t ψ‖ ≤ L n * ‖φ - ψ‖ := hL n _ ⟨le_min t.2 (Nat.cast_nonneg n), min_le_right _ _⟩ φ ψ
    refine ⟨?_, fun T r => ⟨L n, fun t _ φ ψ _ _ => hlip t φ ψ⟩, 1, Fintype.card X * L n, Matrix.PosDef.one, fun t φ ψ => ?_⟩
    · exact hb.comp (((NNReal.continuous_coe.comp continuous_fst).min continuous_const).prodMk continuous_snd)
    · rw [Matrix.one_mulVec, Matrix.one_mulVec]
      have h1 (x : X) : (φ - ψ) x * (c n t φ - c n t ψ) x ≤ L n * ((φ - ψ) ⬝ᵥ (φ - ψ)) := by
        obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun z => ‖(φ - ψ) z‖) ⟨x, Finset.mem_univ x⟩
        have hn : ‖φ - ψ‖ ≤ ‖(φ - ψ) z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => hz y (Finset.mem_univ y)
        calc _ ≤ ‖(φ - ψ) x‖ * ‖(c n t φ - c n t ψ) x‖ := by rw [← norm_mul]; exact le_abs_self _
          _ ≤ ‖(φ - ψ) z‖ * (L n * ‖(φ - ψ) z‖) :=
              mul_le_mul (hz x (Finset.mem_univ x)) ((norm_le_pi_norm _ x).trans ((hlip t φ ψ).trans (mul_le_mul_of_nonneg_left hn (hL0 n)))) (norm_nonneg _) (norm_nonneg _)
          _ = L n * ((φ - ψ) z * (φ - ψ) z) := by rw [Real.norm_eq_abs, ← abs_mul_abs_self ((φ - ψ) z)]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun z => (φ - ψ) z * (φ - ψ) z) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ z)) (hL0 n)
      refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  choose u hu using fun n => (forcedEquationExistsUnique X (c n) (hc n) (fun t => f t) (hf.comp NNReal.continuous_coe) k).exists
  let v (n : ℕ) (t : ℝ) : X → ℝ := u n t.toNNReal
  have hv (n : ℕ) : Continuous (v n) := (hu n).2.continuous.comp continuous_real_toNNReal
  have ev (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) n, ∀ x, v n t x = k x + (∫ s in (0 : ℝ)..t, b s (v n s) x) + f t x := by
    intro t ht x
    have h := (hu n).2.integral_eq t.toNNReal x
    rw [(hu n).1, Real.coe_toNNReal _ ht.1, NNReal.coe_zero, hf0, Pi.zero_apply, sub_zero] at h
    refine h.trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [c, v, Real.coe_toNNReal _ hs.1, min_eq_left (hs.2.trans ht.2)]
  have huniq {n m : ℕ} (hnm : n ≤ m) : ∀ t ∈ Icc (0 : ℝ) n, v n t = v m t := by
    have h : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    exact unique_on hb (hL n) (hv n).continuousOn (hv m).continuousOn (ev n) fun t ht => ev m t ⟨ht.1, ht.2.trans h⟩
  let w (t : ℝ) : X → ℝ := v (⌈t⌉₊ + 1) t
  have hw (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) n, w t = v n t := by
    intro t ht
    have h1 : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := ⟨ht.1, (Nat.le_ceil t).trans (by push_cast; linarith)⟩
    rcases le_total (⌈t⌉₊ + 1) n with h | h
    · exact huniq h t h1
    · exact (huniq h t ht).symm
  refine ⟨w, fun t ht => ?_, fun t ht x => ?_⟩
  · have h1 : t < (⌈t⌉₊ + 1 : ℕ) := (Nat.le_ceil t).trans_lt (by push_cast; linarith)
    refine ((hv (⌈t⌉₊ + 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with s hs hs' using hw _ s ⟨hs, le_of_lt hs'⟩
  · have h1 : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := ⟨ht, (Nat.le_ceil t).trans (by push_cast; linarith)⟩
    refine (ev _ t h1 x).trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [hw _ s ⟨hs.1, hs.2.trans h1.2⟩]

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem log_nonneg {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr.1).2 hr.2)

theorem length_log {r : ℝ} (hr : r ∈ Ioc 0 R) : R * Real.exp (-Real.log (R / r)) = r := by
  have hR := hr.1.trans_le hr.2
  rw [Real.exp_neg, Real.exp_log (div_pos hR hr.1), inv_div, mul_div_cancel₀ _ hR.ne']

theorem length_mem (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) : R * Real.exp (-t) ∈ Ioc 0 R :=
  ⟨mul_pos hR (Real.exp_pos _), mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))⟩

theorem log_length (hR : 0 < R) (t : ℝ) : Real.log (R / (R * Real.exp (-t))) = t := by
  rw [div_mul_eq_div_div, div_self hR.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- **The equation of the chain in the time `t = log(R/r)`.** -/
theorem isChainPath_iff (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {w : TorusSite N → ℝ≥0 → ℝ} {k : TorusField N} {U : ℝ → TorusField N} :
    IsChainPath N ε g lam R w k U ↔ ContinuousOn U (Ioc 0 R) ∧ ∀ t, 0 ≤ t → ∀ x, U (R * Real.exp (-t)) x =
      k x + (∫ s in (0 : ℝ)..t, chainDrift N ε g lam (R * Real.exp (-s)) (U (R * Real.exp (-s))) x) + smoothStochasticIntegral (chainNoiseMatrix N ε R) w t x := by
  have hint (hU : ContinuousOn U (Ioc 0 R)) {r : ℝ} (hr : r ∈ Ioc 0 R) (x : TorusSite N) :
      ∫ u in r..R, chainDrift N ε g lam u (U u) x / u = ∫ s in (0 : ℝ)..Real.log (R / r), chainDrift N ε g lam (R * Real.exp (-s)) (U (R * Real.exp (-s))) x := by
    refine integral_changeTime hr.1 hr.2 (f := fun u => chainDrift N ε g lam u (U u) x) ?_
    have h1 : ContinuousOn (fun u => (Real.log (R / u), U u)) (Icc r R) := by
      refine ContinuousOn.prodMk (ContinuousOn.log (continuousOn_const.div continuousOn_id fun u hu => (hr.1.trans_le hu.1).ne') fun u hu => ?_)
        (hU.mono fun u hu => ⟨hr.1.trans_le hu.1, hu.2⟩)
      exact (div_pos hR (hr.1.trans_le hu.1)).ne'
    refine ((continuous_apply x).comp_continuousOn ((continuous_drift hε hε1 hg hR).comp_continuousOn h1)).congr fun u hu => ?_
    simp only [Function.comp_apply, length_log ⟨hr.1.trans_le hu.1, hu.2⟩]
  constructor
  · rintro ⟨h1, h2⟩
    have hU : ContinuousOn U (Ioc 0 R) := continuousOn_pi.2 h1
    refine ⟨hU, fun t ht x => ?_⟩
    rw [h2 _ (length_mem hR ht) x, hint hU (length_mem hR ht), log_length hR]
  · rintro ⟨hU, h2⟩
    refine ⟨continuousOn_pi.1 hU, fun r hr x => ?_⟩
    have h := h2 _ (log_nonneg hr) x
    rwa [length_log hr, ← hint hU hr] at h

end ChainEquation

open ChainEquation

/-- **Lemma 9.7(iii), uniqueness of the solution** (`Phi44Eps.ObservationChain.partUnique.Stmt`). -/
theorem observationChainUnique : Phi44Eps.ObservationChain.partUnique.Stmt := by
  intro N _ ε g lam R hε hε1 hg hR w hw k
  let b : ℝ → TorusField N → TorusField N := fun t k => chainDrift N ε g lam (R * Real.exp (-t)) k
  let f : ℝ → TorusField N := smoothStochasticIntegral (chainNoiseMatrix N ε R) w
  have hb : Continuous (Function.uncurry b) := continuous_drift hε hε1 hg hR
  have hf : Continuous f := continuous_pi fun x => continuous_smoothStochasticIntegral (contDiff_noise hε hε1 hR) hw x
  have hf0 : f 0 = 0 := by
    funext x
    simp [f, smoothStochasticIntegral]
  obtain ⟨u, hu, eu⟩ := exists_solution hb (exists_lipschitz_drift hε hε1 hg hR) k hf hf0
  have hlog : ContinuousOn (fun r => Real.log (R / r)) (Ioc 0 R) :=
    ContinuousOn.log (continuousOn_const.div continuousOn_id fun r hr => hr.1.ne') fun r hr => (div_pos hR hr.1).ne'
  refine ⟨fun r => u (Real.log (R / r)), (isChainPath_iff hε hε1 hg hR).2 ⟨hu.comp hlog fun r hr => log_nonneg hr, fun t ht x => ?_⟩, fun U' hU' r hr => ?_⟩
  · simp only [log_length hR]
    exact eu t ht x
  · obtain ⟨h1, h2⟩ := (isChainPath_iff hε hε1 hg hR).1 hU'
    obtain ⟨L, -, hL⟩ := exists_lipschitz_drift (N := N) hε hε1 hg hR (Real.log (R / r))
    have h3 := unique_on (u := fun t => U' (R * Real.exp (-t))) hb hL (h1.comp (continuous_length R).continuousOn fun t ht => length_mem hR ht.1) (hu.mono fun t ht => ht.1)
      (fun t ht x => h2 t ht.1 x) (fun t ht x => eu t ht.1 x) _ ⟨log_nonneg hr, le_rfl⟩
    simpa only [length_log hr] using h3

end Phi44Eps.Proofs
