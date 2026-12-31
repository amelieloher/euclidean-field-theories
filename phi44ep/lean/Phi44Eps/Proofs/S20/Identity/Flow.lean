module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Phi44Eps.Proofs.S9.ChainEquation.Time
import Phi44Eps.Proofs.S9.ChainEquation.Unique

/-!
# The solution of the chain is Lipschitz in its initial value

Paper `paper/phi44eps.tex`, lines 2972 and 8901. Two solutions of the equation of the chain with the same path of the Brownian motion have the same forcing, and the drift is Lipschitz in the field. By Grönwall's lemma their distance is at
most `Λ` times the distance of the initial values, with one number `Λ` for all lengths `r ∈ [r₁,R]` and all paths (`exists_lipschitz_flow`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.LowerIdentity

open ChainEquation

/-- Two solutions with the same Lipschitz drift and the same forcing. -/
private theorem norm_sub_le_of_initial {X : Type} [Fintype X] {T L : ℝ} {b : ℝ → (X → ℝ) → X → ℝ} (hb : Continuous (Function.uncurry b))
    (hL : ∀ t ∈ Icc 0 T, ∀ k k', ‖b t k - b t k'‖ ≤ L * ‖k - k'‖) {k k' : X → ℝ} {f u v : ℝ → X → ℝ} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (eu : ∀ t ∈ Icc 0 T, ∀ x, u t x = k x + (∫ s in (0 : ℝ)..t, b s (u s) x) + f t x)
    (ev : ∀ t ∈ Icc 0 T, ∀ x, v t x = k' x + (∫ s in (0 : ℝ)..t, b s (v s) x) + f t x) : ∀ t ∈ Icc 0 T, ‖u t - v t‖ ≤ ‖k - k'‖ * Real.exp (L * t) := by
  have hcb {w : ℝ → X → ℝ} (hw : ContinuousOn w (Icc 0 T)) (x : X) : ContinuousOn (fun s => b s (w s) x) (Icc 0 T) :=
    (continuous_apply x).comp_continuousOn (hb.comp_continuousOn (continuousOn_id.prodMk hw))
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => u s - v s) (b t (u t) - b t (v t)) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun x => ?_
    refine (((Forced.hasDerivWithinAt_integral (hcb hu x) ht).sub (Forced.hasDerivWithinAt_integral (hcb hv x) ht)).const_add (k x - k' x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Icc_mem_nhdsGE ht.2] with r hr
      simp only [Pi.sub_apply]
      rw [eu r ⟨ht.1.trans hr.1, hr.2⟩ x, ev r ⟨ht.1.trans hr.1, hr.2⟩ x]
      ring
    · simp only [Pi.sub_apply]
      rw [eu t ⟨ht.1, ht.2.le⟩ x, ev t ⟨ht.1, ht.2.le⟩ x]
      ring
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (hu.sub hv) hd (δ := ‖k - k'‖) (K := L) (ε := 0) (by
      have : u 0 - v 0 = k - k' := funext fun x => by rw [Pi.sub_apply, eu 0 h0 x, ev 0 h0 x]; simp
      exact this ▸ le_rfl) (fun s hs => by simpa using hL s ⟨hs.1, hs.2.le⟩ (u s) (v s)) t ht
  rwa [gronwallBound_ε0, sub_zero] at h

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- **The solution is Lipschitz in the initial value**, uniformly in the path and in the length `r ∈ [r₁,R]`. -/
theorem exists_lipschitz_flow (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 R) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (w : TorusSite N → ℝ≥0 → ℝ) (k k' : TorusField N) (U U' : ℝ → TorusField N), IsChainPath N ε g lam R w k U → IsChainPath N ε g lam R w k' U' →
      ∀ r ∈ Icc r₁ R, ‖U r - U' r‖ ≤ Λ * ‖k - k'‖ := by
  set T := Real.log (R / r₁) with hTdef
  have hT : 0 ≤ T := log_nonneg hr₁
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_drift (N := N) hε hε1 hg hR T
  refine ⟨Real.exp (L * T), (Real.exp_pos _).le, fun w k k' U U' hU hU' r hr => ?_⟩
  have hr0 : r ∈ Ioc 0 R := ⟨hr₁.1.trans_le hr.1, hr.2⟩
  obtain ⟨c1, e1⟩ := (isChainPath_iff hε hε1 hg hR).1 hU
  obtain ⟨c2, e2⟩ := (isChainPath_iff hε hε1 hg hR).1 hU'
  have hc {V : ℝ → TorusField N} (hV : ContinuousOn V (Ioc 0 R)) : ContinuousOn (fun t => V (R * Real.exp (-t))) (Icc 0 T) :=
    hV.comp (continuous_length R).continuousOn fun t ht => length_mem hR ht.1
  have ht : Real.log (R / r) ∈ Icc 0 T := ⟨log_nonneg hr0, Real.log_le_log (div_pos hR hr0.1) (div_le_div_of_nonneg_left hR.le hr₁.1 hr.1)⟩
  have h := norm_sub_le_of_initial (continuous_drift hε hε1 hg hR) hL (hc c1) (hc c2) (fun t ht x => e1 t ht.1 x) (fun t ht x => e2 t ht.1 x) _ ht
  simp only [length_log hr0] at h
  refine h.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL0)) (norm_nonneg _)

end Phi44Eps.Proofs.LowerIdentity
