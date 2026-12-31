module

public import Phi44Eps.Proofs.S20.Response.Inputs
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainEquation.Observed

/-!
# Laws, paths and moments for the chain with the base `(r_s, k)`

Paper `paper/phi44eps.tex`, lines 8794 and 8901. In the chain that belongs to `(r_s, k)` almost every path is continuous on the levels `≥ s` (`ae_continuousOn_path`), the observation `h_t` has the law `stepLaw s t k` (`map_path`), and the weights
satisfy e.lower.size (`moment20`, `moment40`). `mean_le_of_sq` is Jensen's inequality for the square.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseSquare

/-- Jensen's inequality for the square. -/
theorem mean_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {D : ℝ} (hD : 0 ≤ D)
    (hi : Integrable (fun ω => f ω ^ 2) P) (h : ∫ ω, f ω ^ 2 ∂P ≤ D ^ 2) : Integrable f P ∧ ∫ ω, f ω ∂P ≤ D := by
  have hm : AEStronglyMeasurable f P := by
    have h1 := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
    refine h1.congr (.of_forall fun ω => ?_)
    exact Real.sqrt_sq (hf ω)
  have hfi : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hi).mono' hm (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hf ω), Pi.add_apply]
    nlinarith [sq_nonneg (f ω - 1)]
  refine ⟨hfi, le_of_sq_le_sq (le_trans ?_ h) hD⟩
  set a := ∫ ω, f ω ∂P with ha
  have h1 : ∫ ω, (2 * a * f ω - a ^ 2) ∂P ≤ ∫ ω, f ω ^ 2 ∂P :=
    integral_mono ((hfi.const_mul _).sub (integrable_const _)) hi fun ω => by nlinarith [sq_nonneg (f ω - a)]
  rw [integral_sub (hfi.const_mul _) (integrable_const _), integral_const_mul, ← ha, integral_const, probReal_univ, one_smul] at h1
  linarith

variable {B : LowerBlock} {E : ℝ} {s : ℝ} {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

theorem isChainBase (h : Inputs B E) (s : ℝ) (k : B.Fld) : IsChainBase (ENNReal.ofReal (B.len s)) k :=
  ⟨ENNReal.ofReal_pos.2 (B.len_pos h.r_pos s), fun e => absurd e ENNReal.ofReal_ne_top⟩

theorem len_mem (h : Inputs B E) {t : ℝ} (hst : s ≤ t) : B.len t ∈ chainLengths (ENNReal.ofReal (B.len s)) :=
  ⟨B.len_pos h.r_pos t, ENNReal.ofReal_le_ofReal (LowerKernel.len_anti h.r_pos hst)⟩

/-- Almost every path is continuous. -/
theorem ae_continuousOn_path (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici s) := by
  have hl : Continuous B.len := continuous_iff_continuousAt.2 fun t => (LowerKernel.hasDerivAt_len B t).continuousAt
  have hw (x y : TorusSite B.N) : ContinuousOn (fun r => torusWindowMatrix B.N B.ε r (.ofReal (B.len s)) x y) (chainLengths (.ofReal (B.len s))) :=
    (Chain.continuousOn_window h.ε_pos.le h.ε_le x y).mono fun r hr => hr.1
  filter_upwards [hch.noise.continuous] with ω hω
  have h1 : ContinuousOn (fun r => H r ω) (chainLengths (.ofReal (B.len s))) := by
    refine continuousOn_pi.2 fun x => ?_
    refine (((continuousOn_const (c := k x)).add (continuousOn_finsetSum Finset.univ fun y _ => (hw x y).mul (continuousOn_const (c := φ ω y)))).add (hω x)).congr fun r _ => ?_
    have h2 := obs_eq (fun r => torusWindowMatrix B.N B.ε r (.ofReal (B.len s))) k φ H r ω x
    rw [tsum_fintype] at h2
    exact h2
  exact h1.comp hl.continuousOn fun t ht => len_mem h ht

/-- The law of `h_t` in the chain with the base `(r_s, k)`. -/
theorem map_path (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) {t : ℝ} (hst : s ≤ t) : Measurable (H (B.len t)) ∧ P.map (H (B.len t)) = B.stepLaw s t k :=
  ⟨hch.measurable_obs _ (len_mem h hst), Fluctuations.chain_map_obs h.ε_pos.le h.ε_le h.param (isChainBase h s k) hch (len_mem h hst)⟩

/-- Means of functions of `h_t`. -/
theorem mean_path (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) {t : ℝ} (hst : s ≤ t) {f : B.Fld → ℝ} (hf : Measurable f) :
    (Integrable f (B.stepLaw s t k) → Integrable (fun ω => f (B.path H ω t)) P) ∧ ∫ ω, f (B.path H ω t) ∂P = ∫ k', f k' ∂B.stepLaw s t k := by
  obtain ⟨hm, hl⟩ := map_path h hch hst
  rw [← hl, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact ⟨fun hi => (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).1 hi, rfl⟩

theorem one_le_rho (h : Inputs B E) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 1 ≤ B.ρ t k x := MovingWeights.one_le_rho h.r_pos t k x

theorem measurable_rho_path (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) {t : ℝ} (hst : s ≤ t) (x : TorusSite B.N) : Measurable fun ω => B.ρ t (B.path H ω t) x :=
  (MovingWeights.measurable_rho B t x).comp (map_path h hch hst).1

theorem moment20 (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.ρ t (B.path H ω t) x ^ 20) P ∧ ∫ ω, B.ρ t (B.path H ω t) x ^ 20 ∂P ≤ E * B.ρ s k x ^ 20 := by
  obtain ⟨h1, h2⟩ := h.size20 s t hs hst ht k x
  obtain ⟨h3, h4⟩ := mean_path h hch hst ((MovingWeights.measurable_rho B t x).pow_const 20)
  exact ⟨h3 h1, h4.trans_le h2⟩

theorem moment40 (h : Inputs B E) (hch : B.IsChainFrom s k φ H P) {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.ρ t (B.path H ω t) x ^ 40) P ∧ ∫ ω, B.ρ t (B.path H ω t) x ^ 40 ∂P ≤ E * B.ρ s k x ^ 40 := by
  obtain ⟨h1, h2⟩ := h.size40 s t hs hst ht k x
  obtain ⟨h3, h4⟩ := mean_path h hch hst ((MovingWeights.measurable_rho B t x).pow_const 40)
  exact ⟨h3 h1, h4.trans_le h2⟩

end Phi44Eps.Proofs.ResponseSquare
