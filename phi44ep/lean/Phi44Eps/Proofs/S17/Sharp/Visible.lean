module

public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Terms
import Phi44Eps.Proofs.S16.Noise.Estimate
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Joint

/-!
# The visible gradient and the visible flux

Paper `paper/phi44eps.tex`, lines 6977–6983 and 7236: for `b ≥ 0` the mean `E_{R,h}[∇U_b | h_s]` is nonnegative, and `E_{R,h}[J_b | h_s] = Σ_R E_{R,h}[∇U_b | h_s]` (`ae_condFlux`). By e.obs.pair the mean of `⟨v, J_b⟩` is
`κ Γ_κ^{R,h}(v,b)` (`integral_condFlux`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {M : ObsModel} {R s κ : ℝ} {h b : M.Fld}

theorem measurable_flux (R : ℝ≥0∞) (h : M.Fld) (κ : ℝ) (b : M.Fld) : Measurable (M.flux R h κ b) := by
  have h1 := TwoScale.measurable_slowGrad R h κ b
  exact Measurable.of_eval fun x => Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp h1).const_mul _

theorem measurable_condSlow (hM : M.IsAdmissible) (hs : 0 < s) : Measurable (M.condGrad s (M.slowGrad (.ofReal R) h κ b)) :=
  NoiseLayer.measurable_condGrad hM hs (TwoScale.measurable_slowGrad (.ofReal R) h κ b)

theorem measurable_condFlux (hM : M.IsAdmissible) (hs : 0 < s) : Measurable (M.condGrad s (M.flux (.ofReal R) h κ b)) :=
  NoiseLayer.measurable_condGrad hM hs (measurable_flux (.ofReal R) h κ b)

section

variable (hM : M.IsAdmissible) (hR : 4 * M.s₀ ≤ R) (hκ : 0 < κ)

include hM hR hκ

theorem memLp_slowGrad (x : TorusSite M.N) : MemLp (fun η => M.slowGrad (.ofReal R) h κ b η x) 2 (M.etaLaw (.ofReal R) h) :=
  TwoScale.memLp_gradient hM (ObsForm.slow_hasGradient hM (FastPart.isLongBase hM hR h).base hκ b) x

theorem memLp_flux (x : TorusSite M.N) : MemLp (fun η => M.flux (.ofReal R) h κ b η x) 2 (M.etaLaw (.ofReal R) h) :=
  memLp_finsetSum _ fun y _ => (memLp_slowGrad hM hR hκ y).const_mul _

/-- `E[⟨v, E[J_b | h_s]⟩] = κ Γ_κ^{R,h}(v,b)` (e.obs.pair, line 6166). -/
theorem integral_condFlux (hs : M.s₀ ≤ s) (hsR : s ≤ R) (v : M.Fld) : ∫ k, v ⬝ᵥ M.condGrad s (M.flux (.ofReal R) h κ b) k ∂M.obsLaw s (.ofReal R) h = κ * M.response (.ofReal R) h κ v b := by
  have hB := (FastPart.isLongBase hM hR h).base
  rw [((slowPartForm M hM (.ofReal R) h hB κ hκ b).2.2.2.1 v).2]
  have h1 (x : TorusSite M.N) := integral_condMean hM hB.chain hs (ENNReal.ofReal_le_ofReal hsR) (memLp_flux (h := h) (b := b) hM hR hκ x)
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw hM s (.ofReal R) h
  have hE : IsProbabilityMeasure (M.etaLaw (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM _ _ h
  have h2 (x : TorusSite M.N) := (memLp_condMean hM hB.chain hs (ENNReal.ofReal_le_ofReal hsR) (memLp_flux (h := h) (b := b) hM hR hκ x)).integrable one_le_two
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => ((memLp_flux (h := h) (b := b) hM hR hκ x).integrable one_le_two).const_mul _]
  refine (integral_finsetSum _ fun x _ => (h2 x).const_mul _).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [integral_const_mul, integral_const_mul, (h1 x).2]

/-- **The visible gradient is nonnegative, and `Σ_R` maps it to the visible flux** (line 6979). -/
theorem ae_condFlux (hs : M.s₀ < s) (hsR : s ≤ R) (hb : 0 ≤ b) : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h,
    0 ≤ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k ∧ M.condGrad s (M.flux (.ofReal R) h κ b) k = M.mobility (.ofReal R) *ᵥ M.condGrad s (M.slowGrad (.ofReal R) h κ b) k := by
  have hL := FastPart.isLongBase hM hR h
  have h1 (x : TorusSite M.N) := (integral_condMean hM hL.base.chain hs.le (ENNReal.ofReal_le_ofReal hsR) (memLp_slowGrad (h := h) (b := b) hM hR hκ x)).1
  filter_upwards [ae_all_iff.2 h1] with k hk
  have hE : IsProbabilityMeasure (M.etaLaw (.ofReal s) k) := NoiseLayer.isProbabilityMeasure_obsLaw hM _ _ k
  have h2 : ∀ᵐ η ∂M.etaLaw (.ofReal s) k, 0 ≤ M.slowGrad (.ofReal R) h κ b η ∧ 0 ≤ M.flux (.ofReal R) h κ b η := (ObsResponse.etaLaw_ac hM (ObsResponse.isBase_ofReal hM hs k) hL.base).ae_le (((obsOrderSigns M hM _ h hL κ hκ).1 b hb).2.1)
  refine ⟨fun x => integral_nonneg_of_ae (h2.mono fun η hη => hη.1 x), funext fun x => ?_⟩
  exact (integral_finsetSum _ fun y _ => ((hk y).integrable one_le_two).const_mul _).trans (Finset.sum_congr rfl fun y _ => integral_const_mul _ _)

end

end Phi44Eps.Proofs.Sharp
