module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Proofs.S1112.Innovation.Kernel
public import Phi44Eps.Proofs.S1112.Innovation.MeanMeasurable
import Phi44Eps.Proofs.S1112.Innovation.Series
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S9.LatticeChain.Field
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.LatticeChain.Main
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.CondVar

/-!
# The field, the observations and their conditional means at one length

Paper `paper/phi44eps.tex`, lines 3922–3934. Let the field and the observations belong to the base `(∞, 0)` on `ℤ³`, at a mass `λ ≥ λ_c`. The second moments of the field are bounded
uniformly in the site. By Lemma 9.7(i) `m_u(h_u) = E[φ | (h_v)_{v ≥ u}]` (`mean_ae`), so the residual `φ - m_u(h_u)` has bounded second moments, and its average
`K_u (φ - m_u(h_u))` has a vanishing conditional mean (`average_residual`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

open Phi44Eps.Proofs.LatticeChain

variable {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field} {u : ℝ}

/-- The noise `ζ_u = h_u - D_u φ` of e.obs. -/
noncomputable abbrev chainNoise (ε : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) : ℝ → Ω → Field :=
  obsNoise (fun r x y => windowKernel ε r ⊤ (x - y)) (fun _ => 0) φ H

omit m in
theorem chainNoise_eq (u : ℝ) (ω : Ω) (x : Site) : chainNoise ε φ H u ω x = H u ω x - ∑' y, cutKernel ε u (x - y) * φ ω y := by
  simp [chainNoise, obsNoise, windowKernel_top]

theorem measurable_obs (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u) : Measurable (H u) := ch.measurable_obs u (mem_chainLengths_top.2 hu)

/-- The σ-algebra of the observations at the lengths at least `u`. -/
abbrev obsAlgebra (H : ℝ → Ω → Field) (u : ℝ) : MeasurableSpace Ω := obsSigma H (coarseLengths u ⊤)

theorem obsAlgebra_le (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u) : obsAlgebra H u ≤ m :=
  Measurable.comap_le (Measurable.of_eval fun v => measurable_obs ch (hu.trans_le v.2.1))

/-! ### The moments of the field -/

/-- The second moment of a spin. -/
noncomputable abbrev spinMass (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) : ℝ := twoPoint (latticeLaw ε g lam 0 0) 0

theorem memLp_field (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (y : Site) :
    MemLp (fun ω => φ ω y) 2 P ∧ ∫ ω, φ ω y ^ 2 ∂P = spinMass ε g lam := by
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := by simpa [cutKernelTop] using isInteractionKernel_free hε lam
  have hE : HasExpMoments (latticeLaw ε g lam 0 0) := (freeStateLimit g (-lam) _ hgb hJ).2.1
  have hl : P.map φ = latticeLaw ε g lam 0 0 := ch.field_law.trans (cutLawTop_top ε g lam 0)
  constructor
  · have h1 : MemLp (fun f : Field => f y) 2 (P.map φ) := hl ▸ (GrowingSource.isLocal_apply y).memLp hE
    exact (memLp_map_measure_iff (measurable_pi_apply y).aestronglyMeasurable ch.measurable_field.aemeasurable).1 h1
  · have h1 := integral_map (μ := P) (f := fun f : Field => f y ^ 2) ch.measurable_field.aemeasurable ((measurable_pi_apply y).pow_const 2).aestronglyMeasurable
    rw [← h1, hl]
    have h2 := Sources.pairMoment_freeState_eq hgb hJ y y
    rw [sub_self] at h2
    refine Eq.trans ?_ h2
    exact integral_congr_ae (.of_forall fun f => sq (f y))

theorem lintegral_field_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (y : Site) :
    ∫⁻ ω, ‖φ ω y‖ₑ ∂P ≤ ENNReal.ofReal (1 + spinMass ε g lam) := by
  have hP := ch.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := memLp_field hε hgb ch y
  have h3 := h1.integrable_sq
  rw [← h2]
  calc ∫⁻ ω, ‖φ ω y‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (1 + φ ω y ^ 2) ∂P := lintegral_mono fun ω => by
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (|φ ω y| - 1), sq_abs (φ ω y), abs_nonneg (φ ω y)]
    _ = _ := by
        have h4 : Integrable (fun ω => 1 + φ ω y ^ 2) P := (integrable_const 1).add h3
        rw [← ofReal_integral_eq_lintegral_ofReal h4 (.of_forall fun ω => by positivity), integral_add (integrable_const 1) h3, integral_const, probReal_univ, one_smul]

/-! ### The conditional means -/

/-- `m_u(h_u) = E[φ | (h_v)_{v ≥ u}]` (line 3929). -/
theorem mean_ae (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u) (y : Site) :
    (fun ω => meanAt ε g lam y (u, H u ω)) =ᵐ[P] P[fun ω => φ ω y | obsAlgebra H u] := by
  have hP := ch.isProbabilityMeasure
  have h1 := (latticeObservationChain ε g lam hε.1 hε.2 hgb hlam Ω P φ H ch u hu).1.field (fun f => f y) (measurable_pi_apply y)
    ((memLp_field hε hgb ch y).1.integrable one_le_two)
  filter_upwards [h1, ae_obs_mem hε hgb ch hu] with ω h2 h3
  rw [h2, meanAt_eq hu h3]
  rfl

theorem measurable_mean (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u)
    (y : Site) : Measurable fun ω => meanAt ε g lam y (u, H u ω) :=
  (measurable_meanAt hε hgb hlam y).comp (measurable_const.prodMk (measurable_obs ch hu))

theorem lintegral_mean_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u)
    (y : Site) : ∫⁻ ω, ‖meanAt ε g lam y (u, H u ω)‖ₑ ∂P ≤ ENNReal.ofReal (1 + spinMass ε g lam) := by
  refine le_trans ?_ (lintegral_field_le hε hgb ch y)
  have h1 : AEStronglyMeasurable (fun ω => φ ω y) P := (memLp_field hε hgb ch y).1.aestronglyMeasurable
  have h2 := (measurable_mean hε hgb hlam ch hu y).aestronglyMeasurable (μ := P)
  rw [← eLpNorm_one_eq_lintegral_enorm h1, ← eLpNorm_one_eq_lintegral_enorm h2, eLpNorm_congr_ae (mean_ae hε hgb hlam ch hu y)]
  exact eLpNorm_condExp_le_eLpNorm _ le_rfl

/-- `φ(y) - m_u(h_u)(y)`. -/
@[expose] noncomputable def residual (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (φ : Ω → Field) (H : ℝ → Ω → Field) (u : ℝ) (y : Site) (ω : Ω) : ℝ := φ ω y - meanAt ε g lam y (u, H u ω)

theorem measurable_residual (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    (hu : 0 < u) (y : Site) : Measurable (residual ε g lam φ H u y) :=
  ((measurable_pi_apply y).comp ch.measurable_field).sub (measurable_mean hε hgb hlam ch hu y)

private theorem residual_ae (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    (hu : 0 < u) (y : Site) : residual ε g lam φ H u y =ᵐ[P] (fun ω => φ ω y) - P[fun ω => φ ω y | obsAlgebra H u] :=
  (mean_ae hε hgb hlam ch hu y).mono fun ω hω => congrArg (φ ω y - ·) hω

private theorem residual_moment (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    (hu : 0 < u) (y : Site) : MemLp (residual ε g lam φ H u y) 2 P ∧ ∫ ω, residual ε g lam φ H u y ω ^ 2 ∂P ≤ spinMass ε g lam := by
  have hP := ch.isProbabilityMeasure
  have hle := obsAlgebra_le ch hu
  have h1 := residual_ae hε hgb hlam ch hu y
  obtain ⟨h2, h2'⟩ := memLp_field hε hgb ch y
  have h3 := h2.sub (h2.condExp (m := obsAlgebra H u) one_le_two)
  refine ⟨h3.ae_eq h1.symm, ?_⟩
  have h4 := integral_condVar_add_variance_condExp hle h2
  have h5 : ∫ ω, residual ε g lam φ H u y ω ^ 2 ∂P = ∫ ω, (Var[fun ω => φ ω y; P | obsAlgebra H u]) ω ∂P := by
    rw [condVar, integral_condExp hle]
    refine integral_congr_ae ?_
    filter_upwards [h1] with ω h6
    rw [h6]
    rfl
  have h6 := variance_nonneg (P[fun ω => φ ω y | obsAlgebra H u]) P
  have h7 := variance_le_expectation_sq (μ := P) h2.aestronglyMeasurable
  have h9 : ∫ ω, ((fun ω => φ ω y) ^ 2) ω ∂P = ∫ ω, φ ω y ^ 2 ∂P := rfl
  linarith

private theorem residual_condExp (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P)
    (hu : 0 < u) (y : Site) : P[residual ε g lam φ H u y | obsAlgebra H u] =ᵐ[P] 0 := by
  have hP := ch.isProbabilityMeasure
  have hle := obsAlgebra_le ch hu
  refine (condExp_congr_ae (residual_ae hε hgb hlam ch hu y)).trans ((condExp_sub ((memLp_field hε hgb ch y).1.integrable one_le_two) integrable_condExp _).trans ?_)
  filter_upwards [condExp_condExp_of_le (μ := P) (f := fun ω => φ ω y) le_rfl hle] with ω h4
  rw [Pi.sub_apply, h4, sub_self, Pi.zero_apply]

/-- **The average `K_u(φ - m_u(h_u))`**: its second moment is bounded, and its conditional mean vanishes (line 3932). -/
theorem average_residual (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u)
    (x : Site) :
    MemLp (fun ω => ∑' y, smoothingKernel u (x - y) * residual ε g lam φ H u y ω) 2 P ∧
      ∫ ω, (∑' y, smoothingKernel u (x - y) * residual ε g lam φ H u y ω) ^ 2 ∂P ≤ spinMass ε g lam ∧
      P[fun ω => ∑' y, smoothingKernel u (x - y) * residual ε g lam φ H u y ω | obsAlgebra H u] =ᵐ[P] 0 := by
  have hP := ch.isProbabilityMeasure
  have h1 := measurable_residual hε hgb hlam ch hu
  have h2 := residual_moment hε hgb hlam ch hu
  have hK (y : Site) := smoothingKernel_nonneg u (x - y)
  have h3 := memLp_average hK (hasSum_smoothingKernel u x) h1 (fun y => (h2 y).1) fun y => (h2 y).2
  exact ⟨h3.2.1, h3.2.2, condExp_average hK (hasSum_smoothingKernel u x) h1 (fun y => (h2 y).1) (fun y => (h2 y).2) (obsAlgebra_le ch hu) (residual_condExp hε hgb hlam ch hu)⟩

/-- The mean of the sum of the absolute values in `K_u φ` and in `K_u m_u(h_u)`. -/
theorem lintegral_smooth_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) (hu : 0 < u)
    (x : Site) :
    ∫⁻ ω, ∑' y, ‖smoothingKernel u (x - y) * φ ω y‖ₑ ∂P ≤ ENNReal.ofReal (1 + spinMass ε g lam) ∧
      ∫⁻ ω, ∑' y, ‖smoothingKernel u (x - y) * meanAt ε g lam y (u, H u ω)‖ₑ ∂P ≤ ENNReal.ofReal (1 + spinMass ε g lam) :=
  ⟨lintegral_average_le (f := fun y ω => φ ω y) (fun y => smoothingKernel_nonneg u (x - y)) (hasSum_smoothingKernel u x)
      (fun y => (measurable_pi_apply y).comp ch.measurable_field) (lintegral_field_le hε hgb ch),
    lintegral_average_le (f := fun y ω => meanAt ε g lam y (u, H u ω)) (fun y => smoothingKernel_nonneg u (x - y)) (hasSum_smoothingKernel u x)
      (measurable_mean hε hgb hlam ch hu) (lintegral_mean_le hε hgb hlam ch hu)⟩

end Phi44Eps.Proofs.ObsInnovation
