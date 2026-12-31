module

public import Phi44.Proofs.S8b.Subgauss.Marginal
public import Phi44.Proofs.S8b.Subgauss.NormStep
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7b.Split.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The contracting recursion for the level moments in paper lines 2498–2502. -/

open Filter MeasureTheory
open scoped ENNReal Matrix ContDiff Topology

namespace Phi44.Proofs.Subgauss

/-- The exponentially decaying coarse weights have sum at most one half for large block size. -/
public theorem coarse_weights {C c ζ : ℝ} (hC : 0 < C) (hc : 0 < c) (hζ : 0 < ζ) :
    ∀ᶠ b : ℕ in atTop, ∀ [NeZero b], ∀ (N : ℕ) [NeZero N], ∀ x : TorusSite (b * N),
      ∑ y, C * (b : ℝ) ^ (-ζ) * Real.exp (-c * torusDist x (scaleSite b y) / b) ≤ 1 / 2 := by
  obtain ⟨A, hA, hrow⟩ := Split.coarse_weight_upper hc
  have ht := (tendsto_rpow_neg_atTop hζ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < (1 / 2) / (C * A) by positivity))
  filter_upwards [he] with b hb
  intro _ N _ x
  have hsmall : (b : ℝ) ^ (-ζ) * (C * A) ≤ 1 / 2 :=
    (le_div_iff₀ (mul_pos hC hA)).mp (Set.mem_Iio.mp hb).le
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hrow b N x) (by positivity)).trans (by
    linarith only [hsmall, show C * (b : ℝ) ^ (-ζ) * A = (b : ℝ) ^ (-ζ) * (C * A) by ring])

/-- Even differentiable energies have zero differential at the origin. -/
public theorem even_fderiv_zero {X : Type*} [Fintype X] {H : (X → ℝ) → ℝ}
    (hd : DifferentiableAt ℝ H 0) (he : ∀ z, H (-z) = H z) :
    fderiv ℝ H 0 = 0 := by
  have hd' : HasFDerivAt H (fderiv ℝ H 0) ((-id : (X → ℝ) → (X → ℝ)) 0) := by
    simpa only [Pi.neg_apply, id_eq, neg_zero] using hd.hasFDerivAt
  have hn := hd'.comp 0 (hasFDerivAt_id (0 : X → ℝ)).neg
  have hEq : H ∘ (-id : (X → ℝ) → (X → ℝ)) = H := funext he
  rw [hEq] at hn
  have heq := hn.fderiv
  ext v
  have hv := congrArg (fun A : (X → ℝ) →L[ℝ] ℝ => A v) heq
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, zero_apply] at hv ⊢
  linarith only [hv]

/-- Transport the law with its energy when the fine side is read as a block multiple. -/
public theorem gibbs_transport {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ) :
    (gibbsLaw H).map (fun ψ => ψ ∘ siteCast e.symm) = gibbsLaw (transportEnergy e H) := by
  subst N'
  have he : (fun ψ : TorusField N => ψ ∘ siteCast (rfl : N = N).symm) = id := by
    funext x i
    rfl
  rw [he, Measure.map_id, show transportEnergy (rfl : N = N) H = H by rfl]

/-- The coarser law disintegrates the preceding level using the block posterior. -/
public theorem level_bind (hChain : LevelLawChain.Stmt) (hPost : ObservationPosterior.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    {j : ℕ} (hj : j + 1 ≤ M)
    (hV : Measurable (stepEnergy b Q M mass g j))
    [IsProbabilityMeasure (gibbsLaw (stepEnergy b Q M mass g j))] :
    (levelLaw b Q M mass g (j + 1)).bind (conditionalLaw b (stepEnergy b Q M mass g j)) =
      gibbsLaw (stepEnergy b Q M mass g j) := by
  rw [(hChain b Q M mass g hg).2.2.2.2 j hj, levelLaw, gibbs_transport (levelSide_succ Q b M j hj),
    ← stepEnergy_eq b Q M mass g j hj]
  exact conditional_bind hPost hV

/-- Read a fine-site moment on the native side from the same moment on the block side. -/
public theorem norm_transport {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ) (s : ℝ)
    (x : TorusSite N) :
    eLpNorm' (fun z => z x) s (gibbsLaw H) =
      eLpNorm' (fun z => z (siteCast e x)) s (gibbsLaw (transportEnergy e H)) := by
  subst N'
  rfl

/-- Centered conditional bounds and the coarse moments give the fine moment. -/
public theorem fine_bound {b N : ℕ} [NeZero b] [NeZero N] {V : TorusField (b * N) → ℝ}
    (hV : Measurable V) {ν : Measure (TorusField N)} [IsProbabilityMeasure ν]
    {s C B : ℝ} (hs : 2 ≤ s) (hC : 0 < C) (hB : 0 ≤ B)
    (x : TorusSite (b * N)) {w : TorusSite N → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hprob : ∀ p, IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ p t, Integrable (fun φ => Real.exp (t * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V p)))
      (conditionalLaw b V p) ∧
      (∫ φ, Real.exp (t * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V p)) ∂conditionalLaw b V p) ≤
        Real.exp (C * t ^ 2))
    (hMean : ∀ p, |∫ φ, φ x ∂conditionalLaw b V p| ≤ 1 + ∑ y, w y * |p y|)
    (hCoarse : ∀ y, eLpNorm' (fun p => p y) s ν ≤ ENNReal.ofReal B) :
    eLpNorm' (fun φ => φ x) s (ν.bind (conditionalLaw b V)) ≤
      ENNReal.ofReal (2 * Real.sqrt (C * s) + 1 + (∑ y, w y) * B) := by
  have hs₀ : 0 < s := by linarith
  have hlocal (p : TorusField N) : eLpNorm' (fun φ => φ x) s (conditionalLaw b V p) ≤
      ‖2 * Real.sqrt (C * s) + 1 + ∑ y, w y * |p y|‖ₑ := by
    let := hprob p
    have hh := moment_of_exp ((measurable_pi_apply x).sub measurable_const) hC hs
      (fun t => (hExp p t).1) (fun t => (hExp p t).2.trans (by linarith [Real.exp_nonneg (C * t ^ 2)]))
    rw [add_assoc]
    exact norm_uncenter (measurable_pi_apply x) (by linarith) (by positivity) (hMean p) hh
  exact (norm_bind (conditional_measurable hV) (measurable_pi_apply x) hs₀ hlocal).trans
    (norm_weighted (fun y => measurable_pi_apply y) hw (by linarith) (by positivity) hB hCoarse)

end Phi44.Proofs.Subgauss
