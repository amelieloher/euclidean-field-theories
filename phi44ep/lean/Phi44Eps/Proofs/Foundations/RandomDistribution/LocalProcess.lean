module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The local process as a bounded linear map

The support-dependent second-moment bound of Proposition 11.2
(`paper/phi44eps.tex`, lines 3839–3844) gives an operator into L¹.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal BoundedContinuousFunction

namespace Phi44Eps.Proofs.RandomDistribution

/-- Bounded continuous functions vanishing outside a fixed closed ball. -/
@[expose] public def supported (a : ℝ) : Submodule ℝ (Space →ᵇ ℝ) where
  carrier := {f | ∀ x, a < ‖x‖ → f x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := by
    intro c f hf x hx
    change c * f x = 0
    rw [hf x hx, mul_zero]

public theorem supported_isCc {a : ℝ} (f : supported a) : IsCc (f.val : Space → ℝ) := by
  refine ⟨f.val.continuous, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) a) ?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (f.property x h)

/-- The process on a fixed support, regarded as a continuous linear map. -/
public theorem exists_process {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Φ : (Space → ℝ) → Ω → ℝ) (a C : ℝ)
    (hm : ∀ f, IsCc f → Measurable (Φ f))
    (hl : ∀ f q, IsCc f → IsCc q → ∀ c d : ℝ,
      Φ (fun x => c * f x + d * q x) =ᵐ[P] fun ω => c * Φ f ω + d * Φ q ω)
    (hC : ∀ (f : Space → ℝ) (b : ℝ), IsCc f →
      (∀ x, a < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ b) →
      Integrable (fun ω => Φ f ω ^ 2) P ∧ ∫ ω, Φ f ω ^ 2 ∂P ≤ C * b ^ 2) :
    ∃ L : supported a →L[ℝ] Lp ℝ 1 P, ∀ f, (L f : Ω → ℝ) =ᵐ[P] Φ f.val := by
  let F (f : supported a) : Ω → ℝ := Φ f.val
  have h2 (f : supported a) : MemLp (F f) 2 P := by
    refine (memLp_two_iff_integrable_sq
      (hm _ (supported_isCc f)).aestronglyMeasurable).2 ?_
    exact (hC _ ‖f‖ (supported_isCc f) f.property
      (fun x => f.val.norm_coe_le_norm x)).1
  have h1 (f : supported a) : MemLp (F f) 1 P := (h2 f).mono_exponent one_le_two
  let M : supported a →ₗ[ℝ] Lp ℝ 1 P :=
    { toFun := fun f => (h1 f).toLp (F f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(h1 (f + g)).coeFn_toLp, (h1 f).coeFn_toLp,
          (h1 g).coeFn_toLp, Lp.coeFn_add ((h1 f).toLp (F f)) ((h1 g).toLp (F g)),
          hl f.val g.val (supported_isCc f) (supported_isCc g) 1 1] with ω hfg hf hg hadd hlin
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        change Φ (fun x => f.val x + g.val x) ω = Φ f.val ω + Φ g.val ω
        simpa only [one_mul] using hlin
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(h1 (c • f)).coeFn_toLp, (h1 f).coeFn_toLp,
          Lp.coeFn_smul c ((h1 f).toLp (F f)),
          hl f.val 0 (supported_isCc f) (supported_isCc (0 : supported a)) c 0] with
          ω hcf hf hsmul hlin
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
        simpa [F, smul_eq_mul] using hlin }
  suffices hM : ∀ f, ‖M f‖ ≤ max 1 C * ‖f‖ by
    let L := LinearMap.mkContinuous (E := supported a) (F := Lp ℝ 1 P)
      (σ := RingHom.id ℝ) M (max 1 C) hM
    refine ⟨L, ?_⟩
    intro f
    change ((h1 f).toLp (F f) : Ω → ℝ) =ᵐ[P] F f
    exact (h1 f).coeFn_toLp
  intro f
  change ‖(h1 f).toLp (F f)‖ ≤ max 1 C * ‖f‖
  have hn : ‖(h1 f).toLp (F f)‖ ≤ lpNorm (F f) 2 P := by
    rw [Lp.norm_toLp, lpNorm]
    exact ENNReal.toReal_mono (h2 f).ne
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  have hs : lpNorm (F f) 2 P ^ 2 ≤ C * ‖f‖ ^ 2 := by
    have hh := (hC _ ‖f‖ (supported_isCc f) f.property
      (fun x => f.val.norm_coe_le_norm x)).2
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      (h2 f).aestronglyMeasurable]
    norm_num [Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, Real.sq_sqrt
      (integral_nonneg (fun _ => sq_nonneg _))]
    exact hh
  have hmax : C ≤ (max 1 C) ^ 2 := by
    have h₁ : 1 ≤ max 1 C := le_max_left _ _
    have h₂ : C ≤ max 1 C := le_max_right _ _
    nlinarith only [h₁, h₂, sq_nonneg (max 1 C - 1)]
  refine hn.trans (le_of_sq_le_sq ?_ ?_)
  · rw [mul_pow]
    exact hs.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  · positivity

end Phi44Eps.Proofs.RandomDistribution
