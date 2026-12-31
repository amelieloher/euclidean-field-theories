module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Resolvent.Chain
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.Resolvent.Markov
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The semigroup and the resolvent are contractions of every `L^m`

Proof of `Phi44Eps.SemigroupContraction.Stmt` (paper, line 6195). The weak equation of `u = κ(κ − 𝓛)⁻¹ f`, tested with `η(u)`, `η(x) = x − (x² + δ²)^{1/2}`, shows that the resolvent preserves positivity. It
preserves the constants and the mean, so it is a contraction of every `L^m`. The semigroup is a limit in `L²` of powers of resolvents.
-/

public section

open MeasureTheory Filter Topology
open scoped Matrix ENNReal NNReal InnerProductSpace

namespace Phi44Eps.Proofs

namespace ResolventForm

open Phi44Eps.Proofs.Semigroup (resolventCLM)

/-! ### The test function -/

private noncomputable def eta (δ x : ℝ) : ℝ := x - √(x ^ 2 + δ ^ 2)

private theorem abs_le_sqrt_eta (δ x : ℝ) : |x| ≤ √(x ^ 2 + δ ^ 2) := Real.abs_le_sqrt (by linarith only [sq_nonneg δ])

private theorem eta_nonpos (δ x : ℝ) : eta δ x ≤ 0 := sub_nonpos.2 ((le_abs_self x).trans (abs_le_sqrt_eta δ x))

private theorem hasDerivAt_eta {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : HasDerivAt (eta δ) (1 - x / √(x ^ 2 + δ ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const (δ ^ 2)
  refine ((hasDerivAt_id x).sub (h.sqrt (by positivity))).congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem contDiff_eta {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (eta δ) :=
  contDiff_id.sub (((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (by positivity : (0 : ℝ) < x ^ 2 + δ ^ 2).ne')

private theorem deriv_eta {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ deriv (eta δ) x ∧ deriv (eta δ) x ≤ 2 := by
  have h₀ : 0 < √(x ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h₁ := abs_le.1 (abs_le_sqrt_eta δ x)
  have h₂ : x / √(x ^ 2 + δ ^ 2) ≤ 1 := (div_le_one h₀).2 h₁.2
  have h₃ : -1 ≤ x / √(x ^ 2 + δ ^ 2) := (le_div_iff₀ h₀).2 (by linarith only [h₁.1])
  rw [(hasDerivAt_eta hδ x).deriv]
  constructor <;> linarith only [h₂, h₃]

private theorem mul_eta_ge (δ x : ℝ) : 2 * min x 0 ^ 2 - δ ^ 2 / 2 ≤ x * eta δ x := by
  have h₁ := abs_le.1 (abs_le_sqrt_eta δ x)
  have h₂ : √(x ^ 2 + δ ^ 2) ^ 2 = x ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  rw [eta]
  rcases le_total x 0 with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg (neg_nonneg.2 h) (neg_le_iff_add_nonneg.1 h₁.1), sq_nonneg δ]
  · rw [min_eq_right h]
    linarith only [h₂, sq_nonneg (√(x ^ 2 + δ ^ 2) - x)]

/-! ### The resolvent -/

variable {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {B : Matrix X X ℝ} {κ : ℝ}

private theorem resolvent_const (hμ : μ ≪ (volume : Measure (X → ℝ))) (hκ : 0 < κ) (c : ℝ) : resolventCLM B μ κ (Lp.const 2 μ c) = Lp.const 2 μ c := by
  let g : Lp ℝ 2 μ := Lp.const 2 μ c
  have h₁ := Submodule.sub_mem _ (const_mem hμ B c) (flux_mem B hκ g)
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, zero_sub] at h₁
  have h₂ := flux_inner B (κ := κ) g h₁
  rw [inner_neg_right] at h₂
  have h₃ : 0 ≤ ⟪flux B μ κ g, flux B μ κ g⟫_ℝ := real_inner_self_nonneg
  have h₄ : 0 ≤ κ * ⟪g - resolventCLM B μ κ g, g - resolventCLM B μ κ g⟫_ℝ := mul_nonneg hκ.le real_inner_self_nonneg
  have h₅ : κ * ⟪g - resolventCLM B μ κ g, g - resolventCLM B μ κ g⟫_ℝ = 0 := le_antisymm (by linarith only [h₂, h₃]) h₄
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 ((mul_eq_zero.1 h₅).resolve_left hκ.ne'))).symm

private theorem inner_eta_nonneg (hμ : μ ≪ (volume : Measure (X → ℝ))) (hB : IsUnit B.det) (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) (f : Lp ℝ 2 μ) :
    0 ≤ ∫ φ, (f φ - resolventCLM B μ κ f φ) * eta δ (resolventCLM B μ κ f φ) ∂μ := by
  let u := resolventCLM B μ κ f
  let W := flux B μ κ f
  let V := matMul μ B⁻¹ W
  have hV : InFormDomain μ u V := inFormDomain_of_mem hB (flux_mem B hκ f)
  obtain ⟨h₁, h₂, h₃⟩ := HasFormGradient.comp_contDiff hμ (contDiff_eta hδ) (C := 2) (fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (deriv_eta hδ x).1]
    exact (deriv_eta hδ x).2) (FormDomain.hasFormGradient_coe hV)
  have h₄ := flux_inner B (κ := κ) f (mem_of_inFormDomain B h₃)
  have h₅ : 0 ≤ ⟪W, matMul μ B (h₂.toLp _)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    have hW : matMul μ B V = W := matMul_inv hB W
    filter_upwards [coeFn_matMul B (h₂.toLp _), h₂.coeFn_toLp, coeFn_matMul B V] with φ a₁ a₂ a₃
    rw [hW] at a₃
    rw [Pi.zero_apply, a₁, a₂, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, ← a₃, real_inner_smul_right]
    exact mul_nonneg (deriv_eta hδ _).1 real_inner_self_nonneg
  rw [h₄] at h₅
  refine (nonneg_of_mul_nonneg_right h₅ hκ).trans_eq ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f u, h₁.coeFn_toLp] with φ a₁ a₂
  rw [a₁, a₂, Pi.sub_apply]
  exact mul_comm _ _

private theorem resolvent_nonneg (hμ : μ ≪ (volume : Measure (X → ℝ))) (hB : IsUnit B.det) (hκ : 0 < κ) (f : Lp ℝ 2 μ) (hf : 0 ≤ f) : 0 ≤ resolventCLM B μ κ f := by
  let u := resolventCLM B μ κ f
  have hu : MemLp u 2 μ := Lp.memLp u
  have hmin : MemLp (fun φ => min (u φ) 0) 2 μ := by
    refine hu.mono ((continuous_id.min continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable) (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (u φ) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]
      exact abs_nonneg _
  have key (δ : ℝ) (hδ : 0 < δ) : ∫ φ, min (u φ) 0 ^ 2 ∂μ ≤ δ ^ 2 / 4 := by
    have he : MemLp (fun φ => eta δ (u φ)) 2 μ := by
      have h₁ : LipschitzWith 2 (eta δ) := lipschitzWith_of_nnnorm_deriv_le ((contDiff_eta hδ).differentiable one_ne_zero) fun x => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (deriv_eta hδ x).1]
        exact (deriv_eta hδ x).2
      refine MemLp.of_le_mul (c := 2) (g := fun φ => |u φ| + δ) (hu.abs.add (memLp_const δ)) ((contDiff_eta hδ).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable) (Eventually.of_forall fun φ => ?_)
      have h₂ : ‖eta δ (u φ) - eta δ 0‖ ≤ 2 * ‖u φ - 0‖ := h₁.norm_sub_le _ _
      have h₃ : eta δ 0 = -δ := by simp [eta, Real.sqrt_sq hδ.le]
      rw [h₃, sub_zero, sub_neg_eq_add, Real.norm_eq_abs, Real.norm_eq_abs] at h₂
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have h₄ := abs_sub (eta δ (u φ) + δ) δ
      rw [add_sub_cancel_right, abs_of_pos hδ] at h₄
      linarith only [h₂, h₄, hδ]
    have h₁ := inner_eta_nonneg hμ hB hκ hδ f
    have i₁ : Integrable (fun φ => min (u φ) 0 ^ 2) μ := hmin.integrable_sq
    have i₂ : Integrable (fun φ => (f φ - u φ) * eta δ (u φ)) μ := ((Lp.memLp f).sub hu).integrable_mul he
    have h₂ : ∫ φ, (f φ - u φ) * eta δ (u φ) ∂μ ≤ ∫ φ, (δ ^ 2 / 2 - 2 * min (u φ) 0 ^ 2) ∂μ := by
      refine integral_mono_ae i₂ ((integrable_const _).sub (i₁.const_mul 2)) ?_
      filter_upwards [(Lp.coeFn_nonneg f).2 hf] with φ hφ
      have a₁ := mul_nonpos_of_nonneg_of_nonpos hφ (eta_nonpos δ (u φ))
      have a₂ := mul_eta_ge δ (u φ)
      change (f φ - u φ) * eta δ (u φ) ≤ δ ^ 2 / 2 - 2 * min (u φ) 0 ^ 2
      linarith only [a₁, a₂]
    rw [integral_sub (integrable_const _) (i₁.const_mul 2), integral_const_mul, integral_const] at h₂
    simp only [probReal_univ, one_smul] at h₂
    linarith only [h₁, h₂]
  have h₀ : ∫ φ, min (u φ) 0 ^ 2 ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (integral_nonneg fun φ => sq_nonneg _)
    have := key (√ε) (Real.sqrt_pos.2 hε)
    rw [Real.sq_sqrt hε.le] at this
    linarith only [this, hε]
  rw [integral_eq_zero_iff_of_nonneg (fun φ => sq_nonneg _) hmin.integrable_sq] at h₀
  refine (Lp.coeFn_nonneg _).1 ?_
  filter_upwards [h₀] with φ hφ
  exact min_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 hφ)

/-- The resolvent is a Markov operator. -/
private theorem isMarkov_resolvent (hμ : μ ≪ (volume : Measure (X → ℝ))) (hB : IsUnit B.det) (hκ : 0 < κ) : IsMarkov (resolventCLM B μ κ) where
  nonneg := resolvent_nonneg hμ hB hκ
  const := resolvent_const hμ hκ
  mean := integral_resolvent hμ B hκ

end ResolventForm

open ResolventForm in
theorem semigroupContraction : Phi44Eps.SemigroupContraction.Stmt := by
  intro X _ _ B U hB hU hP f
  have hM {κ : ℝ} (hκ : 0 < κ) : IsMarkov (Semigroup.resolventCLM B (gibbsMeasure U) κ) := isMarkov_resolvent (FormDomain.gibbsMeasure_ac U) hB hκ
  have hzero : diffusionSemigroup B (gibbsMeasure U) 0 f = f := by simp [diffusionSemigroup]
  have hlim {t : ℝ} (ht : 0 < t) : Tendsto (fun k : ℕ => (diffusionResolvent B (gibbsMeasure U) (k / t))^[k] f) atTop (𝓝 (diffusionSemigroup B (gibbsMeasure U) t f)) :=
    ((diffusionSemigroupProperties X B U hB hU _ rfl hP).2 f).2.1 t ht
  have hpos {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 0 < k) : 0 < (k : ℝ) / t := div_pos (Nat.cast_pos.2 hk) ht
  refine ⟨fun m hm => ⟨fun t ht => ?_, fun κ hκ => (hM hκ).eLpNorm_le hm f⟩, fun hf => ⟨fun t ht => ?_, fun κ hκ => (Lp.coeFn_nonneg _).2 ((hM hκ).nonneg f ((Lp.coeFn_nonneg f).1 hf))⟩⟩
  · rcases ht.eq_or_lt with rfl | ht
    · rw [hzero]
    have hit {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : eLpNorm ((diffusionResolvent B (gibbsMeasure U) κ)^[n] f) m (gibbsMeasure U) ≤ eLpNorm f m (gibbsMeasure U) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ((hM hκ).eLpNorm_le hm _).trans ih
    refine eLpNorm_le_of_tendstoInMeasure ((eventually_gt_atTop 0).mono fun k hk => hit (hpos ht hk) k) (tendstoInMeasure_of_tendsto_Lp (hlim ht)) fun k => Lp.aestronglyMeasurable _
  · rcases ht.eq_or_lt with rfl | ht
    · rwa [hzero]
    have hit {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 ≤ (diffusionResolvent B (gibbsMeasure U) κ)^[n] f := by
      induction n with
      | zero => exact (Lp.coeFn_nonneg f).1 hf
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hM hκ).nonneg _ ih
    exact (Lp.coeFn_nonneg _).2 (ge_of_tendsto (hlim ht) ((eventually_gt_atTop 0).mono fun k hk => hit (hpos ht hk) k))

end Phi44Eps.Proofs
