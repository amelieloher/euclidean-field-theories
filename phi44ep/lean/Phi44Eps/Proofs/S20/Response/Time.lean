module

public import Phi44Eps.Proofs.S20.Response.Cubic
import Phi44Eps.Proofs.S20.Chain.Path
import Phi44Eps.Proofs.S20.Identity.Path
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Response.Moments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The cubic function as a function of the level

Paper `paper/phi44eps.tex`, line 9217 ("Integration over `t`"). In the chain with the base `(r_0, k)` the function `t ↦ σ_t u_t(x)³` is continuous on `[0,K-1]` for almost every path, its mean is continuous in `t` (dominated convergence), and its
integral over `t` is a random variable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseSquare

open LowerChainPath LowerIdentity

variable {B : LowerBlock} {E : ℝ} {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- The observations of the levels `[0,K-1]` as a function that is measurable in the level and in `ω`, with all moments of the supremum. -/
private theorem exists_joint (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) : ∃ (q : ℝ → Ω → B.Fld) (V : Ω → ℝ), Measurable (Function.uncurry q) ∧ (∀ n : ℕ, Integrable (fun ω => V ω ^ n) P) ∧
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 B.last, q t ω = B.path H ω t ∧ ‖B.path H ω t‖ ≤ V ω := by
  have hr := h.r_pos
  have h1 := one_le_last h.ε_pos h.ε_le
  have h2 : B.len B.last < B.len 0 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hr
  have hS : Icc (B.len B.last) (B.len 0) ⊆ chainLengths (.ofReal (B.len 0)) := fun r hr' => ⟨(B.len_pos hr _).trans_le hr'.1, ENNReal.ofReal_le_ofReal hr'.2⟩
  obtain ⟨Q, hQ, hQe, hQm⟩ := exists_obsPath h.ε_pos.le h.ε_le h.param.1 hch h2.le hS
  let l : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one ((B.len t - B.len B.last) / (B.len 0 - B.len B.last))
  have hl : Continuous l := continuous_projIcc.comp (((continuous_len B).sub continuous_const).div_const _)
  have hseg (t : ℝ) (ht : t ∈ Icc 0 B.last) : seg (B.len B.last) (B.len 0) (l t) = B.len t := by
    have a1 : B.len B.last ≤ B.len t := LowerKernel.len_anti hr ht.2
    have a2 : B.len t ≤ B.len 0 := LowerKernel.len_anti hr ht.1
    have a3 : 0 < B.len 0 - B.len B.last := sub_pos.2 h2
    have a4 : (B.len t - B.len B.last) / (B.len 0 - B.len B.last) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 a1) a3.le, (div_le_one a3).2 (by linarith)⟩
    simp only [l]
    rw [projIcc_of_mem zero_le_one a4, seg, div_mul_cancel₀ _ a3.ne', add_sub_cancel]
  refine ⟨fun t ω => Q ω (l t), fun ω => ‖Q ω‖, ?_, hQm, ?_⟩
  · have h3 : Continuous fun p : ℝ × C(unitInterval, TorusSite B.N → ℝ) => p.2 (l p.1) := continuous_eval.comp (continuous_snd.prodMk (hl.comp continuous_fst))
    exact h3.measurable.comp (measurable_fst.prodMk (hQ.comp measurable_snd))
  · filter_upwards [hQe] with ω hω t ht
    have h4 : Q ω (l t) = B.path H ω t := by rw [hω, hseg t ht, LowerBlock.path]
    exact ⟨h4, h4 ▸ (Q ω).norm_coe_le_norm _⟩

/-- Along a continuous path `σ_t u_t(x)³` is continuous in the level. -/
theorem continuousOn_cube (h : Inputs B E) {p : ℝ → B.Fld} {I : Set ℝ} (hp : ContinuousOn p I) (x : TorusSite B.N) : ContinuousOn (fun t => B.σ t * B.u t (p t) x ^ 3) I :=
  (continuous_sigma h.ε_pos h.r_pos).continuousOn.mul (((continuous_u h.ε_pos h.ε_le h.r_pos x).comp_continuousOn (continuousOn_id.prodMk hp)).pow 3)

/-- `|σ_t u_t(x)³| ≤ A ‖h_t‖³` on the levels of the block. -/
private theorem exists_cube_bound (h : Inputs B E) (x : TorusSite B.N) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 B.last, ∀ k : B.Fld, |B.σ t * B.u t k x ^ 3| ≤ A * ‖k‖ ^ 3 := by
  obtain ⟨K, hK, hu⟩ := exists_u_bound h.ε_pos h.ε_le h.r_pos 0 B.last x
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B.last)).exists_bound_of_continuousOn (continuous_sigma h.ε_pos h.r_pos).continuousOn
  refine ⟨|S| * K ^ 3, by positivity, fun t ht k => ?_⟩
  rw [abs_mul, abs_pow, mul_assoc, ← mul_pow]
  exact mul_le_mul ((hS t ht).trans (le_abs_self S)) (pow_le_pow_left₀ (abs_nonneg _) (hu t ht k) 3) (by positivity) (abs_nonneg _)

/-- The mean of `σ_t u_t(x)³` is continuous in the level. -/
theorem continuousOn_mean (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) (x : TorusSite B.N) :
    ContinuousOn (fun t => ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k) (Icc 0 B.last) := by
  obtain ⟨_, V, -, hV, hq⟩ := exists_joint h hch
  obtain ⟨A, hA, hb⟩ := exists_cube_bound h x
  have hm (t : ℝ) : Measurable fun k' : B.Fld => B.σ t * B.u t k' x ^ 3 := (isTame_cube t x).continuous.measurable
  have h1 : ContinuousOn (fun t => ∫ ω, B.σ t * B.u t (B.path H ω t) x ^ 3 ∂P) (Icc 0 B.last) := by
    refine continuousOn_of_dominated (bound := fun ω => A * V ω ^ 3) (fun t ht => ((hm t).comp (map_path h hch ht.1).1).aestronglyMeasurable) (fun t ht => ?_) ((hV 3).const_mul A) ?_
    · filter_upwards [hq] with ω hω
      exact (hb t ht _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hω t ht).2 3) hA)
    · filter_upwards [ae_continuousOn_path h hch] with ω hω
      exact continuousOn_cube h (hω.mono Icc_subset_Ici_self) x
  exact h1.congr fun t ht => ((mean_path h hch ht.1 (hm t)).2).symm

/-- `ψ(x)` is a random variable. -/
theorem aestronglyMeasurable_psi (h : Inputs B E) (hch : B.IsChainFrom 0 k φ H P) (x : TorusSite B.N) : AEStronglyMeasurable (fun ω => B.psi (B.path H ω) x) P := by
  have hl := last_nonneg (B := B) h.ε_pos
  obtain ⟨q, _, hqm, -, hq⟩ := exists_joint h hch
  have hG : Continuous fun p : ℝ × B.Fld => B.σ p.1 * B.u p.1 p.2 x ^ 3 :=
    ((continuous_sigma h.ε_pos h.r_pos).comp continuous_fst).mul ((continuous_u h.ε_pos h.ε_le h.r_pos x).pow 3)
  have h1 : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) => B.σ t * B.u t (q t ω) x ^ 3) :=
    (hG.measurable.comp (measurable_fst.prodMk hqm)).stronglyMeasurable
  have h2 : StronglyMeasurable fun ω => -(1 / 3) * ∫ t in Ioc 0 B.last, B.σ t * B.u t (q t ω) x ^ 3 := (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 B.last)) h1).const_mul _
  refine h2.aestronglyMeasurable.congr ?_
  filter_upwards [hq] with ω hω
  rw [LowerBlock.psi, intervalIntegral.integral_of_le hl]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [(hω t (Ioc_subset_Icc_self ht)).1]

end Phi44Eps.Proofs.ResponseSquare
