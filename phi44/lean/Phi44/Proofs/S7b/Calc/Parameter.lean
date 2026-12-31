module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Differentiating a joint cumulant along an affine family of Gibbs potentials,
as used in paper lines 1421–1425, 1453, and 1890. -/

open MeasureTheory Filter Finset
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X]

public theorem calcExpGrowth_integrable {μ : Measure (X → ℝ)}
    (hμ : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {F : (X → ℝ) → ℝ} (hF : HasExpGrowth F) : Integrable F μ := by
  obtain ⟨hcont, K, a, hK⟩ := hF
  exact ((hμ a).const_mul K).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hK x)

public theorem calcExpGrowth_mul {F G : (X → ℝ) → ℝ}
    (hF : HasExpGrowth F) (hG : HasExpGrowth G) : HasExpGrowth (fun x => F x * G x) := by
  obtain ⟨hFc, K, a, hK⟩ := hF
  obtain ⟨hGc, L, b, hL⟩ := hG
  refine ⟨hFc.mul hGc, K * L, a + b, fun x => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (hK x) (hL x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))

public theorem calcExpGrowth_prod {ι : Type*} (F : ι → (X → ℝ) → ℝ)
    (hF : ∀ i, HasExpGrowth (F i)) (Q : Finset ι) :
    HasExpGrowth (fun x => ∏ i ∈ Q, F i x) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨by simpa only [prod_empty] using continuous_const, 1, 0, by simp⟩
  | insert i Q hi ih =>
    simpa only [prod_insert hi] using calcExpGrowth_mul (hF i) ih

private theorem expGrowth_one_add_abs {G : (X → ℝ) → ℝ} (hG : HasExpGrowth G) :
    HasExpGrowth (fun x => 1 + |G x|) := by
  obtain ⟨hGc, K, a, hK⟩ := hG
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg (G 0)).trans (hK 0)
  refine ⟨continuous_const.add hGc.abs, 1 + K, max 0 a, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity), add_mul, one_mul]
  have h₀ : 1 ≤ Real.exp (max 0 a * ‖x‖) := Real.one_le_exp (by positivity)
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right 0 a) (norm_nonneg x))
  exact add_le_add h₀ ((hK x).trans (mul_le_mul_of_nonneg_left h₁ hK0))

/-- The parameter derivative in the cumulant calculus statement. -/
public theorem jointCumulantDerivParameter_of (h1 : Phi44.JointCumulant.hasDerivWithinAt_family.Stmt)
    (h2 : Phi44.GibbsLaw.ExpMoments.Stmt) : Phi44.JointCumulant.DerivParameter.Stmt := by
  intro X _ _ W G c s₀ hc hW hG hGrowth hH l hl F hF
  let Φ := fun (s : ℝ) (x : X → ℝ) => W x + s * G x
  have hΦ (s : ℝ) : ContDiff ℝ 2 (Φ s) := hW.add (contDiff_const.mul hG)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hH
  let left := s₀ - r / 2
  let right := s₀ + r / 2
  have hminus : left ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, show left - s₀ = -(r / 2) by dsimp [left]; ring,
      abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hplus : right ∈ Metric.ball s₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, show right - s₀ = r / 2 by dsimp [right]; ring,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hWeighted (s : ℝ) (hs : HessianGE c (Φ s)) (Q : Finset (Fin l)) :
      Integrable (fun x => Real.exp (-Φ s x) * ((1 + |G x|) * ∏ i ∈ Q, |F i x|)) := by
    obtain ⟨hd, _, hm⟩ := h2 X (Φ s) c hc (hΦ s) hs
    have hgrowth := calcExpGrowth_mul (expGrowth_one_add_abs hGrowth)
      (calcExpGrowth_prod (fun i x => |F i x|) (fun i => by
        obtain ⟨hcont, K, a, hK⟩ := hF i
        exact ⟨hcont.abs, K, a, fun x => by simpa only [abs_abs] using hK x⟩) Q)
    simpa only [smul_eq_mul] using
      (integrable_tilted_iff hd.1 _).mp (calcExpGrowth_integrable hm hgrowth)
  have hMajor : ∃ ε > 0, ∀ Q : Finset (Fin l), ∃ M : (X → ℝ) → ℝ, Integrable M ∧
      ∀ s ∈ (Set.univ : Set ℝ), |s - s₀| < ε → ∀ x,
        Real.exp (-Φ s x) * (1 + |G x|) * ∏ i ∈ Q, |F i x| ≤ M x := by
    refine ⟨r / 2, half_pos hr, fun Q => ⟨_, (hWeighted left (hball hminus) Q).add
      (hWeighted right (hball hplus) Q), ?_⟩⟩
    intro s _ hs x
    have hlo : left ≤ s := by dsimp [left]; linarith only [(abs_lt.mp hs).1]
    have hhi : s ≤ right := by dsimp [right]; linarith only [(abs_lt.mp hs).2]
    have hprod : 0 ≤ (1 + |G x|) * ∏ i ∈ Q, |F i x| :=
      mul_nonneg (by positivity) (prod_nonneg fun _ _ => abs_nonneg _)
    rw [mul_assoc]
    by_cases h : 0 ≤ G x
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        dsimp [Φ]
        linarith only [mul_le_mul_of_nonneg_right hlo h])) hprod).trans
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hprod))
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        dsimp [Φ]
        linarith only [mul_le_mul_of_nonpos_right hhi (le_of_not_ge h)])) hprod).trans
          (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hprod))
  have hderiv (x : X → ℝ) (s : ℝ) : HasDerivWithinAt (fun t => Φ t x) (G x) Set.univ s := by
    exact ((hasDerivAt_id s).mul_const (G x) |>.const_add (W x) |>.congr_deriv (one_mul _)).hasDerivWithinAt
  obtain ⟨hnear, _, hm, hd⟩ := h1 (X → ℝ) volume l Φ (fun _ => G) F Set.univ s₀ hl
    (NeZero.ne _) (convex_univ) (Set.mem_univ _)
    (fun s => (hΦ s).continuous.measurable) (fun _ => hGrowth.1.measurable)
    (fun i => (hF i).1.measurable) (fun x s _ => hderiv x s) hMajor
  exact ⟨by simpa only [nhdsWithin_univ, HasGibbsDensity, gibbsLaw, Φ] using hnear, hm, hd.hasDerivAt Filter.univ_mem⟩

end Phi44.Proofs
