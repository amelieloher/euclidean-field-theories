module

public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.S7b.WeightedCumulants
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Cumul.StepThree
import Phi44.Proofs.S7b.Cumul.Moments
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave

/-!
# Proposition 7.11 and Corollary 7.12

The two base regimes and the weighted bound use the same local expansion
and relative-position estimate. The small-mixture cutoff comes from
(e.split), before the orders and the local growth data.
-/

open Filter Finset MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem eventually_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem cumulant_fine_rate_mem {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    cumulantFineRate r k ∈ Set.Ioc (0 : ℝ) 1 := by
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hr₀ := hr.1
  unfold cumulantFineRate
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
  linarith only [hr.2, hK]

private theorem unit_block_mean {b M : ℕ} [NeZero b] [NeZero M] (hb : Odd b) (y : TorusSite M) :
    ((b : ℝ) ^ 4)⁻¹ * ∑ _x ∈ univ.filter (inBlock b y), (1 : ℝ) ≤ 1 * 1 := by
  rw [sum_const, nsmul_eq_mul, mul_one, blockAvg_block_card gaussianReferencePlaneWave b M hb,
    Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))), one_mul]

private theorem unit_weight {M : ℕ} : IsWeight (1 : TorusField M) :=
  fun _ => ⟨zero_le_one, le_rfl⟩

private theorem envelope_rate_le {M k : ℕ} [NeZero M] {r R : ℝ}
    (h : r ≤ R) {w : TorusField M} (hw : ∀ u, 0 ≤ w u)
    (y : Fin k → TorusSite M) (φ : TorusField M) :
    envGrowth R w y φ ≤ envGrowth r w y φ := by
  unfold envGrowth
  refine sum_le_sum fun u _ => mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => Real.exp_nonneg _)
    (mul_nonneg (hw u) (Real.exp_nonneg _))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (sum_nonneg fun _ _ => Real.sqrt_nonneg _))) (hw u)
  · refine sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _)) le_rfl

/-- Proposition 7.11, with the absolute threshold on the base. -/
public theorem cumulantBoundsAbsoluteBase_of (h1 : CumulantBounds.Split.Stmt)
    (h2 : JointCumulant.multilinear.Stmt) (h3 : PartitionCumulant.eq_zero_of_split.Stmt) :
    CumulantBounds.AbsoluteBase.Stmt := by
  unfold CumulantBounds.Split.Stmt at h1
  unfold CumulantBounds.AbsoluteBase.Stmt
  filter_upwards [h1, eventually_pos] with c₀ h hc₀
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  filter_upwards [h] with ζ h
  filter_upwards [h] with ϱ' h
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with b h hb₀
  filter_upwards [h] with ε h
  intro l k hl hk N hN r hr
  obtain ⟨Cs, hCs, hCsLaw⟩ := h l hl N hN _ (cumulant_fine_rate_mem hr k)
  refine ⟨cumulantStepCost c₀ r Cs 1 b l k, ?_, ?_⟩
  · exact cumulant_step_cost_pos hr.1 hCs le_rfl hb₀ hl
  · intro θ hθ Λ' ς _ hb M _ hM m V hV hV₀ n e s F A hF hA φ y
    have hsite (t : ℝ) (u : TorusSite (b * M)) :
        HasGibbsDensity (conditionalPotential b V φ) ∧
          HasJointMoments (conditionalLaw b V φ) (fun _ : Fin 1 => fun ψ => Real.exp (t * ψ u)) := by
      obtain ⟨_, _, he⟩ := h 1 le_rfl (max 1 |t|) (le_max_left _ _) 1 ⟨zero_lt_one, le_rfl⟩
      have hf := he θ hθ Λ' ς hb M hM m V hV hV₀ _ (fun _ => u) (fun _ => 1 + |t|)
        (fun _ => cumulant_exponential_local_moments t u) φ
      exact ⟨hf.1, hf.2.1⟩
    have hD := (hsite 0 0).1
    let _ : IsProbabilityMeasure (conditionalLaw b V φ) := hD.isProbabilityMeasure
    have hμ := cumulant_exponential_integrable (fun t u => (hsite t u).2)
    have hL : 0 ≤ cumulantGrowth ζ l b N := zero_le_one.trans (le_max_left _ _)
    have hstep := cumulant_step_three h2 h3 hμ hb hl hk hc₀ hr.1 hN hL hCs le_rfl φ y
      (fun f x S hlocal => (hCsLaw θ hθ Λ' ς hb M hM m V hV hV₀ f x S hlocal φ).2.2)
      1 1 unit_weight unit_weight (unit_block_mean hb) (fun _ => 0)
      (fun _ => le_rfl) (by simp only [sum_const_zero, zero_le_one])
      e s F A (by simpa only [Real.rpow_zero, Pi.one_def] using hF) hA
    exact ⟨hD, hstep.1, by simpa only [sum_const_zero, Real.rpow_zero, Pi.one_def] using hstep.2⟩

/-- Proposition 7.11, with the base large relative to the test data. -/
public theorem cumulantBoundsLargeBase_of (h1 : CumulantBounds.Split.Stmt)
    (h2 : JointCumulant.multilinear.Stmt) (h3 : PartitionCumulant.eq_zero_of_split.Stmt) :
    CumulantBounds.LargeBase.Stmt := by
  have h := cumulantBoundsAbsoluteBase_of h1 h2 h3
  unfold CumulantBounds.Split.Stmt at h1
  unfold CumulantBounds.AbsoluteBase.Stmt at h
  unfold CumulantBounds.LargeBase.Stmt
  filter_upwards [h1, h] with c₀ hsplit h
  filter_upwards [hsplit, h] with ϱ hsplit h
  filter_upwards [hsplit, h] with κ hsplit h
  filter_upwards [hsplit, h] with δ hsplit h
  filter_upwards [hsplit, h] with Λ hsplit h
  obtain ⟨ζ, hsplit, h, hζ⟩ := (hsplit.and (h.and eventually_pos)).exists
  filter_upwards [hsplit, h] with ϱ' hsplit h
  obtain ⟨cut, hcut, h⟩ := cumulant_cut_endpoint
    ((hsplit.and h).mono fun _ hb => hb.1.and hb.2)
  refine ⟨cut, hcut, ?_⟩
  intro l k hl hk N hN r hr
  filter_upwards [h, cumulant_large_rates hζ hr.1 hl N hN] with b h hrate
  obtain ⟨C, hC, hCest⟩ := h.2 l k hl hk N hN r hr
  refine ⟨C, hC, ?_⟩
  intro ε hε θ hθ Λ' ς _ hb M _ hM m V hV hV₀ n e s F A hF hA φ y
  have hh := hCest θ hθ Λ' ς hb M hM m V (cumulant_mixture_mono hε.2 hV) hV₀ n e s F A hF hA φ y
  rw [hrate.1, hrate.2, one_smul] at hh
  exact hh

/-- Corollary 7.12, with the weighted block-mean hypothesis. -/
public theorem weightedCumulantBounds_of (h1 : CumulantBounds.Split.Stmt)
    (h2 : JointCumulant.multilinear.Stmt) (h3 : PartitionCumulant.eq_zero_of_split.Stmt) :
    WeightedCumulantBounds.Stmt := by
  unfold CumulantBounds.Split.Stmt at h1
  unfold WeightedCumulantBounds.Stmt
  filter_upwards [h1, eventually_pos] with c₀ h hc₀
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  obtain ⟨ζ, h, hζ⟩ := (h.and eventually_pos).exists
  filter_upwards [h] with ϱ' h
  obtain ⟨cut, hcut, h⟩ := cumulant_cut_endpoint h
  refine ⟨cut, hcut, ?_⟩
  intro l k hl hk N hN r hr
  filter_upwards [h, cumulant_large_rates hζ hr.1 hl N hN, eventually_ge_atTop (1 : ℕ)]
    with b h hrate hb₀
  intro Cbar hCbar
  obtain ⟨Cs, hCs, hCsLaw⟩ := h l hl N hN _ (cumulant_fine_rate_mem hr k)
  refine ⟨cumulantStepCost c₀ r Cs Cbar b l k, cumulant_step_cost_pos hr.1 hCs hCbar hb₀ hl, ?_⟩
  intro ε hε θ hθ Λ' ς _ hb M _ hM m V hV hV₀ w wbar hw hwbar hmean σ hσ hσsum n e s F A hF hA φ y
  have hV' := cumulant_mixture_mono hε.2 hV
  have hsite (t : ℝ) (u : TorusSite (b * M)) :
      HasGibbsDensity (conditionalPotential b V φ) ∧
        HasJointMoments (conditionalLaw b V φ) (fun _ : Fin 1 => fun ψ => Real.exp (t * ψ u)) := by
    obtain ⟨_, _, he⟩ := h 1 le_rfl (max 1 |t|) (le_max_left _ _) 1 ⟨zero_lt_one, le_rfl⟩
    have hf := he θ hθ Λ' ς hb M hM m V hV' hV₀ _ (fun _ => u) (fun _ => 1 + |t|)
      (fun _ => cumulant_exponential_local_moments t u) φ
    exact ⟨hf.1, hf.2.1⟩
  have hD := (hsite 0 0).1
  let _ : IsProbabilityMeasure (conditionalLaw b V φ) := hD.isProbabilityMeasure
  have hμ := cumulant_exponential_integrable (fun t u => (hsite t u).2)
  have hL : 0 ≤ cumulantGrowth ζ l b N := zero_le_one.trans (le_max_left _ _)
  have hσ' j : 0 ≤ σ j := by
    rcases hσ j with hj | hj | hj <;> rw [hj] <;> norm_num
  have hstep := cumulant_step_three h2 h3 hμ hb hl hk hc₀ hr.1 hN hL hCs hCbar φ y
    (fun f x S hlocal => (hCsLaw θ hθ Λ' ς hb M hM m V hV' hV₀ f x S hlocal φ).2.2)
    w wbar hw hwbar hmean σ hσ' hσsum e s F A hF hA
  refine ⟨hD, hstep.1, hstep.2.trans ?_⟩
  rw [hrate.1, hrate.2, one_smul]
  have hR : 0 ≤ cumulantRate c₀ l k := by unfold cumulantRate; positivity
  have hrate' : cumulantRate c₀ l k / 2 ≤ cumulantRate c₀ l k := by linarith
  exact mul_le_mul_of_nonneg_left
    (envelope_rate_le hrate' (fun u => Real.rpow_nonneg (hwbar u).1 _) y φ)
    (mul_nonneg (cumulant_step_cost_pos hr.1 hCs hCbar hb₀ hl).le
      (prod_nonneg fun j _ => (hF j).nonneg))

end Phi44.Proofs
