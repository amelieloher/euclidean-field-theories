module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Proofs.Geom.Profile.Common
public import SigmaModel.Proofs.JoinCont.CutChart.Profile
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
`JoinContNearLinear`, P2:L4129, L4137–4141 (C4): one rescaled disk, interpolation from
the finite chart `g` to its linear part `A`. The denominator is positive on the core, where
the multiplier is one, and outside it, where `A` dominates the error. The energy density is an
explicit continuous function of the chart, the point and the two errors, and it is uniformly
continuous on a compact set of parameters.
-/

public section

open MeasureTheory

namespace SigmaModel
namespace JoinContNearLinear

open ProfileAux

/-- Energy density of the cut chart with linear part `B`, at the point `q.2.1`, with value
error `q.2.2.1` and derivative errors `q.2.2.2`. -/
private noncomputable def density (a : E2 → ℝ) (q : Chart × E2 × E2 × (Fin 2 → E2)) : ℝ :=
  (∑ i : Fin 2, 4 * ‖a q.2.1 • (q.1 (EuclideanSpace.single i 1) + q.2.2.2 i) -
      fderiv ℝ a q.2.1 (EuclideanSpace.single i 1) • (q.1 q.2.1 + q.2.2.1)‖ ^ 2 /
    (‖q.1 q.2.1 + q.2.2.1‖ ^ 2 + a q.2.1 ^ 2) ^ 2) / 2

private theorem density_continuousAt {a : E2 → ℝ} (ha : ContDiff ℝ 1 a)
    {q : Chart × E2 × E2 × (Fin 2 → E2)}
    (hq : ‖q.1 q.2.1 + q.2.2.1‖ ^ 2 + a q.2.1 ^ 2 ≠ 0) : ContinuousAt (density a) q := by
  have h0 : Continuous a := ha.continuous
  have h1 : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  unfold density
  refine ContinuousAt.div_const (tendsto_finsetSum _ fun i _ => ?_) _
  refine ContinuousAt.div (Continuous.continuousAt (by fun_prop))
    (Continuous.continuousAt (by fun_prop)) (pow_ne_zero 2 hq)

/-- The denominator is positive on the core and wherever the error is below the linear part. -/
private theorem den_pos {a : E2 → ℝ} {C Q : ℝ} (hC : 0 < C) (ha : ∀ ξ, ‖ξ‖ ≤ Q → a ξ = 1)
    {B : Chart} (hB : B ∈ charts C) {ξ e : E2} (h : ‖ξ‖ ≤ Q ∨ ‖e‖ < ‖ξ‖ / C) :
    0 < ‖B ξ + e‖ ^ 2 + a ξ ^ 2 := by
  by_cases hξ : ‖ξ‖ ≤ Q
  · rw [ha ξ hξ]
    positivity
  have he : ‖e‖ < ‖B ξ‖ := by
    refine (h.resolve_left hξ).trans_le ?_
    rw [div_le_iff₀' hC]
    exact chart_lower hB ξ
  have hne : B ξ + e ≠ 0 := by
    intro h0
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at he
    exact lt_irrefl _ he
  have := norm_pos_iff.2 hne
  positivity

/-- Uniform continuity of the density in the two errors, on the compact set of parameters. -/
private theorem density_modulus {a : E2 → ℝ} {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q)
    (ha : ContDiff ℝ 1 a) (ha1 : ∀ ξ, ‖ξ‖ ≤ Q → a ξ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B ∈ charts C, ∀ ξ e : E2, ∀ E : Fin 2 → E2, ‖ξ‖ ≤ 3 * Q →
      ‖e‖ ≤ Q / (2 * C) → ‖E‖ ≤ 1 → ‖e‖ < δ → ‖E‖ < δ →
      |density a (B, ξ, e, E) - density a (B, ξ, 0, 0)| ≤ ε := by
  let K : Set (Chart × E2 × E2 × (Fin 2 → E2)) := charts C ×ˢ
    Metric.closedBall 0 (3 * Q) ×ˢ Metric.closedBall 0 (Q / (2 * C)) ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (charts_compact C).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hcont : ContinuousOn (density a) K := by
    rintro ⟨B, ξ, e, E⟩ ⟨hB, -, he, -⟩
    refine (density_continuousAt ha (den_pos hC ha1 hB ?_).ne').continuousWithinAt
    change ‖ξ‖ ≤ Q ∨ ‖e‖ < ‖ξ‖ / C
    refine (le_or_gt ‖ξ‖ Q).imp_right fun hξ => ?_
    rw [mem_closedBall_zero_iff] at he
    refine he.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hC]
    nlinarith [mul_lt_mul_of_pos_right hξ hC, mul_pos hQ hC]
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ, hδ, fun B hB ξ e E hξ he hE heδ hEδ => ?_⟩
  have h1 : (B, ξ, e, E) ∈ K := ⟨hB, mem_closedBall_zero_iff.2 hξ,
    mem_closedBall_zero_iff.2 he, mem_closedBall_zero_iff.2 hE⟩
  have h2 : (B, ξ, (0 : E2), (0 : Fin 2 → E2)) ∈ K := ⟨hB, mem_closedBall_zero_iff.2 hξ,
    Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self zero_le_one⟩
  refine (h _ h1 _ h2 ?_).le
  simp only [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_lt hδ (max_lt hδ (max_lt heδ hEδ))

/-- The density of an interpolated chart, with `e = s (g - A)` and its derivative. -/
private theorem density_eq {a : E2 → ℝ} (ha : ContDiff ℝ 1 a) (A : E2 ≃L[ℝ] E2)
    {g : E2 → E2} {ξ : E2} (hg : DifferentiableAt ℝ g ξ) (s : ℝ)
    (hd : ‖A ξ + s • (g ξ - A ξ)‖ ^ 2 + a ξ ^ 2 ≠ 0) :
    insertionEnergyDensity (fun z => joinChartProfile (a z) (A z + s • (g z - A z))) ξ =
      density a (A.toContinuousLinearMap, ξ, s • (g ξ - A ξ), fun i =>
        s • (fderiv ℝ g ξ (EuclideanSpace.single i 1) - A (EuclideanSpace.single i 1))) := by
  have hu : HasFDerivAt (fun z => A z + s • (g z - A z))
      (A.toContinuousLinearMap + s • (fderiv ℝ g ξ - A.toContinuousLinearMap)) ξ :=
    A.toContinuousLinearMap.hasFDerivAt.add
      ((hg.hasFDerivAt.sub A.toContinuousLinearMap.hasFDerivAt).const_smul s)
  rw [density_chart hu (ha.differentiable one_ne_zero ξ).hasFDerivAt hd]
  rfl

/-- `C²` regularity of the interpolated chart in the time and the point together. -/
private theorem family_smooth {a : E2 → ℝ} (ha : ContDiff ℝ 2 a) (A : E2 ≃L[ℝ] E2)
    {g : E2 → E2} {S : Set ℝ} {U : Set E2} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hd : ∀ t ∈ S, ∀ ξ ∈ U, ‖A ξ + (1 - t) • (g ξ - A ξ)‖ ^ 2 + a ξ ^ 2 ≠ 0) :
    ContDiffOn ℝ 2 (fun q : ℝ × E2 =>
      joinChartProfile (a q.2) (A q.2 + (1 - q.1) • (g q.2 - A q.2))) (S ×ˢ U) := by
  rintro ⟨t, ξ⟩ ⟨ht, hξ⟩
  apply ContDiffAt.contDiffWithinAt
  have hA : ContDiffAt ℝ 2 (fun q : ℝ × E2 => A q.2) (t, ξ) :=
    (A.toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffAt
  have hg' : ContDiffAt ℝ 2 (fun q : ℝ × E2 => g q.2) (t, ξ) :=
    (hg.contDiffAt (hU.mem_nhds hξ)).comp (t, ξ) contDiffAt_snd
  have hu : ContDiffAt ℝ 2 (fun q : ℝ × E2 => A q.2 + (1 - q.1) • (g q.2 - A q.2)) (t, ξ) :=
    hA.add ((contDiffAt_const.sub contDiffAt_fst).smul (hg'.sub hA))
  exact ContDiffAt.comp (g := fun p : E2 × ℝ => joinChartProfile p.2 p.1)
    (f := fun q : ℝ × E2 => (A q.2 + (1 - q.1) • (g q.2 - A q.2), a q.2)) (t, ξ)
    (contDiffAt_chart (hd t ht ξ hξ)) (hu.prodMk (ha.comp contDiff_snd).contDiffAt)

/-- The energy change on the closed disk, from a uniform bound for the densities. -/
private theorem energy_close {p q : E2 → Amb 3} {f h : E2 → ℝ} {S : Set E2} {ε : ℝ}
    (hS : IsCompact S) (hp : ∀ x ∈ S, insertionEnergyDensity p x = f x)
    (hq : ∀ x ∈ S, insertionEnergyDensity q x = h x) (hf : ContinuousOn f S)
    (hh : ContinuousOn h S) (hb : ∀ x ∈ S, |f x - h x| ≤ ε) :
    |joinContEnergy p S - joinContEnergy q S| ≤ ε * volume.real S := by
  have e1 : joinContEnergy p S = ∫ x in S, f x := setIntegral_congr_fun hS.measurableSet hp
  have e2 : joinContEnergy q S = ∫ x in S, h x := setIntegral_congr_fun hS.measurableSet hq
  rw [e1, e2, ← integral_sub (hf.integrableOn_compact hS) (hh.integrableOn_compact hS),
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => hb x hx

end JoinContNearLinear

open JoinContNearLinear ProfileAux in
theorem JoinContNearLinear.proof : JoinContNearLinear.Stmt := by
  intro ψ hψ C Q ε hC hQ hε
  have hC0 : 0 < C := by linarith
  have hQ0 : 0 < Q := by linarith
  let a : E2 → ℝ := fun ξ => ψ (‖ξ‖ / Q)
  have ha : ContDiff ℝ 2 a := (ProfileAux.cutoff_smooth hψ).of_le (WithTop.coe_le_coe.2 le_top)
  have ha' : ContDiff ℝ 1 a := ha.of_le one_le_two
  have ha1 (ξ : E2) (h : ‖ξ‖ ≤ Q) : a ξ = 1 := hψ.2.2.1 _ ((div_le_one hQ0).2 h)
  let S : Set E2 := Metric.closedBall 0 (3 * Q)
  have hS : IsCompact S := isCompact_closedBall _ _
  let ε' : ℝ := ε / (2 * (volume.real S + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hmod⟩ := density_modulus hC0 hQ0 ha' ha1 hε'
  refine ⟨min (1 / (6 * C)) (min 1 (δ / (6 * Q))),
    lt_min (by positivity) (lt_min one_pos (by positivity)), ?_⟩
  intro A hA hA' g hg hb p
  obtain ⟨d, hd⟩ : ∃ d, d = min (1 / (6 * C)) (min 1 (δ / (6 * Q))) := ⟨_, rfl⟩
  rw [← hd] at hb
  have hd0 : 0 < d := hd ▸ lt_min (by positivity) (lt_min one_pos (by positivity))
  have hdC : d * (6 * C) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hd ▸ min_le_left _ _)
  have hd1 : d ≤ 1 := hd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hdδ : d * (6 * Q) ≤ δ :=
    (le_div_iff₀ (by positivity)).1 (hd ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hB : A.toContinuousLinearMap ∈ charts C := chart_mem hA hA'
  have hsub : S ⊆ Metric.ball 0 (4 * Q) := Metric.closedBall_subset_ball (by linarith)
  have hgd (ξ : E2) (hξ : ξ ∈ S) : DifferentiableAt ℝ g ξ :=
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hξ))).differentiableAt two_ne_zero
  have hden (s : ℝ) (hs : |s| ≤ 2) (ξ : E2) (hξ : ξ ∈ S) :
      0 < ‖A ξ + s • (g ξ - A ξ)‖ ^ 2 + a ξ ^ 2 := by
    refine den_pos hC0 ha1 hB ((le_or_gt ‖ξ‖ Q).imp_right fun hQξ => ?_)
    have h : ‖s • (g ξ - A ξ)‖ ≤ 2 * (d * ‖ξ‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hs (hb ξ hξ).1 (norm_nonneg _) zero_le_two
    refine h.trans_lt ?_
    rw [lt_div_iff₀ hC0]
    nlinarith [mul_le_mul_of_nonneg_right hdC (norm_nonneg ξ)]
  have hp (t : ℝ) : p t = fun z => joinChartProfile (a z) (A z + (1 - t) • (g z - A z)) := by
    funext z
    change joinChartProfile (a z) ((1 - t) • g z + t • A z) = _
    congr 1
    module
  constructor
  · simp only [hp]
    refine family_smooth ha A Metric.isOpen_ball
      (hg.mono (Metric.ball_subset_ball (by linarith))) fun t ht ξ hξ => ?_
    exact (hden _ (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) ξ
      (Metric.ball_subset_closedBall hξ)).ne'
  intro t ht
  have ht' : |1 - t| ≤ 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · have hpos := hden _ ht' ξ hξ
    rw [hp]
    refine ⟨norm_chart _ _ hpos, fun h2 => ?_⟩
    have h0 : a ξ = 0 := hψ.2.2.2 _ ((le_div_iff₀ hQ0).2 h2)
    rw [h0] at hpos
    change joinChartProfile (a ξ) _ = joinNorth
    rw [h0]
    refine chart_zero fun h => ?_
    rw [h] at hpos
    simp at hpos
  let P : ℝ → E2 → Chart × E2 × E2 × (Fin 2 → E2) := fun s ξ =>
    (A.toContinuousLinearMap, ξ, s • (g ξ - A ξ),
      fun i => s • (fderiv ℝ g ξ (EuclideanSpace.single i 1) - A (EuclideanSpace.single i 1)))
  let F : ℝ → E2 → ℝ := fun s ξ => density a (P s ξ)
  have hF (t : ℝ) (ht : |1 - t| ≤ 2) (ξ : E2) (hξ : ξ ∈ S) :
      insertionEnergyDensity (p t) ξ = F (1 - t) ξ := by
    rw [hp]
    exact density_eq ha' A (hgd ξ hξ) _ (hden _ ht ξ hξ).ne'
  have hFc (s : ℝ) (hs : |s| ≤ 2) : ContinuousOn (F s) S := by
    have hgc : ContinuousOn g S := hg.continuousOn.mono hsub
    have hdg : ContinuousOn (fderiv ℝ g) S :=
      (hg.continuousOn_fderiv_of_isOpen Metric.isOpen_ball one_le_two).mono hsub
    have he : ContinuousOn (fun ξ => s • (g ξ - A ξ)) S :=
      (hgc.sub A.continuous.continuousOn).const_smul s
    have hE : ContinuousOn (fun ξ (i : Fin 2) =>
        s • (fderiv ℝ g ξ (EuclideanSpace.single i 1) - A (EuclideanSpace.single i 1))) S :=
      continuousOn_pi.2 fun i => ((hdg.clm_apply continuousOn_const).sub
        continuousOn_const).const_smul s
    have hc : ContinuousOn (P s) S :=
      (continuousOn_const (c := A.toContinuousLinearMap)).prodMk
        (continuousOn_id.prodMk (he.prodMk hE))
    intro ξ hξ
    have hq : ContinuousAt (density a) (P s ξ) :=
      density_continuousAt ha' (hden s hs ξ hξ).ne'
    exact hq.comp_continuousWithinAt (f := P s) (hc ξ hξ)
  have hF0 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ξ : E2) (hξ : ξ ∈ S) :
      |F s ξ - F 0 ξ| ≤ ε' := by
    have hξn : ‖ξ‖ ≤ 3 * Q := mem_closedBall_zero_iff.1 hξ
    have hs' : ‖s‖ ≤ 1 := by rw [Real.norm_of_nonneg hs.1]; exact hs.2
    have he : ‖s • (g ξ - A ξ)‖ ≤ d * (3 * Q) := by
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hs').trans ((hb ξ hξ).1.trans ?_)
      exact mul_le_mul_of_nonneg_left hξn hd0.le
    have hE : ‖fun i : Fin 2 => s • (fderiv ℝ g ξ (EuclideanSpace.single i 1) -
        A (EuclideanSpace.single i 1))‖ ≤ d := by
      refine (pi_norm_le_iff_of_nonneg hd0.le).2 fun i => ?_
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hs').trans ?_
      refine ((fderiv ℝ g ξ - A.toContinuousLinearMap).le_opNorm
        (EuclideanSpace.single i 1)).trans ?_
      simpa using (hb ξ hξ).2
    have he2 : d * (3 * Q) ≤ Q / (2 * C) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hdC hQ0.le]
    have h0 : F 0 ξ = density a (A.toContinuousLinearMap, ξ, 0, 0) := by
      have hP : P 0 ξ = (A.toContinuousLinearMap, ξ, 0, 0) := by
        simp only [P, zero_smul]
        rfl
      exact congrArg (density a) hP
    rw [h0]
    have hQd : 0 < d * Q := mul_pos hd0 hQ0
    have hdd : d ≤ d * Q := le_mul_of_one_le_right hd0.le hQ
    exact hmod _ hB ξ _ _ hξn (he.trans he2) (hE.trans hd1) (he.trans_lt (by linarith))
      (hE.trans_lt (by linarith))
  have h0 : |1 - (0 : ℝ)| ≤ 2 := by norm_num
  have hbound : ∀ ξ ∈ S, |F (1 - t) ξ - F (1 - 0) ξ| ≤ 2 * ε' := by
    intro ξ hξ
    have h1 := hF0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ξ hξ
    have h2 := hF0 (1 - 0) ⟨by norm_num, by norm_num⟩ ξ hξ
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (F (1 - t) ξ) (F 0 ξ) (F (1 - 0) ξ)]
  refine (energy_close hS (hF t ht') (hF 0 h0) (hFc _ ht') (hFc _ h0) hbound).trans ?_
  have hV : 0 ≤ volume.real S := measureReal_nonneg
  have h2 : 2 * ε' * (volume.real S + 1) = ε := by
    simp only [ε']
    field_simp
  nlinarith

end SigmaModel
