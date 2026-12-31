module

public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import SigmaModel.Proofs.Bg.Sphere.Moderate.Bilinear
public import SigmaModel.Proofs.Bg.Sphere.Moderate.Derivative
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Local differentiation for ModerateRatio

The weight and score at L2740–L2760 give an integrable local majorant.


-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.Bg.ModerateSpinProof

section Weight

variable {V W Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Ω]
  {μ : Measure Ω} {U : Set V} {p : V → Ω → ℝ} {S : V → Ω → V →L[ℝ] ℝ}

omit [MeasurableSpace Ω] in
private theorem weightGrowth
    (hp : ∀ v ∈ U, ∀ z, 0 ≤ p v z)
    (hd : ∀ v ∈ U, ∀ z, HasFDerivAt (p · z) (p v z • S v z) v)
    {K : ℝ} (hS : ∀ v ∈ U, ∀ z, ‖S v z‖ ≤ K) {v₀ v : V} {δ : ℝ}
    (hball : Metric.ball v₀ δ ⊆ U) (hδ : δ ≤ 1) (hv : v ∈ Metric.ball v₀ δ) (z : Ω) :
    p v z ≤ p v₀ z * Real.exp K := by
  have hK := (norm_nonneg _).trans (hS v (hball hv) z)
  have hv₀ : v₀ ∈ Metric.ball v₀ δ := Metric.mem_ball_self (Metric.pos_of_mem_ball hv)
  have hv' : ‖v - v₀‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hv).le.trans hδ
  let γ : ℝ → V := fun s => v₀ + s • (v - v₀)
  have hγ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ U :=
    hball ((convex_ball v₀ δ).add_smul_sub_mem hv₀ hv hs)
  have hγd (s : ℝ) : HasDerivAt γ (v - v₀) s := by
    simpa [γ] using ((hasDerivAt_id s).smul_const (v - v₀)).const_add v₀
  have hpd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => p (γ s) z) (p (γ s) z * S (γ s) z (v - v₀)) s :=
    (hd _ (hγ s hs) z).comp_hasDerivAt s (hγd s)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s => p (γ s) z) (f' := fun s => p (γ s) z * S (γ s) z (v - v₀))
    (δ := p v₀ z) (K := K) (ε := 0) (a := 0) (b := 1)
    (fun s hs => (hpd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hpd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [γ, abs_of_nonneg (hp v₀ (hball hv₀) z)])
    (fun s hs => by
      rw [norm_mul, add_zero, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        _ ≤ ‖S (γ s) z‖ * ‖v - v₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * 1 := mul_le_mul (hS _ (hγ s (Ico_subset_Icc_self hs)) z) hv'
          (norm_nonneg _) hK
        _ = K := mul_one K)
    1 (by simp)
  rw [gronwallBound_ε0] at h
  simpa [γ] using (le_abs_self _).trans h

/-- Sectional measurability of the derivative of a smooth family. -/
theorem aeMeasurableFDeriv [FiniteDimensional ℝ V] {G : V → Ω → W}
    (hU : IsOpen U) (hG : ∀ v ∈ U, AEStronglyMeasurable (G v) μ)
    (hs : ∀ z, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (G · z) U)
    {v : V} (hv : v ∈ U) :
    AEStronglyMeasurable (fun z => fderiv ℝ (G · z) v) μ := by
  have hj := IteratedFDerivMeasurable.proof μ 1 U G hU hG
    (.of_forall fun z => (hs z).of_le (by simp)) v hv 1 le_rfl
  refine ((continuousMultilinearCurryFin1 ℝ V W).continuous.comp_aestronglyMeasurable hj).congr
    (.of_forall fun z => ?_)
  ext w
  exact iteratedFDeriv_one_apply (fun _ => w)

private theorem integrableWeighted {q : Ω → ℝ} {G : Ω → W} {A : ℝ}
    (hq : Integrable q μ) (hq₀ : ∀ z, 0 ≤ q z) (hm : AEStronglyMeasurable G μ)
    (hG : ∀ z, ‖G z‖ ≤ A) :
    Integrable (fun z => q z • G z) μ := by
  refine (hq.mul_const A).mono' (hq.aestronglyMeasurable.smul hm) (.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hq₀ z)]
  exact mul_le_mul_of_nonneg_left (hG z) (hq₀ z)

/-- Differentiate an unnormalised integral using the bound from the score. -/
theorem hasFDerivAtWeightedIntegral
    {G : V → Ω → W} {L : V → Ω → V →L[ℝ] W} {v₀ : V}
    (hU : IsOpen U) (hv₀ : v₀ ∈ U)
    (hp : ∀ v ∈ U, ∀ z, 0 ≤ p v z) (hi : ∀ v ∈ U, Integrable (p v) μ)
    (hd : ∀ v ∈ U, ∀ z, HasFDerivAt (p · z) (p v z • S v z) v)
    {K A B : ℝ} (hS : ∀ v ∈ U, ∀ z, ‖S v z‖ ≤ K)
    (hG : ∀ v ∈ U, ∀ z, ‖G v z‖ ≤ A) (hL : ∀ v ∈ U, ∀ z, ‖L v z‖ ≤ B)
    (hmG : ∀ v ∈ U, AEStronglyMeasurable (G v) μ) (hmL : AEStronglyMeasurable (L v₀) μ)
    (hder : ∀ v ∈ U, ∀ z, HasFDerivAt (fun y => p y z • G y z) (p v z • L v z) v) :
    HasFDerivAt (fun v => ∫ z, p v z • G v z ∂μ) (∫ z, p v₀ z • L v₀ z ∂μ) v₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU v₀ hv₀
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hsub : Metric.ball v₀ δ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball v₀ δ) (F' := fun v z => p v z • L v z)
    (bound := fun z => p v₀ z * Real.exp K * B) (Metric.ball_mem_nhds _ hδ) ?_
    (integrableWeighted (hi v₀ hv₀) (hp v₀ hv₀) (hmG v₀ hv₀) (hG v₀ hv₀))
    ((hi v₀ hv₀).aestronglyMeasurable.smul hmL) ?_
    (((hi v₀ hv₀).mul_const _).mul_const _) ?_
  · filter_upwards [hU.mem_nhds hv₀] with v hv
    exact (hi v hv).aestronglyMeasurable.smul (hmG v hv)
  · refine .of_forall fun z v hv => ?_
    rw [norm_smul, Real.norm_of_nonneg (hp v (hsub hv) z)]
    exact mul_le_mul (weightGrowth hp hd hS hsub (min_le_right _ _) hv z)
      (hL v (hsub hv) z) (norm_nonneg _) (mul_nonneg (hp v₀ hv₀ z) (Real.exp_pos _).le)
  · exact .of_forall fun z v hv => hder v (hsub hv) z

end Weight

section Family

universe uV uW

variable {T O : Type*} {V : T → Type uV} {Ω : T → Type*}
  [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
  [∀ t, MeasurableSpace (Ω t)]
  {b : T → ℝ} {U : ∀ t, Set (V t)} {μ : ∀ t, Measure (Ω t)}
  {p : O → ∀ t, V t → Ω t → ℝ} {S : O → ∀ t, V t → Ω t → V t →L[ℝ] ℝ}
  {W : T → Type uW} [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]

private def SectionModerate (G : O → ∀ t, V t → Ω t → W t) : Prop :=
  ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
    (fun o a v => G o a.1 v a.2) ∧
  ∀ o t v, v ∈ U t → AEStronglyMeasurable (G o t v) (μ t)

private noncomputable def tilted (G : O → ∀ t, V t → Ω t → W t)
    (S : O → ∀ t, V t → Ω t → V t →L[ℝ] ℝ) (o : O) (t : T) (v : V t) (z : Ω t) :
    V t →L[ℝ] W t :=
  fderiv ℝ (G o t · z) v + (S o t v z).smulRight (G o t v z)

private theorem moderateAdd {G H : O → ∀ t, V t → W t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hG : ModerateAmbient b U G) (hH : ModerateAmbient b U H) :
    ModerateAmbient b U (fun o t v => G o t v + H o t v) := by
  refine ⟨fun o t => (hG.1 o t).add (hH.1 o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := hG.2 r
  obtain ⟨f, hf⟩ := hH.2 r
  refine ⟨max e f, fun o => ?_⟩
  obtain ⟨C, hC, hCG⟩ := he o
  obtain ⟨D, hD, hDH⟩ := hf o
  refine ⟨C + D, add_pos hC hD, fun t v hv => ?_⟩
  have hg := ((hG.1 o t) v hv).of_le (show (r : WithTop ENat) ≤ ↑(⊤ : ENat) by simp)
  have hh := ((hH.1 o t) v hv).of_le (show (r : WithTop ENat) ≤ ↑(⊤ : ENat) by simp)
  change ‖iteratedFDerivWithin ℝ r (G o t + H o t) (U t) v‖ ≤ _
  rw [iteratedFDerivWithin_add_apply hg hh (hU t).uniqueDiffOn hv, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hCG t v hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hb t) (le_max_left _ _)) hC.le))
    ((hDH t v hv).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hb t) (le_max_right _ _)) hD.le)))

private theorem sectionTilt [∀ t, FiniteDimensional ℝ (V t)]
    {G : O → ∀ t, V t → Ω t → W t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hG : SectionModerate (b := b) (U := U) (μ := μ) G)
    (hS : SectionModerate (b := b) (U := U) (μ := μ) S) :
    SectionModerate (b := b) (U := U) (μ := μ) (tilted G S) := by
  have hD := ((ModerateDerivative.proof (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
    (fun a => hb a.1) (fun a => hU a.1) (fun o a v => G o a.1 v a.2)).mp hG.1).2.2
  have hB := ModerateBilinear.proof (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
    (fun a => hb a.1) (fun a => hU a.1)
    (fun o a v => S o a.1 v a.2) (fun o a v => G o a.1 v a.2)
    (fun a => ContinuousLinearMap.smulRightL ℝ (V a.1) (W a.1))
    hS.1 hG.1 (fun _ => ContinuousLinearMap.norm_smulRightL_le)
  refine ⟨moderateAdd (fun a : Σ t, Ω t => hb a.1) (fun a => hU a.1) hD hB, ?_⟩
  intro o t v hv
  have hm := aeMeasurableFDeriv (hU t) (fun y hy => hG.2 o t y hy)
    (fun z => hG.1.1 o ⟨t, z⟩) hv
  exact hm.add ((ContinuousLinearMap.smulRightL ℝ (V t) (W t)).continuous₂
    |>.comp_aestronglyMeasurable₂ (hS.2 o t v hv) (hG.2 o t v hv))

private theorem orderZero {G : O → ∀ t, V t → Ω t → W t}
    (hG : SectionModerate (b := b) (U := U) (μ := μ) G) :
    ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t, ∀ z, ‖G o t v z‖ ≤ C * b t ^ e := by
  obtain ⟨e, he⟩ := hG.1.2 0
  exact ⟨e, fun o => by
    obtain ⟨C, hC, h⟩ := he o
    exact ⟨C, hC, fun t v hv z => by simpa using h ⟨t, z⟩ v hv⟩⟩

private noncomputable def weightedIntegral (p : O → ∀ t, V t → Ω t → ℝ)
    (μ : ∀ t, Measure (Ω t)) (G : O → ∀ t, V t → Ω t → W t) (o : O) (t : T) (v : V t) :
    W t :=
  ∫ z, p o t v z • G o t v z ∂μ t

private theorem weightedDerivative [∀ t, FiniteDimensional ℝ (V t)]
    {G : O → ∀ t, V t → Ω t → W t}
    (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
      ∀ z, HasFDerivAt (p o t · z) (p o t v z • S o t v z) v)
    (hS : SectionModerate (b := b) (U := U) (μ := μ) S)
    (hG : SectionModerate (b := b) (U := U) (μ := μ) G)
    (hL : SectionModerate (b := b) (U := U) (μ := μ) (tilted G S))
    (o : O) (t : T) (v : V t) (hv : v ∈ U t) :
    HasFDerivAt (weightedIntegral p μ G o t) (weightedIntegral p μ (tilted G S) o t v) v := by
  obtain ⟨_, hK⟩ := orderZero hS
  obtain ⟨_, hA⟩ := orderZero hG
  obtain ⟨_, hB⟩ := orderZero hL
  obtain ⟨_, _, hK⟩ := hK o
  obtain ⟨_, _, hA⟩ := hA o
  obtain ⟨_, _, hB⟩ := hB o
  refine hasFDerivAtWeightedIntegral (hU t) hv (fun y hy => (hp o t y hy).1)
    (fun y hy => (hp o t y hy).2.1) (fun y hy => (hp o t y hy).2.2)
    (hK t) (hA t) (hB t) (fun y hy => hG.2 o t y hy) (hL.2 o t v hv) ?_
  intro y hy z
  have hg := (((hG.1.1 o ⟨t, z⟩).contDiffAt ((hU t).mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  refine (((hp o t y hy).2.2 z).smul hg).congr_fderiv ?_
  ext w
  simp [tilted, smul_add, smul_smul, add_comm]

private def RelativeJet (p : O → ∀ t, V t → Ω t → ℝ) (r : ℕ)
    (G : O → ∀ t, V t → W t) : Prop :=
  (∀ o t, ContDiffOn ℝ r (G o t) (U t)) ∧
  ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
    ‖iteratedFDerivWithin ℝ r (G o t) (U t) v‖ ≤ C * b t ^ e * ∫ z, p o t v z ∂μ t

private theorem weightedZero [∀ t, FiniteDimensional ℝ (V t)]
    {G : O → ∀ t, V t → Ω t → W t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
      ∀ z, HasFDerivAt (p o t · z) (p o t v z • S o t v z) v)
    (hS : SectionModerate (b := b) (U := U) (μ := μ) S)
    (hG : SectionModerate (b := b) (U := U) (μ := μ) G) :
    RelativeJet (b := b) (U := U) (μ := μ) p 0 (weightedIntegral p μ G) := by
  have hL := sectionTilt hb hU hG hS
  refine ⟨fun o t => contDiffOn_zero.2 fun v hv =>
    (weightedDerivative hU hp hS hG hL o t v hv).continuousAt.continuousWithinAt, ?_⟩
  obtain ⟨e, he⟩ := orderZero hG
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  refine ⟨C, hC, fun t v hv => ?_⟩
  rw [norm_iteratedFDerivWithin_zero]
  obtain ⟨hn, hi, _⟩ := hp o t v hv
  calc
    ‖weightedIntegral p μ G o t v‖ ≤ ∫ z, p o t v z * (C * b t ^ e) ∂μ t := by
      refine norm_integral_le_of_norm_le (hi.mul_const _) (.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hn z)]
      exact mul_le_mul_of_nonneg_left (h t v hv z) (hn z)
    _ = _ := by rw [integral_mul_const, mul_comm]

private theorem weightedSucc [∀ t, FiniteDimensional ℝ (V t)]
    {G : O → ∀ t, V t → Ω t → W t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
      ∀ z, HasFDerivAt (p o t · z) (p o t v z • S o t v z) v)
    (hS : SectionModerate (b := b) (U := U) (μ := μ) S)
    (hG : SectionModerate (b := b) (U := U) (μ := μ) G) {r : ℕ}
    (hr : RelativeJet (b := b) (U := U) (μ := μ) p r (weightedIntegral p μ (tilted G S))) :
    RelativeJet (b := b) (U := U) (μ := μ) p (r + 1) (weightedIntegral p μ G) := by
  have hder := weightedDerivative hU hp hS hG (sectionTilt hb hU hG hS)
  refine ⟨fun o t => ?_, ?_⟩
  · rw [Nat.cast_succ]
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hU t).uniqueDiffOn).2
      ⟨by simp, _, hr.1 o t, fun v hv => (hder o t v hv).hasFDerivWithinAt⟩
  · obtain ⟨e, he⟩ := hr.2
    refine ⟨e, fun o => ?_⟩
    obtain ⟨C, hC, h⟩ := he o
    refine ⟨C, hC, fun t v hv => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin (hU t).uniqueDiffOn hv,
      iteratedFDerivWithin_congr (fun y hy => by
        rw [fderivWithin_of_isOpen (hU t) hy, (hder o t y hy).fderiv]) hv]
    exact h t v hv

/-- Smooth weighted integrals with each jet bounded relative to the total mass. -/
theorem weightedIntegralJets [∀ t, FiniteDimensional ℝ (V t)]
    {G : O → ∀ t, V t → Ω t → W t}
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
      ∀ z, HasFDerivAt (p o t · z) (p o t v z • S o t v z) v)
    (hS : ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
      (fun o a v => S o a.1 v a.2))
    (hmS : ∀ o t v, v ∈ U t → AEStronglyMeasurable (S o t v) (μ t))
    (hG : ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
      (fun o a v => G o a.1 v a.2))
    (hmG : ∀ o t v, v ∈ U t → AEStronglyMeasurable (G o t v) (μ t)) :
    (∀ o t, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fun v => ∫ z, p o t v z • G o t v z ∂μ t) (U t)) ∧
    ∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
      ‖iteratedFDerivWithin ℝ r (fun y => ∫ z, p o t y z • G o t y z ∂μ t) (U t) v‖ ≤
        C * b t ^ e * ∫ z, p o t v z ∂μ t := by
  have hs : SectionModerate (b := b) (U := U) (μ := μ) S := ⟨hS, hmS⟩
  have hg : SectionModerate (b := b) (U := U) (μ := μ) G := ⟨hG, hmG⟩
  have hall (r : ℕ) : ∀ {X : T → Type (max uV uW)}
      [∀ t, NormedAddCommGroup (X t)] [∀ t, NormedSpace ℝ (X t)]
      {H : O → ∀ t, V t → Ω t → X t},
      SectionModerate (b := b) (U := U) (μ := μ) H →
      RelativeJet (b := b) (U := U) (μ := μ) p r (weightedIntegral p μ H) := by
    induction r with
    | zero => exact fun hH => weightedZero hb hU hp hs hH
    | succ r ih =>
      intro X _ _ H hH
      exact weightedSucc hb hU hp hs hH (ih (sectionTilt hb hU hH hs))
  have hj (r : ℕ) : RelativeJet (b := b) (U := U) (μ := μ) p r (weightedIntegral p μ G) := by
    cases r with
    | zero => exact weightedZero hb hU hp hs hg
    | succ r => exact weightedSucc hb hU hp hs hg (hall r (sectionTilt hb hU hg hs))
  exact ⟨fun o t => contDiffOn_infty.2 fun r => (hj r).1 o t, fun r => (hj r).2⟩

omit [∀ t, MeasurableSpace (Ω t)] in
/-- A constant real test has uniformly bounded jets. -/
theorem moderateOne :
    ModerateAmbient (O := O) (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
      (fun _ _ _ => (1 : ℝ)) := by
  refine ⟨fun _ _ => contDiffOn_const, fun r => ⟨0, fun _ => ⟨1, one_pos, ?_⟩⟩⟩
  intro a v hv
  cases r with
  | zero => simp
  | succ r => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero r)]

/-- The derivative of the mass is the score integral. -/
theorem hasFDerivAtWeightMass [∀ t, FiniteDimensional ℝ (V t)]
    (hb : ∀ t, 1 ≤ b t) (hU : ∀ t, IsOpen (U t))
    (hp : ∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
      ∀ z, HasFDerivAt (p o t · z) (p o t v z • S o t v z) v)
    (hS : ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
      (fun o a v => S o a.1 v a.2))
    (hmS : ∀ o t v, v ∈ U t → AEStronglyMeasurable (S o t v) (μ t))
    (o : O) (t : T) (v : V t) (hv : v ∈ U t) :
    HasFDerivAt (fun y => ∫ z, p o t y z ∂μ t) (∫ z, p o t v z • S o t v z ∂μ t) v := by
  have hg : SectionModerate (O := O) (b := b) (U := U) (μ := μ)
      (fun _ _ _ _ => (1 : ℝ)) :=
    ⟨moderateOne, fun _ _ _ _ => aestronglyMeasurable_const⟩
  have hs : SectionModerate (b := b) (U := U) (μ := μ) S := ⟨hS, hmS⟩
  have h := weightedDerivative hU hp hs hg (sectionTilt hb hU hg hs) o t v hv
  have htilt (z : Ω t) : tilted (fun _ _ _ _ => (1 : ℝ)) S o t v z = S o t v z := by
    ext w
    simp [tilted]
  have he : weightedIntegral p μ (fun _ _ _ _ => (1 : ℝ)) o t =
      (fun y => ∫ z, p o t y z ∂μ t) := by
    funext y
    simp [weightedIntegral, smul_eq_mul]
  rw [he] at h
  simpa [weightedIntegral, htilt] using h

end Family

end SigmaModel.Bg.ModerateSpinProof
