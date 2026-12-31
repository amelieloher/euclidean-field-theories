module

public import SigmaModel.Statements.Euclid.TreeRecursion
public import SigmaModel.Statements.Euclid.Response
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Propagator.Exists
public import SigmaModel.Proofs.Euclid.Propagator.Bound
public import SigmaModel.Proofs.Euclid.Recursion.Source
public import SigmaModel.Proofs.Euclid.Recursion.Calculus
public import SigmaModel.Proofs.Euclid.Recursion.Time

/-!
# EuclidResponseMoment
P2:L2627–2635. Induction on remaining labels, with the linearized force
included in the propagator and the fixed base law invariant.
-/

public section

open MeasureTheory Finset Filter
open scoped NNReal ENNReal

namespace SigmaModel

noncomputable section

namespace EuclidRecursion

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
variable [Fintype κ] [DecidableEq κ] {d : ℕ}

omit [PseudoMetricSpace ι] in
/-- Jet bounds transported through a measure-preserving map. -/
theorem stationary_jet {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {b : ℝ} {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {θ : κ → ℝ}
    {P : Ω → EuclidCoords ι d} {m : ℕ} {q : ℝ≥0}
    {A : List κ → List ι → ℝ}
    (hP : MeasurePreserving P ν (euclidLaw b (W θ)))
    (hA : EuclidJetBound b W θ m q A)
    (D : List κ) (C : List (EuclidCoord ι d))
    (h1 : 1 ≤ D.length + C.length) (hm : D.length + C.length ≤ m) :
    MemLp (fun z => euclidJet W D C θ (P z)) (↑q) ν ∧
      euclidLp ν q (fun z => euclidJet W D C θ (P z)) ≤ A D (C.map Prod.fst) := by
  obtain ⟨hf, hb⟩ := hA.2.2 D C h1 hm
  refine ⟨hf.comp_measurePreserving hP, ?_⟩
  unfold euclidLp
  rw [show (fun z => euclidJet W D C θ (P z)) = euclidJet W D C θ ∘ P by rfl,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hP]
  exact hb

omit [DecidableEq ι] [PseudoMetricSpace ι] in
/-- Integrating one source component sum with the scalar propagator bounds. -/
private theorem propagate_source {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (p : ℝ≥0) (hp : 1 ≤ p) (G : Ω → EuclidCoord ι d → ℝ)
    (f : EuclidCoord ι d → Ω → ℝ) (Q : ι → ℝ) (a : ι → ℝ)
    (hG : ∀ e, Measurable (fun z => G z e))
    (ha : ∀ y, 0 ≤ a y) (hGa : ∀ z e, |G z e| ≤ a e.1)
    (hf : ∀ e, MemLp (f e) (↑p) ν ∧ euclidLp ν p (f e) ≤ Q e.1) :
    MemLp (fun z => ∑ e, G z e * f e z) (↑p) ν ∧
      euclidLp ν p (fun z => ∑ e, G z e * f e z) ≤ ∑ e : EuclidCoord ι d, a e.1 * Q e.1 := by
  exact moment_sum _ _ _ _ hp fun e _ =>
    propagated_moment p _ _ _ _ (ha _) (hG e) (fun z => hGa z e) (hf e)

private theorem response_induction
    (hn : EuclidNormalize.Stmt) (hi : EuclidFlowInvariant.Stmt)
    (he : EuclidPropagatorExists.Stmt) (hg : EuclidPropagatorBound.Stmt)
    (hd : EuclidParamDuhamel.Stmt) (hu : EuclidParamUniformMoments.Stmt)
    (γ a M b : ℝ) (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (N : EuclidNoise ι d) (X : EuclidParamFlow κ N)
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) :
    letI := N.space
    ∀ θ ∈ U, ∀ B : ι → ι → ℝ, EuclidRange (W θ) B a M →
      ∀ (m : ℕ) (label : Fin (m+1) → κ) (A : List κ → List ι → ℝ),
        EuclidJetBound b W θ (m+1) (2 * ((m+1 : ℕ) : ℝ≥0)) A →
        ∀ (r : ℕ) (J : Finset (Fin (m+1))), J.Nonempty → J.card ≤ m → J.card ≤ r →
          ∀ t c, 0 ≤ t →
            let ν := (euclidLaw b (W θ)).prod N.law
            let f := fun z : EuclidCoords ι d × N.Ω =>
              euclidParamPartial (fun u => X u z.2 z.1 t c) (J.toList.map label) θ
            MemLp f (↑(responseP m J)) ν ∧
            euclidLp ν (responseP m J) f ≤
              euclidResponseMajorant d label (euclidKernel γ a M) A r J c.1 := by
  dsimp only
  intro θ hθ B hB m label A hA r
  let := N.space
  let μ := euclidLaw b (W θ)
  let ν := μ.prod N.law
  let Z := EuclidCoords ι d × N.Ω
  let K : ι → ι → ℝ := euclidKernel γ a M
  have hpot := hW.2.1 θ hθ
  let : IsProbabilityMeasure N.law := hN.1
  let : IsProbabilityMeasure μ := (hn d γ b (W θ) hb hpot).2.2.1
  let : IsProbabilityMeasure ν := inferInstance
  have hxθ := hX.2.1 θ hθ
  have hmeasX : ∀ u, Measurable (fun p : ℝ × Z => X u p.2.2 p.2.1 (max p.1 0)) := by
    intro u
    exact hX.1.comp (show Measurable (fun p : ℝ × Z =>
      (u, p.2.2, p.2.1, max p.1 0)) by dsimp [Z]; fun_prop)
  have hmeasG : Measurable (Function.uncurry (fun p : N.Ω × EuclidCoords ι d =>
      X θ p.1 p.2)) := hxθ.1.comp (show Measurable
        (fun p : (N.Ω × EuclidCoords ι d) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)
  obtain ⟨G,hG⟩ := he d γ (W θ) (fun p : N.Ω × EuclidCoords ι d => X θ p.1 p.2)
    hpot hmeasG (fun p => (hxθ.2 p.1 p.2).1)
  obtain ⟨ε,hε,hεU,hMom⟩ := hu d γ b U W N X hb hN hW hX θ hθ
  have hθball : θ ∈ Metric.ball θ ε := Metric.mem_ball_self hε
  have hstat (s : ℝ) (hs : 0 ≤ s) : MeasurePreserving
      (fun z : Z => X θ z.2 z.1 s) ν μ :=
    ⟨hxθ.1.comp (show Measurable (fun z : Z => (z.2,z.1,s)) by fun_prop),
      hi d γ b (W θ) N (X θ) hb hN hpot hxθ s hs⟩
  induction r with
  | zero =>
    intro J hJ hm hr
    have := hJ.card_pos
    omega
  | succ r ih =>
    intro J hJ hm hr t c ht
    let p := responseP m J
    let F : Z → ℝ := fun z =>
      euclidParamPartial (fun u => X u z.2 z.1 t c) (J.toList.map label) θ
    change MemLp F (↑p) ν ∧ euclidLp ν p F ≤ _
    have hp : 1 < p := responseP_gt_one hJ hm
    obtain ⟨C, hC, hC'⟩ := hMom (J.toList.map label) (max p 2) (le_max_right _ _)
    have hFp : MemLp F (↑p) ν :=
      (hC' θ hθball t c ht).1.mono_exponent (by exact_mod_cast le_max_left p 2)
    refine ⟨hFp, ?_⟩
    let P (s : ℝ) (z : Z) (u : κ → ℝ) := X u z.2 z.1 (max s 0)
    let S (s : ℝ) (e : EuclidCoord ι d) (z : Z) :=
      euclidResponseSource W (P s z) label J θ e
    let H (s : ℝ) (z : Z) := ∑ e, G (z.2,z.1) t s c e * S s e z
    let Q := forceMajorant d label K A r J
    have hsource (s : ℝ) (hs : 0 ≤ s) (e : EuclidCoord ι d) :
        MemLp (S s e) (↑p) ν ∧ euclidLp ν p (S s e) ≤ Q e.1 := by
      apply source_moment W θ label A (P s) K r J hJ hm e
      · intro D C h1 h2
        simpa only [P, max_eq_left hs] using stationary_jet (hstat s hs) hA D C h1 h2
      · intro E hEsub hE hlt e
        have hEm : E.card ≤ m := by omega
        have hEr : E.card ≤ r := by omega
        simpa only [P, max_eq_left hs] using ih E hE hEm hEr s e hs
    have hFmeas : Measurable F := by
      exact partial_measurable hW.1.1 (fun u (z : Z) => X u z.2 z.1 t c)
        (fun u _ => (measurable_pi_apply _).comp (hX.1.comp (show Measurable
          (fun z : Z => (u,z.2,z.1,t)) by dsimp [Z]; fun_prop)))
        (fun z => contDiffOn_pi.mp (hX.2.2 z.2 z.1 t ht) c) _ _ hθ
    have hGmeas (e : EuclidCoord ι d) :
        Measurable (fun p : ℝ × Z => G (p.2.2,p.2.1) t p.1 c e) := by
      exact (measurable_pi_apply e).comp ((measurable_pi_apply c).comp
        (hG.1.comp (show Measurable (fun p : ℝ × Z =>
          ((p.2.2,p.2.1),t,p.1)) by dsimp [Z]; fun_prop)))
    have hHmeas : Measurable (Function.uncurry H) := by
      apply Finset.measurable_sum
      intro e _
      apply Measurable.mul (hGmeas e)
      exact source_measurable hW.1 hθ (fun p : ℝ × Z => P p.1 p.2)
        (fun u _ => hmeasX u) (fun z => hX.2.2 z.2.2 z.2.1 _ (le_max_right _ _))
        label J e
    let R := ∑ e : EuclidCoord ι d,
      Real.exp (-euclidRate γ a M * dist c.1 e.1) * Q e.1
    have hsec (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
        MemLp (H s) (↑p) ν ∧
          euclidLp ν p (H s) ≤ Real.exp (-γ * (t-s) / 2) * R := by
      have h := propagate_source p hp.le (fun z e => G (z.2,z.1) t s c e)
        (S s) Q
        (fun y => Real.exp (-γ * (t-s) / 2 - euclidRate γ a M * dist c.1 y))
        (fun e => (hGmeas e).comp (measurable_const.prodMk measurable_id))
        (fun y => (Real.exp_pos _).le)
        (fun z e => scalar_propagator hg hpot hB hG (z.2,z.1) s t hst c e)
        (hsource s hs)
      refine ⟨h.1, h.2.trans_eq ?_⟩
      simp only [R, mul_sum]
      apply sum_congr rfl
      intro e _
      rw [← mul_assoc, ← Real.exp_add]
      simp only [sub_eq_add_neg, neg_mul]
    have hR : 0 ≤ R := by
      apply sum_nonneg
      intro e _
      exact mul_nonneg (Real.exp_pos _).le
        (ENNReal.toReal_nonneg.trans (hsource 0 le_rfl e).2)
    let ρ := volume.restrict (Set.Ioc 0 t)
    have hCint : Integrable (fun s => Real.exp (-γ * (t-s) / 2) * R) ρ :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t).1
    have hdom : ∀ᵐ z ∂ν, |F z| ≤ ∫ s, |H s z| ∂ρ := by
      apply Filter.Eventually.of_forall
      intro z
      have h := hd d γ b U W N X hb hN hW hX θ hθ G hG (m+1) label J hJ
        z.2 z.1 t c ht
      rw [show F z = _ from h.2, abs_neg, intervalIntegral.integral_of_le ht]
      have heq : (fun s => ∑ e, G (z.2,z.1) t s c e *
          euclidResponseSource W (fun u => X u z.2 z.1 s) label J θ e) =ᵐ[ρ]
          fun s => H s z := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simp [H, S, P, max_eq_left hs.1.le]
      rw [integral_congr_ae heq]
      exact abs_integral_le_integral_abs
    have hmain := integral_moment_bound (μ := ν) (ρ := ρ) p hp F H
      (fun s => Real.exp (-γ * (t-s) / 2) * R) hFmeas hHmeas hFp hCint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hsec s hs.1.le hs.2) hdom
    refine hmain.trans ?_
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ht]
    apply (mul_le_mul_of_nonneg_right (time_decay_integral hpot.1) hR).trans_eq
    rw [response_eq_force]
    simp only [R, euclidKernel, mul_sum, mul_assoc]
    rfl

end EuclidRecursion

theorem EuclidResponseMoment.proof_of
    (hi : EuclidFlowInvariant.Stmt) (hd : EuclidParamDuhamel.Stmt)
    (hu : EuclidParamUniformMoments.Stmt) :
    EuclidResponseMoment.Stmt := by
  intro ι κ _ _ _ _ _ d γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA J r hJ hm hr
  simpa only [EuclidRecursion.responseP] using EuclidRecursion.response_induction
    EuclidNormalize.proof hi EuclidPropagatorExists.proof EuclidPropagatorBound.proof hd hu
    γ a M b U W N X hb hN hW hX θ hθ B hB m label A hA r J hJ hm hr

end

end SigmaModel
