module

public import SigmaModel.Statements.Gap.SplitGrad
public import SigmaModel.Statements.Grad.InitialAssembly
public import SigmaModel.Statements.Grad.Metric
public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Gap.GradCosts
public import SigmaModel.Proofs.Gap.ChainScale
public import SigmaModel.Proofs.Gap.GradProjected
public import SigmaModel.Proofs.Gap.GradStepData
public import SigmaModel.Proofs.Gap.ChainInitial

/-!
# The projection on every step of the chain, from `GradStepProject.Stmt`
P2:L3364–3392, L3516–3524, L3575–3602.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- Quotients of the gradient products are the multipliers. P2:L3467–3474. -/
theorem Gap.chainProduct_succ {s : Schedule} {hs : s.Valid} (D : Chain s hs) (φ : ℝ → ℝ) {E : ℝ}
    (hE : 0 ≤ E) (hL : 0 < s.L) (hb : ∀ i : Fin s.J, 0 < D.b i.val)
    (hl : ∀ i : Fin s.J, 1/2 ≤ lambda s.n (D.b i.val) (chainTrace D φ i)) (i : Fin s.J) :
    chainProduct D φ E (i.val+1)/chainProduct D φ E i.val =
      multiplier s.n s.L (D.b i.val) (chainTrace D φ i) E := by
  have hL' : (0:ℝ) < s.L := by exact_mod_cast hL
  have hm : ∀ j : ℕ, 0 < chainMultiplier D φ E j := by
    intro j
    unfold chainMultiplier
    split_ifs with hj
    · have h1 := hl ⟨j,hj⟩
      have h2 := hb ⟨j,hj⟩
      dsimp only at h1 h2
      unfold multiplier
      have h3 : 0 ≤ E*D.b (j:ℤ)^(-(5/4:ℝ)) := mul_nonneg hE (Real.rpow_nonneg h2.le _)
      exact mul_pos (by positivity) (by linarith)
    · exact one_pos
  have hp : 0 < chainProduct D φ E i.val := by
    unfold chainProduct multiplierProduct
    exact Finset.prod_pos fun j _ => hm j
  rw [div_eq_iff hp.ne']
  unfold chainProduct multiplierProduct
  rw [Finset.prod_range_succ,mul_comm]
  congr 1
  unfold chainMultiplier
  rw [dite_eq_left i.isLt]

/-- The weight estimates on one chain. P2:L3207–3224. -/
def Gap.WeightsOn {s : Schedule} {hs : s.Valid} (D : Chain s hs) (φ : ℝ → ℝ) (aW BW Ct : ℝ) :
    Prop :=
  (∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
    (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|chainWeights D φ ref i x y| ≤ BW) ∧
    ∀ x, 3/4 ≤ rowMass (chainWeights D φ ref i) x ∧
      rowMass (chainWeights D φ ref i) x ≤ 5/4) ∧
  (∀ i : Fin s.J, 0 ≤ chainTrace D φ i ∧ chainTrace D φ i ≤ Ct ∧
    1/2 ≤ lambda s.n (D.b i.val) (chainTrace D φ i)) ∧
  ∀ ref (i : Fin s.J), let g := s.grid hs ref i
    GradWeightTransport g s.n (D.b i.val) (chainTrace D φ i)
      (g.P φ (D.incoming ref i).K) (g.C φ (D.incoming ref i).K)
      (chainWeights D φ ref i.castSucc) (chainWeights D φ ref i.succ)

/-- The metric clause from the weights and `GradMetricEquivalence.Stmt`. P2:L3364–3392. -/
theorem Gap.metricClause_of {n L : ℕ} {r : Del.Rules n L} {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs} {aW BW Ct Cm : ℝ}
    (hw : Gap.WeightsOn D r.φ aW BW Ct) (hCm : 0 < Cm)
    (met : ∀ (R n : ℕ) [NeZero R], 3 ≤ R → ∀ W : Matrix (Site R R) (Site R R) ℝ,
      (∀ x, ∑ y, Real.exp (aW * siteDist x y) * |W x y| ≤ BW) →
      (∀ x, 3/4 ≤ rowMass W x ∧ rowMass W x ≤ 5/4) →
      ∀ q ∈ chart r.t.τ, ∀ v : Site R R → Amb n, Tangent q v →
        (3/4-Cm*r.t.τ^2)*countSq v ≤ metric r.Kvel W q v ∧
        metric r.Kvel W q v ≤ (5/4+Cm*r.t.τ^2+16*r.Kvel+(2*r.t.τ)^Compact.p)*countSq v ∧
        countSq v / 2 ≤ metric r.Kvel W q v)
    (hτ0 : 0 < r.t.τ) (hτ1 : r.t.τ < 1)
    (hmB : r.metricBound = 5/4+Cm+16*r.Kvel+2^Compact.p) : Gap.MetricClause r D := by
  intro i
  have := (r.schedule H β R).levelNeZero hs false i
  intro q hq v hv W
  obtain ⟨hw1,hw2⟩ := hw.1 false i
  obtain ⟨-,m2,m3⟩ := met _ _ (hs.2.2.2.2.2.2.2.2.1 false i (by omega)) W hw1 hw2 q hq v hv
  refine ⟨m3,m2.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · rw [hmB]
    have e1 : (2*r.t.τ)^Compact.p ≤ 2^Compact.p :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [Compact.p])
    have e2 : r.t.τ^2 ≤ 1 := by nlinarith
    have e3 : Cm*r.t.τ^2 ≤ Cm*1 := mul_le_mul_of_nonneg_left e2 hCm.le
    linarith
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The conclusion of `GradStepProject.Stmt` with fixed constants. -/
def Gap.ProjectAt (d L : ℕ) (φ : ℝ → ℝ) (c B a csp M' p Cc ac Ch ch vh M₀ : ℝ) (Ader : ℕ → ℝ)
    (j : ℕ) (tests : Tests) (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
    (C α c₀ cPath u₀ : ℝ) (P sStar : ℕ) (aW BW Ctrace Kvel E' B' c' b₀ : ℝ) : Prop :=
  ∀ (g : Grid) [LinearOrder g.TestLabel], g.L = L → ∀ (D : ConditionalData g d),
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → D.wallCut = wallCut →
    HEq D.penCut penCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M₀) Ader j →
    (∀ V ∈ chart tests.τ,
      0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V ∧
      ∀ x, ‖(D.centres V x : Amb (d+1))-D.pred V x‖+2*tests.σ < tests.τ/32) →
    ∀ (h : StepData g.X g.Y g.Y g.TestLabel (d+1)) (θ : ℝ) (alloc : Allocation g),
      GradObservationInput D h θ alloc C α c₀ cPath P sStar →
    ∀ (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (ctrace : ℝ),
      0 ≤ ctrace → ctrace ≤ Ctrace → 1/2 ≤ lambda (d+1) D.b ctrace →
      GradWeightTransport g (d+1) D.b ctrace (g.P D.φ D.incoming.K)
        (g.C D.φ D.incoming.K) W W' →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ Y, ∑ Z, Real.exp (aW*siteDist Y Z)*|W' Y Z| ≤ BW) →
    ∀ f : Config g.X (d+1) → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart D.tests.τ)) →
      costIntegrable D.tests D.b Kvel D.incoming.U W f →
      let U' := D.output θ
      let F := projectedTest D h f
      let P₀ := gradientCost D.tests D.b Kvel D.incoming.U W f
      let R₀ := removalCost D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f)
      let loss := varL2 (compactLaw D.tests D.b D.incoming.U) f -
        varL2 (compactLaw D.tests (D.b*θ) U') F
      Measurable ((chart D.tests.τ).indicator F) ∧
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart D.tests.τ)) ∧
      costIntegrable D.tests (D.b*θ) Kvel U' W' F ∧
      removalIntegrable D.tests (D.b*θ) U' (fun o => residualRemoval D h u₀ o f) ∧
      gradientCost D.tests (D.b*θ) Kvel U' W' F ≤
        multiplier (d+1) L D.b ctrace E'*P₀+B'*Real.exp (-c'*D.b)*R₀ ∧
      0 ≤ loss ∧ loss ≤ B'*(P₀/D.b+R₀)

/-- The induction hypothesis: the test of a level is smooth in the chart, with finite costs. -/
def Gap.GoodLevel {n L : ℕ} (r : Del.Rules n L) {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} (D : Chain (r.schedule H β R) hs)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ)
    (i : Fin ((r.schedule H β R).J+1)) : Prop :=
  letI := (r.schedule H β R).levelNeZero hs false i
  ContDiffOn ℝ ∞ (normalizedExtension (projected K f i)) (ambientChart (chart r.t.τ)) ∧
  costIntegrable r.t (D.b i.val) r.Kvel ((D.laws false).U i)
    (chainWeights D r.φ false i) (projected K f i)

end SigmaModel
