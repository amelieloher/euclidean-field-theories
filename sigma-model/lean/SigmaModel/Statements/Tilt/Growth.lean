module

public import SigmaModel.Defs.Tilt.Reference
public import SigmaModel.Defs.Tilt.Gain
public import SigmaModel.Statements.Geom.PolarSum
public import SigmaModel.Statements.Stiff.Inverse

/-!
# l.tilt.growth, u.tilt.blockvar, u.tilt.predchords, u.tilt.conditionalchords,
u.tilt.expstep (P2:L5434–5530).
The constants with a star precede L. A moment-dependent strength threshold
only cuts off finitely many initial reversed levels.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Conditional covariance in the block, including neighbours. P2:L5455–5463.
Uses the folded compact precision with its free comparison; Cstar precedes L.
The comparison with the free tower has relative error CL/b, so both bounds carry it:
the coercivity constant of the compact precision itself is chosen after Cstar. -/
def TiltBlockVariance.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
  ∀ B aPred : ℝ, 0 < B → 0 < aPred →
  ∃ Cstar : ℝ, 0 < Cstar ∧
  ∀ L : ℕ, 2 ≤ L → IsDyadic L →
    ∀ core : Cal.RuleCore, core.n = n → core.L = L → core.φ = φ →
      core.B = B → core.aPred = aPred →
  ∃ CL : ℝ, 0 < CL ∧
  ∀ r : Cal.Rules, r.toRuleCore = core → r.Valid → FreeInput r →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
    ∀ i : Fin s.J,
      let g := s.grid hs true i
      let K := D.K true i.castSucc
      let C := g.C φ K
      (∀ z z' : g.X, siteDist z z' = 1 →
        C z z + C z' z' - 2*C z z' ≤ Cstar + CL / D.b i.val) ∧
      ∀ y : g.Y,
        (∑ z, g.Q φ y z * C z z) -
          (∑ z, ∑ z', g.Q φ y z * C z z' * g.Q φ y z') ≤
          Real.log L / (2*Real.pi) + Cstar + CL / D.b i.val

/-- Conditional mean estimates for the actual reverse spins (P2:L5503–5506).
The two bounds have the same local coarse energy. The constants are in the order of
`Cal.ForLargeRules` (P2:L980–988): Cstar precedes L, and CL follows the core and precedes the
tests, whose radii are small as in `ConditionalInverse`. -/
def TiltGrowthMeans.Stmt : Prop :=
  ∀ k : Cal.RuleCore, 3 ≤ k.n → IsBump k.φ → 0 < k.h → 0 < k.csp → 0 < k.η → 0 < k.α →
    0 < k.A → 0 < k.E → 0 < k.cK → 0 < k.c → 0 < k.B → 0 < k.aPred →
    8*k.csp < k.cK → k.cK < k.h/4 → k.α < k.cK/8 → k.α < k.η/100 →
  ∃ (Cstar : ℝ) (L₀ : ℕ), 0 < Cstar ∧ 2 ≤ L₀ ∧ ∀ L ≥ L₀, IsDyadic L →
  ∀ core : Cal.RuleCore, core.starred = k.starred → core.L = L →
  ∃ CL τ₀ σ₀ : ℝ, 0 < CL ∧ 0 < τ₀ ∧ 0 < σ₀ ∧
  ∀ r : Cal.Rules, r.toRuleCore = core → r.Valid → ConditionalRadii r.t τ₀ σ₀ →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
  ∀ E : Cal.Reference D true, E.Valid r →
    ∀ i : Fin s.J, ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      letI := s.levelNeZero hs true i.succ
      letI := s.levelNeZero hs true i.castSucc
      let g := s.grid hs true i
      let B := D.b i.val
      let μ := E.reverse.steps i V
      ∀ x : g.X, let y := g.index x
        let d := edgeCost V y
        (∫ v, Real.log (gain g r.φ v y) ∂μ) ≤
          (spinNu r.n 1 * stiffGamma r.n r.L + Cstar)/B + Cstar*d +
            CL*(B^(-(3/2 : ℝ)) + r.t.τ*d) ∧
        (∫ v, edgeCost v x ∂μ) ≤
          Cstar/B + Cstar/(r.L : ℝ)^2*d + CL*(B^(-(3/2 : ℝ)) + r.t.τ*d)

/-- The variance bound requires strongly convex regular-coordinate Poincare
and the summable spin coupling of P2:L5508–5511. -/
def TiltGrowthVariance.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
  ∀ lam : ℝ, 0 < lam →
  ∃ (H₀ C : ℝ), 1 ≤ H₀ ∧ 0 < C ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
  ∀ E : Cal.Reference D true, E.Valid r →
    ∀ i : Fin s.J, ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      letI := s.levelNeZero hs true i.succ
      letI := s.levelNeZero hs true i.castSucc
      let g := s.grid hs true i
      let B := D.b i.val
      ∀ x : g.X, let y := g.index x
        let F := fun v => Real.log (gain g r.φ v y) + lam*edgeCost v x
        ProbabilityTheory.variance F (E.reverse.steps i V) ≤
          C*(B⁻¹^2 + B⁻¹ * edgeCost V y)

/-- Conditional exponential Lyapunov gain (P2:L5513–5522).
The threshold for B may depend on p, while H₀ may not. The constants are in the order of
`Cal.ForLargeRules` (P2:L980–988), which is the order of its suppliers; the weight lam of the
edge cost is chosen with the rules. -/
def TiltGrowthStep.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
  ∃ lam H₀ : ℝ, 0 < lam ∧ 1 ≤ H₀ ∧
  ∀ p : ℝ, 1 ≤ p → ∃ B₀ : ℝ, H₀ ≤ B₀ ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
  ∀ E : Cal.Reference D true, E.Valid r →
    ∀ i : Fin s.J, B₀ ≤ D.b i.val →
    ∀ V ∈ Cal.levelSupport D r.t true i.succ,
      letI := s.levelNeZero hs true i.succ
      letI := s.levelNeZero hs true i.castSucc
      let g := s.grid hs true i
      ∀ x : g.X, let y := g.index x
        let F := fun v => Real.log (gain g r.φ v y) + lam*edgeCost v x
        (∫⁻ v, ENNReal.ofReal (Real.exp (p * F v)) ∂E.reverse.steps i V) ≤
          ENNReal.ofReal (Real.exp
            (p*((5/4 : ℝ)*stiffGamma r.n r.L / D.b i.val + lam*edgeCost V y)))

/-- Reciprocal sum in forward indexing, P2:L5524–5528. -/
def TiltReciprocalSum.Stmt : Prop :=
  ∀ n L : ℕ, 3 ≤ n → 2 ≤ L → ∀ (C C₁ c ρ : ℝ),
    0 < C → 0 < C₁ → 0 < c → 0 < ρ → ρ < 1 →
  ∃ C' : ℝ, 0 < C' ∧
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
    s.n = n → s.L = L → D.ClockBounds C C₁ c ρ →
    ∀ lo hi : Fin (s.J+1), lo ≤ hi →
    |stiffGamma n L * (∑ i ∈ Finset.Ico lo.val hi.val, (D.b i)⁻¹) -
      Real.log (D.b lo.val / D.b hi.val)| ≤ C' / D.b hi.val

/-- Partial descendant gain, P2:L5434–5446. Each step in I has the parent
relation. The starting measure may be singular on the closed support.
The bound is uniform in H ≥ H₀ and the starting law. -/
def TiltGrowth.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Cal.Reference D true, E.Valid r →
    ∀ lo hi : Fin (s.J+1), lo < hi →
    ∀ (I : Finset (Fin s.J)), (∀ i ∈ I, lo.val ≤ i.val ∧ i.val < hi.val) →
    ∀ y : (i : Fin (s.J+1)) → s.LevelSite true i,
      (∀ i ∈ I, (s.grid hs true i).index (y i.castSucc) = y i.succ) →
    ∀ μ : Measure (Cal.Level s true hi), ∀ [IsProbabilityMeasure μ],
      (∀ᵐ V ∂μ, V ∈ Cal.levelSupport D r.t true hi) →
      (∫⁻ z, ENNReal.ofReal (pathGain (hs := hs) r.φ I y z) ^ p
        ∂(E.restart hi μ)) ^ (1/p) ≤
        ENNReal.ofReal
          (C^(1+hi.val-lo.val-I.card) * (D.b lo.val / D.b hi.val)^(5/4 : ℝ))

end SigmaModel

