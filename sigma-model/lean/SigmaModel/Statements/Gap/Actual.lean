module

public import SigmaModel.Defs.Gap.Actual

/-!
# l.gap.parallel, u.gap.seam, l.gap.average
P2:L5787–5837. All-point seam comparison uses one square in the reference law;
its exterior is included in each translated local comparison.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

open Gap Compact Cal Stiff

/-- Uniform parallel separation. P2:L5787–5806. Simulation neighbourhoods
retain descendants on the actual grid, including the exceptional intervals. -/
def GapParallel.Stmt : Prop :=
  Cal.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ H ≤ β₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
        ∀ E : Cal.Reference D false, E.Valid r →
        ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)],
        ∀ hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut),
          (referenceVertex E r hm).parallel C c

/-- All-point comparison of square densities on actual and reference grids.
P2:L5819–5831. The reference square has a fixed origin, even across an
actual-period cut. The energy increment proof must match both endpoint fields. -/
def GapSeam.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
      ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
        E.Valid r → E'.Valid r → E.samplers = E'.samplers →
          D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ →
      ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)]
        [NeZero (s.sideAt true (Fin.last s.J)/s.mesh)],
      ∀ (hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut))
        (hm' : Measurable (Cal.energy (K := s.mesh) E'.samplers
          (E'.W r.t (Fin.last s.J)) r.a₂ r.cut)),
      let v := referenceVertex E r hm
      let v' := referenceVertex E' r hm'
      ∀ (o : Site v.w v.w) (o' : Site v'.w v'.w) (h : ℕ), 1 ≤ h → 2*h ≤ v.w →
        2*h ≤ v'.w → ∀ (z : v.Array) (z' : v'.Array),
        squareRead (h := h) o z = squareRead (h := h) o' z' →
        |Real.log (v.conditionalDensity (square o h) (Finset.univ \ square o h) z /
          v'.conditionalDensity (square o' h) (Finset.univ \ square o' h) z')| ≤ C*h

/-- Joint h,beta limit, uniform in every prescribed exterior. P2:L5810–5837.
The local-law tilt is applied twice to the same reference square. -/
def GapAverage.Stmt : Prop :=
  Cal.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
      ∀ u : ℕ, ∀ ε > (0 : ℝ), ∃ h₀ : ℕ, ∃ β₀ : ℝ, H ≤ β₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
        ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
          E.Valid r → E'.Valid r → E.samplers = E'.samplers →
          D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ →
        ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)],
        ∀ hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut),
          let v := referenceVertex E r hm
          ∀ h, h₀ ≤ h → 1 ≤ h → 2*h ≤ v.w → ∀ o z,
            v.localError o h u z ≤ ε

/-- Actual-grid conclusion of P2:L6102–6115. The constants are obtained from
GapResample by taking all admissible actual/reference pairs as the index set. -/
def GapActualResample.Stmt : Prop :=
  Cal.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
      ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H → β₀ ≤ s.β →
        ∀ (E : Cal.Reference D false) (E' : Cal.Reference D true),
          E.Valid r → E'.Valid r → E.samplers = E'.samplers →
          D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ →
        ∀ [NeZero (s.sideAt false (Fin.last s.J)/s.mesh)],
        ∀ hm : Measurable (Cal.energy (K := s.mesh) E.samplers
          (E.W r.t (Fin.last s.J)) r.a₂ r.cut),
          let v := referenceVertex E r hm
          ∀ f : v.Array → ℝ, MemLp f 2 v.law →
            ProbabilityTheory.variance f v.law ≤ C*∑ z, v.siteVariance v.law f z

end SigmaModel
