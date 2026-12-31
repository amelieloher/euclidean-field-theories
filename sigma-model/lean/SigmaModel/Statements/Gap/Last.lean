module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Statements.Gap.Resample
public import SigmaModel.Statements.Cal.Sampling

/-!
# u.gap.final-var, u.gap.final-gradient, p.gap.last/three, p.gap.last/higher
P2:L6170–6230. The omitted terminal laws retain the compact normalization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Gap Compact Hist Grad Stiff Del

/-- Conditional variance bound for history recovery and the vertex pair identity.
P2:L6181–6185. The test is the actual projected complex test. -/
def GapFinalVariance.Stmt : Prop :=
  ∀ n L : ℕ, ∀ r : Del.Rules n L, r.Valid →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ β R, ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
  ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
  letI := (r.schedule H β R).levelNeZero hs false 0
  ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
    Measurable f → boundedTest f →
    let s := r.schedule H β R
    let i := Fin.last s.J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    letI := (D.terminal false).order
    let g := finalMean D K f
    let ν := finalLaw D r.t r.a₂ r.cut
    let R₀ := fun q => historyRemoval (D.terminal false).data 1 none (projected K f i)
      (spinState q)
    let loss := levelVar D r.t K f i - varL2 (ν ∅) g
    0 ≤ loss ∧ loss ≤ 2*∫ q, R₀ q ∂ν ∅

/-- Terminal mean gradient, uniformly under bounded-cardinality final bond omissions.
P2:L6199–6206. Extended integrals ensure a finite bound is asserted. -/
def GapFinalGradient.Stmt : Prop :=
  ∀ n L : ℕ, 4 ≤ n → ∀ r : Del.Rules n L, r.Valid →
  ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a₃ ≥ 3*r.a₂,
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
  ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
  letI := (r.schedule H β R).levelNeZero hs false 0
  ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
    Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    let i := Fin.last (r.schedule H β R).J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    let g := finalMean D K f
    let ν := finalLaw D r.t r.a₂ r.cut
    (∑ x, ⨆ (B : Finset (Bond ((r.schedule H β R).sideAt false i))) (_ : B.card ≤ m),
        ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ν B) ≤
      ENNReal.ofReal (C*Pcost D r.φ r.t r.Kvel K f i)

/-- Three components use the common-history comparison, P2:L6189–6197.
The disk radius precedes H. -/
def GapLastThree.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Del.Rules 3 L, r.Valid →
  ∀ b₁ : ℕ, 10*r.t.mesh < b₁ → r.moveRadius ≤ b₁ →
  ∃ uMax : ℝ, 0 < uMax ∧ uMax ≤ r.α/32 ∧
  ∀ u : ℝ, 0 < u → u ≤ uMax → ∀ a₃ ≥ 3*r.a₂,
  ∀ cK : ℝ, 0 < cK → ∀ S : Cal.Samplers 3, S.PiecesValid r.t.mesh r.a₂ r.cut cK →
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ C₀ > (0 : ℝ), ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta 3 β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    ∀ [NeZero (s.sideAt false s.J/r.t.mesh)],
    ∀ hm : Measurable (Cal.energy (K := r.t.mesh) S (terminalW D r.t false)
      r.a₂ r.cut),
      (terminalVertex D r.t false S r.a₂ r.cut hm).resamples C₀ →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      ENNReal.ofReal (levelVar D r.t K f (Fin.last s.J)) ≤
        ENNReal.ofReal C * Qcost D r.t b₁ K f (Fin.last s.J)

/-- Four-face path estimate, P2:L6209–6228. The two endpoint marginals
are the actual terminal spin law. Random rotations are integrated against
unchanged exteriors, and the omitted law includes the Ecut guard.
The measurable interpolation and rotation domination are in Prob. -/
def GapTerminalPathEstimate.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a₂ : ℝ, 8 < a₂ →
  ∃ (a₃ : ℝ) (K₀ : ℕ), 3*a₂ ≤ a₃ ∧ 2 ≤ K₀ ∧
  ∀ L : ℕ, ∀ r : Del.Rules n L, r.Valid → r.a₂ = a₂ → K₀ ≤ r.t.mesh →
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    let i := Fin.last s.J
    letI := (r.schedule H β R).levelNeZero hs false (Fin.last (r.schedule H β R).J)
    let ν := finalLaw D r.t r.a₂ r.cut
    ∀ z : Site (s.sideAt false i/r.t.mesh) (s.sideAt false i/r.t.mesh),
    let I := incidentInterior (R := s.sideAt false i) (K := r.t.mesh) z
    let B := incidentBonds (R := s.sideAt false i) (K := r.t.mesh) z
    ∀ pair : Measure (Config (s.LevelSite false i) n × Config (s.LevelSite false i) n),
      pair.map Prod.fst = ν ∅ → pair.map Prod.snd = ν ∅ →
      (∀ᵐ w ∂pair, Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.1 ∧
        Cal.outputAdmissible (K := r.t.mesh) r.a₂ w.2 ∧ agreesOff I w.1 w.2) →
      ∀ g : Config (s.LevelSite false i) n → ℂ, Measurable g →
        ContDiffOn ℝ ∞ (normalizedExtension g)
          (ambientChart {q | q ∈ chart r.t.τ ∧ Ecut r.t.rate q < r.t.T}) →
        pairCost g pair ≤ ENNReal.ofReal C *
          ∑ x ∈ I, ∫⁻ q, ENNReal.ofReal (complexSiteSq g q x) ∂ν B

/-- Four or more components use the integrated terminal path gradient estimate.
P2:L6199–6229. The path chord constant precedes the mesh; here the margin states
the resulting chart restriction on all fields with chords at most a₃/mesh. -/
def GapLastHigher.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a₂ : ℝ, 8 < a₂ →
  ∃ (a₃ : ℝ) (K₀ : ℕ), 3*a₂ ≤ a₃ ∧ 2 ≤ K₀ ∧
  ∀ L : ℕ, ∀ r : Del.Rules n L, r.Valid → r.a₂ = a₂ → K₀ ≤ r.t.mesh →
  ∀ u : ℝ, 0 < u → u ≤ r.α/32 →
  ∀ cK : ℝ, 0 < cK → ∀ S : Cal.Samplers n, S.PiecesValid r.t.mesh r.a₂ r.cut cK →
  ∀ a : ℝ, 0 < a →
  ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ C₀ > (0 : ℝ), ∃ C β₀ : ℝ, 0 < C ∧ H ≤ β₀ ∧
  ∀ β ≥ β₀, ∀ R : ℕ, a*rBeta n β ≤ R → ∀ hs : (r.schedule H β R).Valid,
  ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    TerminalMargin (r.schedule H β R) hs r.t a₃ r.s₀ →
    let s := r.schedule H β R
    ∀ [NeZero (s.sideAt false s.J/r.t.mesh)],
    ∀ hm : Measurable (Cal.energy (K := r.t.mesh) S (terminalW D r.t false)
      r.a₂ r.cut),
      (terminalVertex D r.t false S r.a₂ r.cut hm).resamples C₀ →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      levelVar D r.t K f (Fin.last s.J) ≤ C*Pcost D r.φ r.t r.Kvel K f (Fin.last s.J)

end SigmaModel
