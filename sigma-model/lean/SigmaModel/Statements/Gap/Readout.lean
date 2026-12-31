module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Defs.Grad.Chain
public import SigmaModel.Statements.Del.Residual
public import SigmaModel.Statements.Gap.Summation

/-!
# Common chain readout for t.gap.lower, P2:L6246–6275, L6292–6297.
The readout uses the actual Stiff, Del, Grad and Cal objects. It is the
integration obligation between their statements, including the choice of
compatible rule thresholds. No conclusion about the spectral gap is assumed.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- Wanted integration of t.grad.scales, p.grad.velocity, p.grad.product,
t.grad.project and l.grad.initial. The admissible Cal rule predicate permits
combining large-L and small-tau requirements with those of Section 10.
The chord and mesh thresholds are supplied before choosing the rule data.
All projection constants are obtained before H. P2:L6246–6275. -/
def GapChainReadout.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a →
  ∀ P : Cal.Rules → Prop, Cal.ForLargeRules P →
  ∀ (meshMin : ℝ → ℕ) (pathChord : ℝ → ℝ),
    (∀ a₂ > 8, 3*a₂ ≤ pathChord a₂) →
  ∃ (L : ℕ) (r : Del.Rules n L), r.Valid ∧
    P (calRules r a) ∧ (calRules r a).Valid ∧ meshMin r.a₂ ≤ r.t.mesh ∧
  ∃ (cK : ℝ) (S : Cal.Samplers n), 0 < cK ∧ S.PiecesValid r.t.mesh r.a₂ r.cut cK ∧
  ∃ uMax cMax : ℝ, 0 < uMax ∧ 0 < cMax ∧ uMax ≤ r.α/32 ∧
  ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
  ∃ E' B H₀ : ℝ, 0 ≤ E' ∧ 1 ≤ B ∧ 1 ≤ H₀ ∧
  ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ β ≥ β₀, ∀ R : ℕ, 3 ≤ R → a*rBeta n β ≤ R →
      let s := r.schedule H β R
      ∃ hs : s.Valid, ∃ D : Chain s hs, r.ChainValid D ∧
        (∀ h3 : n = 3, (show Prop from by subst n; exact DelThreeControls r D)) ∧
        TerminalMargin s hs r.t (pathChord r.a₂) r.s₀ ∧
        D.TerminalMatched r.t r.Cmove r.Pmove r.s₀ ∧
        GapScaleControl n L s.J B H β (fun i => D.b (i : ℕ))
          (chainProduct D r.φ E') ∧
        ∃ K : ReverseKernels s hs false, ReverseIdentities D r.φ r.t K ∧
        ∃ (A : Cal.Reference D false) (A' : Cal.Reference D true),
          A.Valid (calRules r a) ∧ A'.Valid (calRules r a) ∧
          A.samplers = S ∧ A'.samplers = S ∧
          letI := s.levelNeZero hs false 0
          letI : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
          ∀ f : Config (s.LevelSite false 0) n → ℂ, Measurable f →
            ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
            let P₀ := Pcost D r.φ r.t r.Kvel K f
            let R₀ := Rcost D r.φ r.t K f u
            let V := levelVar D r.t K f
            let E := Ecost hs f
            let G := chainProduct D r.φ E'
            0 ≤ E ∧ P₀ 0 ≤ B*E ∧
            varL2 (torusLaw β (s.sideAt false 0) (s.sideAt false 0) n) f -
              V 0 ≤ B*E/β ∧
            (∀ i, 0 ≤ P₀ i) ∧
            ∀ i : Fin s.J, 0 ≤ R₀ i ∧
              P₀ i.succ ≤ G (i.val+1)/G i.val * P₀ i.castSucc +
                B*Real.exp (-c*D.b i.val)*R₀ i ∧
              V i.castSucc - V i.succ ≤ B*(P₀ i.castSucc/D.b i.val + R₀ i)

/-- Finiteness of the disk cost, P2:L6292–6297, follows from omission domination
and Jensen under all reverse kernels. It is needed before taking toReal. -/
def GapDiskFiniteness.Stmt : Prop :=
  ∀ n L : ℕ, ∀ r : Del.Rules n L, r.Valid →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∀ β R, ∀ hs : (r.schedule H β R).Valid,
      let s := r.schedule H β R
      ∀ D : Chain s hs, r.ChainValid D →
      ∀ K : ReverseKernels s hs false, ReverseIdentities D r.φ r.t K →
      letI := s.levelNeZero hs false 0
      letI : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
      ∀ f : Config (s.LevelSite false 0) n → ℂ, Measurable f → boundedTest f →
      let μ := torusLaw β (s.sideAt false 0) (s.sideAt false 0) n
      (∀ i : Fin (s.J+1), ∀ B : Finset (s.LevelSite false i),
        (∫⁻ q, ENNReal.ofReal (‖projected K f i q‖^2)
          ∂levelOmission (D.laws false) r.t D.b i B) ≤
          ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂μ) ∧
      ∀ b₁ : ℕ, ∀ i : Fin (s.J+1),
        Qcost D r.t b₁ K f i ≤
          ENNReal.ofReal (4*(s.sideAt false i:ℝ)^2*∫ q, ‖f q‖^2 ∂μ)

end SigmaModel
