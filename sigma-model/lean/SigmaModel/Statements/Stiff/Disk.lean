module

public import SigmaModel.Defs.Stiff.Disk
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Euclid.Covariance

/-!
# u.clk.graph-growth, u.clk.disk-covariance
P2:L2764–2770, L2784–2798. The graph may have arbitrary matched changed
sets. Empty changes need no graph or distance to an empty set.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

noncomputable section

def GluedGraphGrowth.Stmt : Prop :=
  ∃ C : ℕ, 0 < C ∧
  ∀ (g g' : Grid), g.Legal → g'.Legal → g.L = g'.L →
    ∀ (A : Finset g.Y) (A' : Finset g'.Y), A.Nonempty →
    ∀ s : ℕ, g.L ≤ s → ∀ m : Match A A' s,
      (m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) →
      (m.sameGrid = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse) →
      ∀ P : RulePatchMap g.index id g'.index id m, P.GridOffsets →
        (∀ t : Bool, Function.Injective (fun x : g.X => Stiff.glue P (.inl (t,x)))) ∧
        (∀ t : Bool, Function.Injective (fun x : g'.X => Stiff.glue P (.inr (t,x)))) ∧
        (gluedGraph P).Connected ∧
        ∀ l : ℕ, ∀ z : Glued P,
          Nat.card {y : Glued P // (gluedGraph P).edist z y ≤ l} ≤ C*(1+l)^2

/-- P2:L2789–2796. Smooth positive mass and weighted Hessian moment before
the convex site terms are added; uniform in the fixed centre frame. -/
def CentreDiskExtension.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a vh : ℝ, 0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ cstar Cstar : ℝ, 0 < cstar ∧ 0 < Cstar ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧
  ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M M' p Cc ac : ℝ, 0 < M → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ (g : Grid), g.L = L → ∀ (D : ConditionalData g d),
    D.tests = tests → D.trunc = trunc → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => M) Ader j →
    ∀ V ∈ chart (2*tests.τ), ∀ E : Frame d g.X,
      Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) E →
      EuclidPotential (centreExtension D V E) (cstar/(L : ℝ)^2) ∧
      ConditionalRange cstar Cstar (centreExtension D V E) ∧
      ∀ z ∈ diskDomain tests.σ,
        centreExtension D V E z =
          diskBase D V E (Function.Embedding.refl g.X) z

/-- Covariance by the smooth wall limit. The fixed exterior coordinates are
inserted before taking the potential's derivatives. The Euclidean range
condition concerns the induced metric on free sites, which retains the
distances in the whole graph. P2:L2784–2788,L2798. -/
def DiskCovariance.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι],
  ∀ d : ℕ, ∀ (tests : Tests), tests.Valid → diskRadius tests.σ < 1/4 →
    tests.σ < 1/10 →
  ∀ b γ a M : ℝ, 0 < b → 0 < γ → 0 < a → 0 ≤ M →
  ∀ radial : PassProfile (1/4) (1/2),
  ∀ penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2), ∀ wallCut : PassProfile 1 2,
  ∀ G : EuclidCoords ι d → ℝ,
  ∀ S : Finset ι, ∀ ext : EuclidCoords ι d,
    (∀ x ∉ S, ‖euclidSite ext x‖ < diskRadius tests.σ) →
    let put := fun z : EuclidCoords S d => fun c : EuclidCoord ι d =>
      if h : c.1 ∈ S then z (⟨c.1,h⟩,c.2) else ext c
    let G₀ := fun z => G (put z)
    let W := fun z => G₀ z + ∑ x : S, diskSite tests b (euclidSite z x)
    let Wn := fun N z => G₀ z + ∑ x : S,
      let r := radialChord radial (euclidSite z x) 0
      penExtension tests penCut r + wallApprox tests wallCut N r/b
    (∀ N : ℕ, EuclidPotential (Wn N) γ ∧
      ∃ B : S → S → ℝ, EuclidRange (Wn N) B a M) →
    IntegrableOn (fun z => Real.exp (-b*W z)) (diskDomain tests.σ) ∧
    0 < diskPartition tests.σ b W ∧ IsProbabilityMeasure (diskLaw tests.σ b W) ∧
    ∀ f h : EuclidCoords S d → ℝ,
      Measurable f → Measurable h →
      ContDiffOn ℝ ∞ f (diskDomain tests.σ) → ContDiffOn ℝ ∞ h (diskDomain tests.σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain tests.σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      let μ := diskLaw tests.σ b W
      b * |euclidCov μ f h| ≤
        ∑ x, ∑ y, euclidKernel γ a M x y *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y)

end
end SigmaModel
