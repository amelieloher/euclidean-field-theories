module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Statements.Loc.History

/-! e.loc.density and the site count used in e.loc.ratio (L2767, L2785-L2788, L2886-L2889,
L3065-L3069). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The entire density has a positive pointwise identity, including filled configurations
(L2884). `StepRules.IsAvailable` supplies the signed cover and its regularity.
`LocHistoryMarginals.Stmt` supplies the positive measurable version. -/
def LocDensityIdentity.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (K : StepRules) (s : StepScales n) (A : ℕ → ℝ) (β : ℝ)
    (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (J : ℕ) (X : TorusChain),
    X.IsCompatible K.grid J → (∀ k < J, (K.grid k).IsRegular A ∧ 0 < b k) →
    K.IsAvailable s β b Y J X → ∀ i ≤ J, 0 < i →
    ∀ w, (X.per i).Long w →
    ∃ (F : TermFamily ℝ n (X.Grp i)) (V : WeightFamily ℝ n (X.Grp i)),
      F.IsRegular (X.per i) 8 (s.M i) (s.u i) 64 (s.δ i) ∧
      V.IsRegular (X.per i) (s.M i) (s.u i) 64 (s.ω i) ∧
      (Y i).Agrees (X.per i) w F V ∧ ∀ q : Config (X.Grp i) n,
        let x := locExponent (X.per i) K i (b i) (s.u i) F false 0 q q
        let lhs := Real.exp ((Y i).vol * Fintype.card (X.Grp i) + x) *
          (X.per i).coverSum V (s.u i) q
        0 < lhs ∧ lhs = periodPartition (X.per 0).proj n β * Real.exp (-X.locAction K.grid b β i q)

open Classical in
/-- The smooth-term budget at one site and one load, needed independently at L3065-L3069.
The bound comes from the support condition and quadratic growth of quotient balls. -/
def LocSmoothSiteSum.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (n r M : ℕ) (u δ : ℝ) (F : TermFamily ℝ n G), F.IsRegular T r M u 64 δ →
    ∃ a : G → Finset G → Finset (EdgeOf G) → ℝ,
      (∀ o P Y, T.JetLe r u o Y (F o P Y) (a o P Y)) ∧
      ∀ x h, 1 ≤ h →
      (∑ o, ∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
        if x ∈ P ∧ T.load M P = h then a o P Y else 0) ≤
        C * (M : ℝ) ^ 2 * (h : ℝ) ^ 2 * Real.exp (-64 * (h : ℝ)) * δ

/-- The level-zero convention of L2767: the exponent is the bare Gibbs energy and the
cover and volume factor are one. The positive partition integral is the normalizing constant. -/
def LocBareDensity.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (q : Config (X.Grp 0) n),
    let Z := periodPartition (X.per 0).proj n β
    0 < Z ∧ X.gibbs β q = Z * Real.exp (-X.locAction g b β 0 q)

end SigmaModel
