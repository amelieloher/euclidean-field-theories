module

public import SigmaModel.Defs.Tilt.BlockPaths
public import SigmaModel.Statements.Tilt.Paths
public import SigmaModel.Statements.Tilt.Replay

/-!
# u.tilt.pathsum (P2:L5713–5752): the parts of `TiltPathSum`
The expansion of a chord over paths, the count of the paths, their translates, the bound of one
family of translates, and elementary estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- Along a descent of replay kernels the recurrence holds almost surely at every step: the
inputs of a step lie in the support of the level, and the outputs are the next fields. -/
def TiltDescentRecurrence.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (E : Cal.Reference D true), E.Valid r →
  ∀ (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ)
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)),
    (∀ l, IsReplayKernel r D l C P Cs (κ l)) →
  ∀ k lo hi : Fin (s.J+1), k ≤ lo → lo ≤ hi →
  ∀ (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T], T ≪ E.P →
  ∀ π : Measure (FieldPair s lo),
    Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v lo)) (E.P.map (Cal.Run.v lo)) π →
  ∀ Q : Measure (DescentSample D), IsDescent D lo hi κ π Q →
    ∀ᵐ ω ∂Q, ∀ l ∈ stepsIn s lo hi, Recurrence r.φ C P ω l

/-- The squares contain the paths (P2:L5698–5703). -/
def TiltPathBoxes.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
    (∀ l, (D.steps true l).data.block = (s.grid hs true l).index) →
  ∀ (ρ m d₀ : ℕ) (lo hi : Fin (s.J+1)), lo ≤ hi →
    (∀ l ∈ stepsIn s lo hi,
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y, ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
        siteDist ((s.grid hs true l).index z) y ≤ ρ*A.card) →
  ∀ x : s.LevelSite true (Fin.last s.J),
    let B := pathBox s ρ m d₀ (s.J-hi.val) x
    Closed D lo hi m B ∧
    ∀ γ, IsPath D lo hi m γ → γ.1 hi ∈ B hi → ∀ k, lo ≤ k → k ≤ hi → γ.1 k ∈ B k

/-- Expansion of a chord over paths at a power `p ≤ 1` (P2:L5713–5720): iterate the recurrence;
subadditivity of the power, and `Q` vanishes off the children of a block. -/
def TiltPathExpand.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (φ : ℝ → ℝ) (C : ℝ) (P : ℕ),
  ∀ (lo hi : Fin (s.J+1)), lo ≤ hi → ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
  ∀ ω : DescentSample D, (∀ l ∈ stepsIn s lo hi, Recurrence φ C P ω l) →
  ∀ B : (k : Fin (s.J+1)) → Set (s.LevelSite true k), Closed D lo hi m B →
    (∀ l ∈ stepsIn s lo hi,
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y ∈ B l.succ, ∀ A ∈ connectedTouching d y, A ⊆ drawFailures d (ω.2 l) → A.card ≤ m) →
  ∀ y ∈ B hi, (chordAt ω hi y)^p ≤
    ∑ γ ∈ pathsFrom D lo hi m y, (pathWeight φ C P lo hi ω γ)^p * (chordAt ω lo (γ.1 lo))^p

open Classical in
/-- Sum over the paths from one block (P2:L5733–5740). A block of the reference grid has `L²`
children with weights of sum one, and concavity bounds the sum of their `p`th powers by
`L^{2(1-p)}`. The second assertion counts the paths. -/
def TiltPathCount.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), (∀ l, (s.grid hs true l).Legal) → 10 ≤ s.L →
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ p : ℝ, 0 < p → p ≤ 1 →
  ∀ (lo hi : Fin (s.J+1)), lo ≤ hi → ∀ (m : ℕ) (K : Fin s.J → ℝ),
    (∀ l ∈ stepsIn s lo hi,
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y, ∀ a : ℕ, 1 ≤ a →
        ((∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
          (componentChildren d A).card : ℕ) : ℝ) ≤ K l^a) →
  ∀ y : s.LevelSite true hi,
    (∀ f : Fin s.J → ℕ → ℝ, (∀ l a, 0 ≤ f l a) →
      ∑ γ ∈ pathsFrom D lo hi m y, ∏ l ∈ stepsIn s lo hi,
        (if (γ.2 l).card = 0 then
          ((s.grid hs true l).Q φ (γ.1 l.succ) (γ.1 l.castSucc))^p
        else f l (γ.2 l).card) ≤
      ∏ l ∈ stepsIn s lo hi, ((s.L:ℝ)^(2*(1-p)) + ∑ a ∈ Finset.Icc 1 m, K l^a * f l a)) ∧
    ((pathsFrom D lo hi m y).card : ℝ) ≤
      ∏ l ∈ stepsIn s lo hi, ((s.L:ℝ)^2 + ∑ a ∈ Finset.Icc 1 m, K l^a)

open Classical in
/-- Translates of paths (P2:L5703–5711, L5565–5573). The translation by `L^k(x-x₀)` at depth `k`
maps the paths of the anchor `x₀` onto those of the anchor `x`: the rules of the reference
grid commute with block translations. If the period is large compared with the patches, then
the exceptional sets of the translates of one path meet at most `∑ N_l²` times. -/
def TiltPathTranslates.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
  ∀ (lo hi : Fin (s.J+1)), lo ≤ hi → ∀ m : ℕ,
    (∀ l ∈ stepsIn s lo hi,
      6*(Nat.ceil (Hist.logarithmic r.Cmove r.Pmove (D.b l.val)) + 1) ≤ s.sideAt true s.J) →
  ∀ x₀ : s.LevelSite true (Fin.last s.J),
  ∃ τ : s.LevelSite true (Fin.last s.J) → BlockPath s hs → BlockPath s hs,
    (∀ x a, Set.BijOn (τ x) (pathsFrom D lo hi m (placed s.L (s.J-hi.val) x₀ a))
      (pathsFrom D lo hi m (placed s.L (s.J-hi.val) x a))) ∧
    ∀ γ, IsPath D lo hi m γ →
      (∀ x l, ((τ x γ).2 l).card = (γ.2 l).card) ∧
      (∀ x k, lo ≤ k → k ≤ hi → ∀ a, γ.1 k = placed s.L (s.J-k.val) x₀ a →
        (τ x γ).1 k = placed s.L (s.J-k.val) x a) ∧
      (∀ x, ∀ l ∈ stepsIn s lo hi, γ.2 l = ∅ →
        (s.grid hs true l).Q r.φ ((τ x γ).1 l.succ) ((τ x γ).1 l.castSucc) =
          (s.grid hs true l).Q r.φ (γ.1 l.succ) (γ.1 l.castSucc)) ∧
      ∀ (G : Finset (s.LevelSite true (Fin.last s.J))) (x : s.LevelSite true (Fin.last s.J)),
        (G.filter fun x' => x ≠ x' ∧
          ∃ l, ((τ x γ).2 l ∩ (τ x' γ).2 l).Nonempty).card ≤
          ∑ l ∈ stepsIn s lo hi, (γ.2 l).card^2

open Classical in
/-- The bound of one family of translated paths, one for each anchor (P2:L5719–5733): Hölder's
inequality with exponents `s/p, q, q`, where `s = (1+p)/2`; the endpoint and the margins, the
gains of both runs, and the failures. `N l` is the number of labels at step `l`, `q l` the
weight of an ordinary step, `b k` the offset at level `k`. The constants depend on `p`, not
on the depths, the cutoff or the pattern. -/
def TiltPathTerm.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∀ (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ), 1 ≤ C → (∀ a, 0 < a → a < 1 → 0 < Cs a) →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ C₀ c₀ : ℝ, 0 < C₀ → 0 < c₀ →
    ∀ p : ℝ, 1/2 < p → p < 1 → ∃ (K c₁ : ℝ) (K' : ℕ), 1 ≤ K ∧ 0 < c₁ ∧
    ∀ j : ℕ, ∀ i > j, ∀ N₀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧ ∀ k ≥ i,
      UniformTilts r H j fun s hs D E hj T o h =>
        ∀ (hk : k ≤ s.J) (hi : i ≤ s.J),
        let ik := Cal.levelAt s k hk
        let ii := Cal.levelAt s i hi
        let ij := Cal.levelAt s j hj
        let G := square o h
        ∀ κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l),
          (∀ l, IsReplayKernel r D l C P Cs (κ l)) →
        ∀ π : G → Measure (FieldPair s ii),
          (∀ x, Bg.IsCoupling ((E.Uk ik T).map (Cal.Run.v ii)) (E.P.map (Cal.Run.v ii)) (π x)) →
        ∀ Q : G → Measure (DescentSample D), (∀ x, IsDescent D ii ij κ (π x) (Q x)) →
        ∀ (γ : s.LevelSite true (Fin.last s.J) → BlockPath s hs) (N : Fin s.J → ℕ)
          (q : Fin s.J → ℝ) (b : Fin (s.J+1) → Site 0 0),
          (∀ x ∈ G, IsPath D ii ij m (γ x)) →
          (∀ x ∈ G, ∀ l, ((γ x).2 l).card = N l) →
          (∀ x ∈ G, ∀ l ∈ stepsIn s ii ij, N l = 0 →
            (s.grid hs true l).Q r.φ ((γ x).1 l.succ) ((γ x).1 l.castSucc) = q l) →
          (∀ k, ii ≤ k → k ≤ ij → b k ∈ offsetBox N₀ ∧
            ∀ x ∈ G, (γ x).1 k = placed s.L (s.J-k.val) x (b k)) →
          (∀ x ∈ G, (G.filter fun x' => x ≠ x' ∧
            ∃ l, ((γ x).2 l ∩ (γ x').2 l).Nonempty).card ≤ ∑ l ∈ stepsIn s ii ij, N l^2) →
          (∑ x : G, ∫⁻ z, edist (z.1 (placed s.L i x.val (b ii)))
              (z.2 (placed s.L i x.val (b ii))) ∂π x) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal (C₀ * Real.exp (-c₀*(H+i)) + δ') →
          (∑ x : G, ∫⁻ ω, (pathWeight r.φ C P ii ij ω (γ x.val))^p *
              (chordAt ω ii ((γ x.val).1 ii))^p ∂Q x) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal ((∏ l ∈ stepsIn s ii ij, if N l = 0 then (q l)^p else
                (K*D.b l.val^K')^N l * Real.exp (-c₁*D.b l.val*N l)) *
              (K*(D.b ii.val/D.b ij.val)^2*Real.exp (-c₀*p*(H+i))) + δ)

/-- The elementary estimates of the path sum (P2:L5735–5746). First `p` is chosen from `L` and
the rate at the fine end; then the depth `r₀`. The strength at depth `d` is `b d`. -/
def TiltPathNumbers.Stmt : Prop :=
  ∀ (L : ℕ) (c₀ : ℝ), 2 ≤ L → 0 < c₀ → ∃ p : ℝ, 1/2 < p ∧ p < 1 ∧
  ∀ (CL H C' K c₁ : ℝ) (P' K' : ℕ), 0 < CL → 1 ≤ H → 0 < C' → 1 ≤ K → 0 < c₁ →
  ∃ (r₀ : ℕ) (Cw c : ℝ), 1 ≤ r₀ ∧ 0 < Cw ∧ 0 < c ∧
  ∀ j ≥ r₀, ∀ i > j, ∀ (m : ℕ) (b : ℕ → ℝ),
    (∀ d ≤ i, (H+d)/CL ≤ b d ∧ b d ≤ CL*(H+d)) →
    (∏ d ∈ Finset.Ioc j i, ((L:ℝ)^(2*(1-p)) + ∑ a ∈ Finset.Icc 1 m,
        (2*(Nat.ceil (C'*(1+Real.log (b d))^P') : ℝ)^2)^a *
          ((K*b d^K')^a * Real.exp (-c₁*b d*a)))) *
      (K*(b i/b j)^2*Real.exp (-c₀*p*(H+i))) ≤ Cw*Real.exp (-c*i)

end SigmaModel
