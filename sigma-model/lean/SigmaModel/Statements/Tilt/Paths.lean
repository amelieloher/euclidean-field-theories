module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Defs.Tilt.Reference

/-!
# u.tilt.largecomp, u.tilt.pathsum (P2:L5615–5621, L5695–5752)
The pieces of the passage from the intermediate depth `i` to the fixed depth `j`: the
construction of the coupled descent, its marginals, the large-component event, the path sum
off that event, and the geometry of the anchor windows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- The coupled descent exists for all step kernels and every law of the inputs. The chain input
is needed: it makes the maps of the moves measurable, and without this no measure is carried by
the graph of `stepOutput`. -/
def TiltPathCouple.Stmt : Prop :=
  ∀ r : Cal.Rules, r.Valid →
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
  ∀ lo hi : Fin (s.J+1), lo ≤ hi →
  ∀ κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l),
    (∀ l, IsMarkovKernel (κ l)) →
  ∀ π : Measure (FieldPair s lo), IsProbabilityMeasure π →
    ∃ Q : Measure (DescentSample D), IsDescent D lo hi κ π Q

/-- A descent of replay kernels which starts from a coupling of the level `lo` laws of `U_k`
and of the reference ends in a coupling of the level `hi` laws (P2:L5615–5621): each run
follows the forward kernel of the reference, which `U_k` shares below level `k`. -/
def TiltDescentMarginal.Stmt : Prop :=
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
    Bg.IsCoupling ((E.Uk k T).map (Cal.Run.v hi)) (E.P.map (Cal.Run.v hi))
      (Q.map fun ω => ω.1 hi)

/-- The anchor windows of a fixed finite set of offsets have bounded diameter and
multiplicity on the terminal grid, uniformly in the period and the depth. -/
def TiltAnchorWindows.Stmt : Prop :=
  ∀ A : Finset (Site 0 0), A.Nonempty → ∃ diam mult : ℕ,
  ∀ (s : Schedule) (hs : s.Valid) (j : ℕ) (hj : j ≤ s.J),
    letI := s.levelNeZero hs true (Fin.last s.J)
    let R := s.sideAt true (Fin.last s.J : Fin (s.J+1))
    let B := fun x : s.LevelSite true (Fin.last s.J) =>
      ((A.image fun a => placed (R' := s.sideAt true (Cal.levelAt s j hj : Fin (s.J+1)))
        s.L j x a)).image (Cal.ancestor s true (Cal.levelAt s j hj) (Fin.last s.J))
    (∀ x, Hist.setDiameter (R := R) (B x) ≤ diam) ∧
    ∀ y, (Finset.univ.filter fun x : s.LevelSite true (Fin.last s.J) => y ∈ B x).card ≤ mult

/-- u.tilt.largecomp (P2:L5695–5711): the probability of a failure component larger than `m`
in the path squares, averaged over the anchors. The step length `ρ` depends on the
intermediate depth; `Cᵢ` depends on the depth and `ρ`, which fix the sizes of the squares, and
not on the cutoff. -/
def TiltLargeComponents.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∀ (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ), 1 ≤ C → (∀ a, 0 < a → a < 1 → 0 < Cs a) →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ (r₀ : ℕ) (c' : ℝ), 1 ≤ r₀ ∧ 0 < c' ∧
    ∀ j ≥ r₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ i > j, ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∃ Cᵢ : ℝ, 0 < Cᵢ ∧
    ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, 0 < δ → ∀ k ≥ i,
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
          (∑ x : G, Q x (largeBad D ii ij ρ m (offsetRadius A) j x.val)) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal (Cᵢ*(1+(m : ℝ))^2*Real.exp (-c'*(H+j)*m) + δ)

/-- u.tilt.pathsum (P2:L5713–5752): off the large-component event the chords at depth `j` are
summed over paths ending at depth `i`, where the runs are close in mean at the offsets of the
last path square. The constant and the rate do not depend on the cutoff `m`; the tolerance
`δ'` for the inner limit is chosen with it. -/
def TiltPathSum.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∀ (C : ℝ) (P : ℕ) (Cs : ℝ → ℝ), 1 ≤ C → (∀ a, 0 < a → a < 1 → 0 < Cs a) →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ C₀ c₀ : ℝ, 0 < C₀ → 0 < c₀ →
    ∃ (r₀ : ℕ) (Cw c : ℝ), 1 ≤ r₀ ∧ 0 < Cw ∧ 0 < c ∧
    ∀ j ≥ r₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ i > j, ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, 0 < δ →
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ k ≥ i,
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
          (∀ a ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) j i),
            (∑ x : G, ∫⁻ z, edist (z.1 (placed s.L i x.val a)) (z.2 (placed s.L i x.val a))
              ∂π x) / (G.card : ℝ≥0∞) ≤
              ENNReal.ofReal (C₀ * Real.exp (-c₀*(H+i)) + δ')) →
        ∀ Q : G → Measure (DescentSample D), (∀ x, IsDescent D ii ij κ (π x) (Q x)) →
          (∑ x : G, ∫⁻ ω in (largeBad D ii ij ρ m (offsetRadius A) j x.val)ᶜ,
            ∑ a ∈ A, edist ((ω.1 ij).1 (placed s.L j x.val a))
              ((ω.1 ij).2 (placed s.L j x.val a)) ∂Q x) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal (Cw * A.card * Real.exp (-c*i) + δ)

end SigmaModel
