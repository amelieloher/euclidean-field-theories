module

public import SigmaModel.Defs.Moves.Families

/-!
# u.cpt.triangular-maps, l.cpt.count (P2:L1708–1722, L1762–1767)
# p.cpt.history support (P2:L1839–1857, L1957)

Area change under smooth sphere-product maps, parameter measurability,
and the retest charge independent of probabilities.
-/

@[expose] public section

open SigmaModel.Compact MeasureTheory
open scoped ContDiff
namespace SigmaModel

/-- Area change for a smooth invertible sphere-product map. P2:L1722,
L1839–1845. Radial lift has unit radial multipliers. -/
def CompactAreaChange.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ), 3 ≤ n →
    ∀ F : Config X n ≃ Config X n,
      Measurable F → Measurable F.symm →
      ContDiffOn ℝ 1 (radialMap F) (ambientChart Set.univ) →
      ContDiffOn ℝ 1 (radialMap F.symm) (ambientChart Set.univ) →
      (∀ q, 0 < areaJac F q ∧ areaJac F.symm (F q) * areaJac F q = 1) ∧
      Measurable (areaJac F) ∧ Measurable (areaJac F.symm) ∧
      (productUnif X n).map F =
        (productUnif X n).withDensity (fun q => ENNReal.ofReal (areaJac F.symm q))

/-- Joint mark measurability of the Jacobian follows by finite differences
of the ambient radial lift. P2:L1787–1789, L1839–1845. -/
def CompactMarkJacobian.Stmt : Prop :=
  ∀ (X Ω : Type) [Fintype X] [MeasurableSpace Ω] (n : ℕ), 3 ≤ n →
    ∀ F : Ω → Config X n → Config X n,
      Measurable (fun z : Ω × Config X n => F z.1 z.2) →
      (∀ mark, ContDiffOn ℝ 1 (radialMap (F mark)) (ambientChart Set.univ)) →
      Measurable (fun z : Ω × Config X n => areaJac (F z.1) z.2)

/-- Noise maps preserve the mean-relative chord during spin transport;
separate noise flow has a uniform drop given the support threshold.
P2:L1710–1722. -/
def CompactNoiseFlowDrop.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (δ ν t₀ : ℝ), 0 < δ → 0 < ν →
    3 * ν < Real.sqrt 2 → 0 < t₀ → t₀ ≤ Real.log 2 →
    ∀ (u V : Sph n), δ ≤ ‖(u : Amb n) - V‖ → ‖(u : Amb n) - V‖ ≤ 3 * ν →
    let s := fun t => ‖projectedFlow 1 t u V - (u : Amb n)‖ ^ 2 / 2
    (∀ t, 0 ≤ t → t ≤ t₀ → HasDerivAt s (-s t * (2 - s t)) t ∧
      s 0 * Real.exp (-2 * t) ≤ s t ∧ s t ≤ s 0) ∧
    (∀ t, 0 ≤ t → t ≤ t₀ → s t - s 0 ≤ -δ ^ 2 * t / 8)

/-- Retest counts hold also for arbitrary imposed successes and restricted
test sets: distinct inter-attempt intervals charge distinct failures.
P2:L1762–1767. -/
def CompactRetestCount.Stmt : Prop :=
  ∀ (X Y B J : Type) [DecidableEq B] [Fintype J] [DecidableEq J]
    (block : X → B) (obs : Y → B) (n : ℕ)
    (rules : J → MoveRule X Y B block obs n) (word : List (Attempt rules)),
    (∀ j, (rules j).moving.Nonempty) → resetCondition word →
    ∀ j, let neighbours := Finset.univ.filter fun k =>
          k = j ∨ (rules k).patch ∩ (rules j).patch ≠ ∅
    (word.filter fun a => decide (a.1 = j)).length ≤
      1 + ∑ k ∈ neighbours, ∑ o ∈ (rules k).moving, (word.filter (touches o)).length


/-- A bound on all normalized first derivatives yields a bound in maximum
chord distance, by simultaneous shortest arcs. P2:L1760, L5668. -/
def CompactMoveLipschitz.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ), 3 ≤ n →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Config X n → E) (C : ℝ), 0 ≤ C → smoothBound F 1 C →
    ∀ q q' : Config X n,
      ‖F q - F q'‖ ≤ 2 * C * (⨆ x, ‖(q x : Amb n) - q' x‖)

/-- Uniform bounds on patch multiplicity and degree, including wrapped
neighbourhoods. P2:L1762–1765, L2022, L5697. -/
def CompactMoveGraphDegree.Stmt : Prop :=
  ∀ (X Y J : Type) [Fintype J] (R n : ℕ) [NeZero R], 3 ≤ R →
    ∀ (block : X → Site R R) (obs : Y → Site R R)
      (rules : J → MoveRule X Y (Site R R) block obs n)
      (k D N : ℕ),
      (∀ j, (rules j).moving.Nonempty ∧
        (rules j).moving ⊆ ball (rules j).centre k ∧
        (rules j).patch ⊆ ball (rules j).centre D) →
      (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).moving).card ≤ N) →
      (∀ x, (Finset.univ.filter fun j => x ∈ (rules j).patch).card ≤
        N * (4 * D + 4 * k + 1)^2) ∧
      ∀ j, (Finset.univ.filter fun j' => (rules j').patch ∩ (rules j).patch ≠ ∅).card ≤
        N * (8 * D + 4 * k + 1)^2


/-- The penalty is a finite smooth nearest-neighbour energy. Its match
increment is exact because both ends of affected bonds lie in the matched
neighbourhood. P2:L1186, L1726. -/
def CompactPenaltyRegularity.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ d : Tests, d.Valid →
    ∀ rate : ℝ, 0 < rate →
    ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      IsRegularEnergy d.τ C rate (d.V : Config (Site R R) n → ℝ) ∧
      IncrementMatch true d.τ C rate 1 (d.V : Config (Site R R) n → ℝ)
        (d.V : Config (Site R R) n → ℝ)

/-- Mean guard on the full short-chord chart, including inverse endpoints
that need not lie in the running domain. P2:L1714, L1724, L1798. -/
def CompactChartMeanMargin.Stmt : Prop :=
  ∀ φ : ℝ → ℝ, IsBump φ → ∀ L : ℕ, 10 ≤ L →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧
    ∀ (g : Grid), g.Legal → g.L = L →
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (q : Config g.X n), q ∈ chart τ₀ →
      ∀ Y, 3 / 4 < ‖g.mean φ q Y‖


/-- Ordered site jets of a local function bound its full multilinear
derivative in the maximum norm. This ports CompactPassJets to smoothBound
without a factor depending on the full period. P2:L1760. -/
def CompactLocalJetOperatorBound.Stmt : Prop :=
  ∀ (X E : Type) [Fintype X] [DecidableEq X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (F : Config X n → E) (P : Finset X),
      ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart Set.univ) →
      (∀ q q', (∀ x ∈ P, q x = q' x) → F q = F q') →
    ∀ (q : Config X n) (m : ℕ) (C : ℝ), 1 ≤ m → 0 ≤ C →
      (∀ (I : Fin m → X) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
        ‖jet F q I v‖ ≤ C) →
      ‖iteratedFDeriv ℝ m (normalizedExtension F) (fun x => (q x : Amb n))‖ ≤
        C * (P.card : ℝ)^m

end SigmaModel
