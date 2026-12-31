module

public import SigmaModel.Defs.Cluster.Reversal
public import SigmaModel.Statements.Screen.Entry

/-!
# Exponential screening on rectangular tori
t.scr.decay, L6123–L6129 and L6169–L6191.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- t.scr.decay, scale choices at L6143 and L6181–L6185.
The separation threshold and the dyadic period threshold are fixed before β and r₀. -/
def ScreenSpacingThreshold.Stmt : Prop :=
  ∀ L : ℕ, 2 ≤ L → IsDyadic L → ∃ ε : ℝ, 0 < ε ∧
    ∀ D : ℝ, 0 < D → ∃ (k A₀ : ℕ), 1 ≤ A₀ ∧
      0 ≤ D / (1 + (k : ℝ) * Real.log L) ∧
      2 * ε + D / (1 + (k : ℝ) * Real.log L) ≤ (1 / 50 : ℝ) ^ (31 ^ 2 : ℕ) ∧
      ∀ r₀ : ℕ, 0 < r₀ →
      let S := screenSpacing L k r₀
      let R := 2 * screenWidth r₀
      4 * screenWidth r₀ + 4 ≤ S ∧
      ∀ (a b : ℕ), A₀ ≤ 2 ^ a → A₀ ≤ 2 ^ b →
        R ∣ 2 ^ a * r₀ ∧ R ∣ 2 ^ b * r₀ ∧
        ∃ a' b', ScreeningTorus a' b' S (2 ^ a * r₀) (2 ^ b * r₀)

/-- t.scr.decay, chain summation at L6186–L6190. Uses
ScreenChainCount.Stmt, ScreenChainReach.Stmt and ScreenChainGeometry.Stmt.
A finite-valued selected set needs only measurable inclusion events.
The shared-corner case uses the probability bound one. -/
def ScreenConnectionBound.Stmt : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    ScreeningTorus a b S t w →
    ∀ (J : Ω → Finset (Site a b)),
      (∀ V : Finset (Site a b),
        MeasurableSet {q | V ⊆ J q} ∧ μ {q | V ⊆ J q} ≤ (1 / 50 : ℝ≥0∞) ^ V.card) →
    ∀ (o x y : Site t w),
      let Cx := screenCorners (screenOwner a b o S x)
      let Cy := screenCorners (screenOwner a b o S y)
      let A := {q | screenConnects screenUnitBall (J q) Cx Cy}
      MeasurableSet A ∧ μ A ≤ ENNReal.ofReal (C * Real.exp (-c * (siteDist x y : ℝ) / S))

/-- t.scr.decay, L6169–L6190 at fixed S. Uses ScreenAllSelected.Stmt,
ScreenConnectionBound.Stmt, ScreenJointSelection.Stmt, ScreenReversal.Stmt and
ScreenBadLocal.Stmt. The initial labels are uniform; the rotation of the first
coordinate gives cancellation on the disconnected event. Orthogonal invariance
reduces the dot product to n first-coordinate products. -/
def ScreenDecayAtGrid.Stmt : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (a b t w S : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    ScreeningTorus a b S t w →
    ∀ (β ε δ : ℝ), 0 < β → 0 < ε → 0 ≤ δ →
      2 * ε + δ ≤ (1 / 50 : ℝ) ^ (31 ^ 2 : ℕ) →
    ∀ (o : Site t w) (η : Config (Site t w) n),
      ScreenBadVertexBound (torusLaw β t w n) siteMaxDist (fun q (v : Site a b) =>
        screenBadWitness hn β ε o S η q v) (ENNReal.ofReal δ) →
    ∀ x y : Site t w, |∫ q, ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ ∂torusLaw β t w n| ≤
      C * Real.exp (-c * (siteDist x y : ℝ) / S)

/-- t.scr.decay, L6123–L6129. Uses ScreenEntry.Stmt, ScreenBadProbability.Stmt,
ScreenSpacingThreshold.Stmt, ScreenDecayAtGrid.Stmt and RotorCorrelationNonnegative.Stmt.
The dimension, dyadic observation scale and terminal stiffness are fixed first.
The entry data and decay use the same j₀. Continuity and compactness give integrability. -/
def ScreenDecay.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ (L : ℕ), L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ (j₀ A₀ : ℕ) (C c β₀ : ℝ), 1 ≤ A₀ ∧ 0 < C ∧ 0 < c ∧ H ≤ β₀ ∧
    (∃ c₀ K, HasScreenEntry n L H j₀ c₀ K β₀) ∧
    ∀ β ≥ β₀,
      j₀ ≤ gridTop n L H β ∧
      let r₀ := screenBase n L j₀ H β
      ∀ (a b t w : ℕ) [NeZero t] [NeZero w],
        A₀ ≤ 2 ^ a → A₀ ≤ 2 ^ b → t = 2 ^ a * r₀ → w = 2 ^ b * r₀ →
        ∀ x y : Site t w,
          let G := ∫ q, ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ ∂torusLaw β t w n
          0 ≤ G ∧ G ≤ C * Real.exp (-c * (siteDist x y : ℝ) / rBeta n β)

end SigmaModel
