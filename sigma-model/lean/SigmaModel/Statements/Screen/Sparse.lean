module

public import SigmaModel.Defs.Screen.Profiles
public import SigmaModel.Defs.Cluster.Reversal
public import SigmaModel.Defs.Loc.Pressure

/-!
# Separated trace products and bad vertices
u.s1415.aproduct and u.s1415.badprob, L6134–L6143 and L6159–L6167.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg

/-- u.s1415.aproduct, L6134–L6141. Uses LocTileMoment.Stmt,
FormCalc.TraceRatioBounds.Stmt, Bg.CondLawTransport.Stmt and Hölder. The moment and
excess inputs are ScreenEntry.Stmt. Each index specifies a square by its
lower corner and level. Factors are bounded on the finite torus. -/
def ScreenSparseTraceProduct.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → IsDyadic L → ∀ K : ℝ, 0 < K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (β p : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    IsPressure n β p →
    let r₀ := L ^ J
    let W := screenWidth r₀
    let R := 2 * W
    ∀ [NeZero R], excess n β p R R ≤ K →
    (∀ j ≤ J, ∀ a : Site R R,
      eLpNorm (screenTraceTest L r₀ j β (B j) a) 12 (torusLaw β R R n) ≤ ENNReal.ofReal K) →
    ∀ (t w : ℕ) [NeZero t] [NeZero w], R ∣ t → R ∣ w →
    ∀ I : Finset (Site t w × ℕ), (∀ a ∈ I, a.2 ≤ J) →
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → 4 * W ≤ siteMaxDist a.1 b.1) →
    (∫ q, ∏ a ∈ I, screenTraceTest L r₀ a.2 β (B a.2) a.1 q ^ 2
      ∂torusLaw β t w n) ≤ C ^ I.card

open Classical in
/-- u.s1415.badprob, the weighted replacement at L6163. Uses
ScreenBadLocal.Stmt, ScreenBadUnion.Stmt, ScreenHomotopy.Stmt, ScreenGridRotation.Stmt and
ScreenTraceMaximum.Stmt. The weight may vanish. After normalising the exterior
weight, the maximizing square is chosen before successive replacements.
The weight is required to be bounded and measurable, as are the event indicators. -/
def ScreenBadReplace.Stmt : Prop :=
  ∀ (n L : ℕ) (hn : 3 ≤ n), 2 ≤ L → ∀ (K ε : ℝ), 0 < K → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J k : ℕ), IsScreenScaleData n L J K β B →
    let r₀ := L ^ J
    let S := screenSpacing L k r₀
    ∀ (a b t w : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    ScreeningTorus a b S t w →
    ∀ (o : Site t w) (v : Site a b) (η : Config (Site t w) n),
    let X := screenBox S (screenVertex o S v)
    let bad := fun q => screenBadWitness hn β ε o S η q v
    ∀ (F : Config (Site t w) n → ℝ), Measurable F →
    (∃ C₀, ∀ q, 0 ≤ F q ∧ F q ≤ C₀) →
    (∀ q q', Set.EqOn q q' (↑X : Set (Site t w))ᶜ → F q = F q') →
    let μ := torusLaw β t w n
    ∃ A : Config (Site t w) n → ℝ,
      ((A = fun _ => 1) ∨
      (∃ j ≤ J, ∃ z ∈ X, square z (L ^ j) ⊆ X ∧
        A = fun q => screenTraceTest L r₀ j β (B j) z q ^ 2)) ∧
      (∫ q, F q * (if bad q then 1 else 0) ∂μ) ≤
        (C / (1 + (k : ℝ) * Real.log L)) * ∫ q, F q * A q ∂μ

/-- u.s1415.badprob, L6159–L6167. Uses ScreenBadReplace.Stmt,
ScreenSparseTraceProduct.Stmt and ScreenChainGeometry.Stmt.
The exponent counts separated vertices, including the empty set.
Measurability is supplied by ScreenBadLocal.Stmt. -/
def ScreenBadProbability.Stmt : Prop :=
  ∀ (n L : ℕ) (hn : 3 ≤ n), 2 ≤ L → IsDyadic L → ∀ (K ε : ℝ), 0 < K → 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (β p : ℝ) (B : ℕ → ℝ) (J k : ℕ), IsScreenScaleData n L J K β B →
    IsPressure n β p →
    let r₀ := L ^ J
    let W := screenWidth r₀
    let R := 2 * W
    let S := screenSpacing L k r₀
    ∀ [NeZero R], excess n β p R R ≤ K →
    (∀ j ≤ J, ∀ a : Site R R,
      eLpNorm (screenTraceTest L r₀ j β (B j) a) 12 (torusLaw β R R n) ≤ ENNReal.ofReal K) →
    4 * W + 4 ≤ S →
    ∀ (a b t w : ℕ) [NeZero a] [NeZero b] [NeZero t] [NeZero w],
    R ∣ t → R ∣ w → ScreeningTorus a b S t w →
    ∀ (o : Site t w) (η : Config (Site t w) n),
      ScreenBadVertexBound (torusLaw β t w n) siteMaxDist (fun q (v : Site a b) =>
        screenBadWitness hn β ε o S η q v) (ENNReal.ofReal (C / (1 + (k : ℝ) * Real.log L)))

end SigmaModel

