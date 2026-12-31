module

public import SigmaModel.Defs.Mass.Periods
public import SigmaModel.Defs.Scales
public import SigmaModel.Statements.Model.Trace

/-!
# e.mass.window, e.mass.one, l.mass.sides (L6200–L6240)

The pressure window is stated only for legal sides. Common tests are functions
of one fixed array of spins, read in each period. The bounded-ratio estimate is
already `CountBoundedWindow.Stmt` (L6204–L6207).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

/-- e.mass.one, L6225–L6232. Integrate the path inside the occupied rows with
the insertion, keeping its endpoint rows. At one row the insertion is a
multiplication operator. The two paths in the squared norm read opposite
directions on disjoint row sets. Use `RowPartitionCycle.Stmt` and the Hilbert–
Schmidt kernel product and cyclicity. Bounded measurable insertions give
integrability on each finite path. -/
def MassOneInsertion.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ β : ℝ, 0 < β →
  ∀ (t t' u w k : ℕ) [NeZero t] [NeZero t'] [NeZero u] [NeZero w],
    3 ≤ t → 3 ≤ t' → 3 ≤ u → 3 ≤ w → 1 ≤ k → k ≤ t → 2 * k ≤ t' → t' + u = 2 * t →
  ∀ (a : ℤ) (V : Config (Fin k × ZMod w) n → ℝ), Measurable V →
    (∀ q, 0 ≤ V q) → (∃ B : ℝ, ∀ q, V q ≤ B) →
  let ν := productUnif (Fin w) n
  let E := Bg.OperatorL2 ν
  ∀ (K : E →L[ℂ] E), Bg.RepresentsKernel ν ν (rowTransferKernel β) K →
  ∀ (ι : Type) (e : HilbertBasis ι ℂ E) (ev : ι → ℝ) (P : ℝ → E →L[ℂ] E),
    Bg.TraceClass.IsEigenbasis K e ev → Bg.TraceClass.IsPowers e ev P →
    ∃ B : E →L[ℂ] E,
      let m : ℝ := (t' : ℝ) - 2 * k + 1
      let b := ((t : ℝ) - k + 1)
      Bg.traceInBasis e (P b * B) =
          ((partitionFn β t w n * ∫ q, massReadRows a V q ∂torusLaw β t w n : ℝ) : ℂ) ∧
      Bg.hsNormSq e (P (1 / 2) * B * P (m / 2)) =
        partitionFn β t' w n *
          ∫ q, massReadRows a V q * V (fun i => q (((a - 1 - i.1.val : ℤ) : ZMod t'), i.2))
            ∂torusLaw β t' w n

/-- e.mass.one, L6219–L6233. Use `MassOneInsertion.Stmt` and
`Bg.TraceHalfPowers.Stmt`, then Cauchy–Schwarz on the two disjoint reflected
row sets. Measurability follows from `measurable_massReadRows`, and boundedness
gives integrability under each normalized Gibbs law. -/
def MassOneBounded.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ β : ℝ, 0 < β →
  ∀ (t t' u w k : ℕ) [NeZero t] [NeZero t'] [NeZero u] [NeZero w],
    3 ≤ t → 3 ≤ t' → 3 ≤ u → 3 ≤ w → 1 ≤ k → k ≤ t → 2 * k ≤ t' → t' + u = 2 * t →
  ∀ (a : ℤ) (V : Config (Fin k × ZMod w) n → ℝ), Measurable V →
    (∀ q, 0 ≤ V q) → (∃ B : ℝ, ∀ q, V q ≤ B) →
    (∫ q, massReadRows a V q ∂torusLaw β t w n) ≤
      Real.sqrt (partitionFn β t' w n * partitionFn β u w n) / partitionFn β t w n *
        Real.sqrt (∫ q, massReadRows a V q ^ 2 ∂torusLaw β t' w n)

/-- e.mass.one, L6219–L6225. Truncate a measurable nonnegative insertion and
pass to the limit in the extended nonnegative integrals. The bounded case is
`MassOneBounded.Stmt`. With finite right-hand
side this also implies integrability in the original period. -/
def MassOne.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ β : ℝ, 0 < β →
  ∀ (t t' u w k : ℕ) [NeZero t] [NeZero t'] [NeZero u] [NeZero w],
    3 ≤ t → 3 ≤ t' → 3 ≤ u → 3 ≤ w → 1 ≤ k → k ≤ t → 2 * k ≤ t' → t' + u = 2 * t →
  ∀ (a : ℤ) (V : Config (Fin k × ZMod w) n → ℝ), Measurable V → (∀ q, 0 ≤ V q) →
    (∫⁻ q, ENNReal.ofReal (massReadRows a V q) ∂torusLaw β t w n) ≤
      ENNReal.ofReal
        (Real.sqrt (partitionFn β t' w n * partitionFn β u w n) / partitionFn β t w n) *
      (∫⁻ q, ENNReal.ofReal (massReadRows a V q ^ 2) ∂torusLaw β t' w n) ^ (1 / 2 : ℝ)

/-- l.mass.sides, L6209–L6214, L6235–L6239. Apply `MassOne.Stmt` in both
coordinates with the area cancellation from `MassPressureWindow`. The constants
are uniform in the exponent. An empty square carries a constant test. -/
def MassSides.Stmt : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ), 3 ≤ n → ∀ β pressure : ℝ, 0 < β → IsPressure n β pressure →
  ∀ (R P : ℕ) [NeZero R] [NeZero P], 3 ≤ R → 3 ≤ P →
    IsDyadic P → (R : ℝ) / Real.sqrt 2 ≤ P → (P : ℝ) ≤ Real.sqrt 2 * R →
    MassPressureWindow n β pressure C₀ R →
  ∀ (a : Site 0 0) (s : ℕ), 4 * s ≤ R →
  ∀ (F : Config (square a s) n → ℝ), Measurable F → ∀ p : ℝ, 1 ≤ p →
    let g := fun (T : ℕ) => massRead (t := T) (w := T) Subtype.val F
    eLpNorm (g R) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal C * eLpNorm (g P) (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ∧
    eLpNorm (g P) (ENNReal.ofReal p) (torusLaw β P P n) ≤
      ENNReal.ofReal C * eLpNorm (g R) (ENNReal.ofReal (4 * p)) (torusLaw β R R n)

end SigmaModel
