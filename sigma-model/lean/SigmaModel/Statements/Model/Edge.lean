module

public import SigmaModel.Defs.Plane
public import SigmaModel.Statements.Bg.Oper.Edge
public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity

/-!
# u.model.edge

The spectral meaning of the real transfer quotients (L285–L298).
Used by t.mass.plane and u.s1415.edge (L6596–L6623). The even-torus reflection bounds
come from the periodic limit and b.rp. The completion is taken off constants in
the full or O(n)-invariant sector, as specified at L295–L298.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

universe u

/-- Real test functions in a centred reflection sector. Their complex span is
obtained from real and imaginary parts, which are centred in the same sector. -/
def IsTransferTest {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (S : (Config (Site 0 0) n → ℝ) → Prop) (F : Config (Site 0 0) n → ℝ) : Prop :=
  IsHalfLocal F ∧ S F ∧ (∫ q, F q ∂μ) = 0

/-- A supplied completion and its transfer, specified by the form and translated
form on a dense collection of complex tests. The real pairings are complex
equalities, so mixed real-imaginary terms cancel in a diagonal Rayleigh quotient. -/
structure IsPlaneTransfer {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (S : (Config (Site 0 0) n → ℝ) → Prop) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : (Config (Site 0 0) n → ℝ) → H) (T : H →L[ℂ] H) : Prop where
  pairing : ∀ F G, IsTransferTest μ S F → IsTransferTest μ S G →
    inner ℂ (J F) (J G) = (reflForm μ F G : ℂ)
  shift_pairing : ∀ F G, IsTransferTest μ S F → IsTransferTest μ S G →
    inner ℂ (J F) (T (J G)) = (reflForm μ F (fun q => G (shiftOne q)) : ℂ)
  dense : Dense {v | ∃ F G, IsTransferTest μ S F ∧ IsTransferTest μ S G ∧
    v = J F + (Complex.I : ℂ) • J G}
  positive : T.IsPositive
  contraction : ‖T‖ ≤ 1

/-- Existence of the plane transfer on each centred sector. Use b.rp and the
iterated Cauchy–Schwarz estimate of b.edge. -/
def PlaneTransfer.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Config (Site 0 0) n)), IsPlaneLimit β μ →
    ∀ inv : Bool,
      let S := fun F : Config (Site 0 0) n → ℝ => inv = true → IsOInvariant F
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (J : (Config (Site 0 0) n → ℝ) → H) (T : H →L[ℂ] H), IsPlaneTransfer μ S J T

/-- Real local Rayleigh quotients and the real spectrum have the same upper edge.
The least-upper-bound formulation also covers a trivial centred space.
-/
def TransferEdge.Stmt : Prop :=
  ∀ {n : ℕ} (μ : Measure (Config (Site 0 0) n))
    (S : (Config (Site 0 0) n → ℝ) → Prop) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : (Config (Site 0 0) n → ℝ) → H) (T : H →L[ℂ] H), IsPlaneTransfer μ S J T →
    ∀ ρ : ℝ, IsLUB (transferRatios μ S) ρ ↔ IsLUB (spectrum ℝ T) ρ

end SigmaModel
