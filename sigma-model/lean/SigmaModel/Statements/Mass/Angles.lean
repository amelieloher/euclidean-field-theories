module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Statements.Mass.Rotation
public import SigmaModel.Statements.FormCalc.Operators

/-!
# x.s1415.angletests, u.s1415.trial, u.s1415.pairingid and t.mass.angles

L6272–L6295 and L6342–L6380. The uncentred functions use the literal Mob
direction at lifted offsets and the common chord formula on any period.
-/

@[expose] public section

open MeasureTheory SigmaModel.FormCalc
open scoped ContDiff InnerProductSpace

namespace SigmaModel

noncomputable section

/-- L6288–L6292, L6342–L6347. Use `MassLocalDirections`, the chain rule, and
the embedding bound of `MassLocalPeriod.Stmt`. At fixed stiffness data the
literal uncentred test is the same continuous function of the lifted cells. -/
def MassAngleMoments.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L → IsDyadic L →
  ∀ (H : ℝ) (mStar : ℕ) (ρ : ℝ → ℝ) (smoothing a C₀ : ℝ), 2 ≤ H →
  1 ≤ mStar → 0 < a → 0 ≤ C₀ → MassLocalDirections (n := n) (L := L) H mStar ρ smoothing a C₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → ∃ B₀ : ℝ, 1 ≤ B₀ ∧
  ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
    B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R → ∀ o : Site R R,
    let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h o
    let G := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
      (o + massAngleAcross (L ^ j))
    MassAngleNorms β C (L ^ j) h o (massAngleLong (L ^ j) (L ^ h)) F G

/-- L6348–L6359. The angle derivative has positive second moment. Use the first
side of `MassTests.Stmt` with weight one, the chord and length bounds,
and `∑ A² = -(n-1) I` for `planes n`. The derivative weights are continuous
on the finite spin space. -/
def MassAngleNondegenerate.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L → IsDyadic L →
  ∀ (H : ℝ) (mStar : ℕ) (ρ : ℝ → ℝ) (smoothing a C₀ : ℝ), 2 ≤ H →
    1 ≤ mStar → 0 < a → 0 ≤ C₀ →
    MassLocalDirections (n := n) (L := L) H mStar ρ smoothing a C₀ →
    MassLocalCosts n L mStar H a C₀ →
  ∃ η : ℝ, 0 < η ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀, ∃ B₀ : ℝ, 1 ≤ B₀ ∧
  ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
    B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R → ∀ o : Site R R,
    let ℓ := L ^ j
    let v := massAngleLong (R := R) ℓ (L ^ h)
    let y := mobDirection (n := n) (L := L) ρ smoothing B j
    let Y := fun a q => y (ambient (mobCellSpins a q))
    η ≤ ∫ q, ∑ A ∈ planes n,
      (massAngleWeight (Real.sqrt (B j / h)) (planeGen A.1 A.2) (Y o q) (Y (o + v) q)) ^ 2
        ∂torusLaw β R R n

/-- u.s1415.trial, L6361–L6373. Move the weight to a transverse cell outside the short box
and use both sides of `MassTests.Stmt`. The loss is `O(√((1+k)/h))` with `k = ⌊δ h⌋₊`.
Use `MassAngleNondegenerate.Stmt`, `MassTests.Stmt` and `MassLocalDirections`. The weight has
finite support and is continuous. -/
def MassAngleTrial.Stmt : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L → IsDyadic L →
  ∀ (H : ℝ) (mStar : ℕ) (ρ : ℝ → ℝ) (smoothing a C₀ : ℝ), 2 ≤ H →
    1 ≤ mStar → 0 < a → 0 ≤ C₀ →
    MassLocalDirections (n := n) (L := L) H mStar ρ smoothing a C₀ →
    MassLocalCosts n L mStar H a C₀ →
  ∃ (η δ : ℝ) (h₀ : ℕ), 0 < η ∧ 0 < δ ∧ δ < 1 / 2 ∧ 1 ≤ h₀ ∧
  ∀ h ≥ h₀, ∃ B₀ : ℝ, 1 ≤ B₀ ∧
  ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
    B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R →
    let k := ⌊δ * h⌋₊
    let M := L ^ k * L ^ j
    (M : ℝ) * Real.sqrt h ≤ (L : ℝ) ^ h * (L : ℝ) ^ j ∧
    ∀ o : Site R R,
      let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h o
      MassRealTrial (torusLaw β R R n) (F ∘ ambient) η (M * Real.sqrt (h / β))

/-- L6373–L6377, u.s1415.pairingid. This specialization of
`FormCalc.MassPairing.Stmt` and the real minimizer turns a real trial bound
into a diagonal pairing bound. The classes are sourced from smooth functions
on the compact torus. Use continuity of the pairing at the zero shift. -/
def MassAnglePairingLower.Stmt : Prop :=
  FormCalc.MassPairing.Stmt →
  ∀ n : ℕ, 3 ≤ n → ∀ (β : ℝ) (R : ℕ) [NeZero R], 0 < β → 3 ≤ R →
  ∀ (F : (Site R R → Amb n) → ℝ), ContDiff ℝ ∞ F →
  ∀ (η scale : ℝ), 0 < η → 0 ≤ scale →
    let μ := torusLaw β R R n
    let f := funCls (𝕜 := ℂ) μ fun q => (F (ambient q) : ℂ)
    MassRealTrial μ (F ∘ ambient) η scale →
    ∀ z : ℝ, 0 ≤ z → z * scale ^ 2 ≤ 1 → η ^ 2 / 2 ≤ (massPairing μ z f f).re

/-- L6377–L6379. The diagonal perturbation bound uses the operator contraction
of `FormCalc.massPairing` at positive shifts, and centring at zero.
Use the resolvent of the closed graph and `FormCalc.MassPairing.Stmt`. -/
def MassAnglePairingCompare.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (β : ℝ) (R : ℕ) [NeZero R], 0 < β → 3 ≤ R →
  ∀ (z : ℝ), 0 ≤ z →
    let μ := torusLaw β R R n
    ∀ g f : FormSp ℂ μ 0,
      (massPairing μ z f f).re - (massPairing μ z g f).re ≤ ‖g - f‖ * ‖f‖

/-- t.mass.angles, L6288–L6295 and L6342–L6380, with the common size
condition from the corrected statement. The same ambient tests apply to every admitted torus. -/
def MassAngles.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ ρ : ℝ → ℝ, IsMobMollifier ρ →
  ∃ L₀ : ℕ, 2 ≤ L₀ ∧
  ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
  ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
  ∃ smoothing : ℝ, 0 < smoothing ∧
  ∀ mStar : ℕ, 1 ≤ mStar → ∀ a C₀ : ℝ, 0 < a → 0 ≤ C₀ →
    ∃ (C η : ℝ) (h₀ : ℕ), 0 < C ∧ 0 < η ∧ 1 ≤ h₀ ∧
    ∀ h ≥ h₀, ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
      B₀ ≤ B j → MassAdmittedSide n L mStar H a C₀ β R → ∀ o : Site R R,
      let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h o
      let G := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
        (o + massAngleAcross (L ^ j))
      let μ := torusLaw β R R n
      MassAngleNorms β C (L ^ j) h o (massAngleLong (L ^ j) (L ^ h)) F G ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ β / ((L : ℝ) ^ (2 * h) * ((L : ℝ) ^ j) ^ 2) →
        η ≤ (massPairing μ z (funCls μ fun q => (G (ambient q) : ℂ))
          (funCls μ fun q => (F (ambient q) : ℂ))).re

end

end SigmaModel


