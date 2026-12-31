module

public import SigmaModel.Statements.Count.Continuity
public import SigmaModel.Statements.Count.Contract

/-! # l.count.contract and p.count.rotation/continuity (L6965–L7099) -/

@[expose] public section

open scoped ENNReal

namespace SigmaModel

/-- The quarter-strength bound of `Restore` gives a positive real part (L7017). -/
theorem half_le_re {b : ℝ} {z : ℂ} (hb : 0 ≤ b) (h : ‖z - (b : ℂ)‖ ≤ b / 4) :
    b / 2 ≤ z.re := by
  have h1 := (Complex.abs_re_le_norm (z - (b : ℂ))).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  linarith [(abs_le.1 h1).1]

/-- A fixed remaining depth and a pair of admissible periods (L7055–L7062). -/
def CountDepthDomain (n : ℕ) (φ : ℝ → ℝ) (L : ℕ) (H C₀ : ℝ)
    (Q : ∀ {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'],
      ℕ → Periods G → Periods G' → ℝ → ℝ → Prop) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (U : Periods G) (U' : Periods G') (w w' : ℝ),
    Periods.IsCoarse (ordinaryGrid φ L) U U' → U.Long w → U'.Long w' → (L : ℝ) * w' ≤ w →
    C₀ * stepM n L H j ≤ w → C₀ * stepM n L H (j - 1) ≤ w' → Q j U U' w w'

/-- The fixed sampling data and complex input line of L6976 and L7030. -/
def CountRuleOnDisk (Q : ∀ {n : ℕ} {e v : Amb n} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'], IsFrame e v → StepData → Periods G → Periods G' →
    (ℂ → CountRemainder n G) → Set ℂ → Prop) : Prop :=
  CountContinuityFrame fun {n} {_ _} h T V 𝒞 φ L H P Dlog W Kc C₀ =>
  CountDepthDomain n φ L H C₀ fun j U U' w _ =>
    ∀ i, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ F : CountTower, F = T ∨ F = V →
      ∀ a d : CountRemainder n _, ∀ t : ℂ, ∀ R R' : ℝ, 0 < R → R < R' →
        (∀ z ∈ Metric.ball t R', (a.line d z).Admitted U turnCodes s i 7 32 4 w) →
        Q h (F.stepData 𝒞 s i b W Kc) U U' (a.line d) (Metric.ball t R)

/-- Part 1, from `Restore` at `disk = true`, orders seven and eight. -/
def CountRuleRestores.Stmt : Prop :=
  CountContinuityFrame fun h T V 𝒞 φ L H P Dlog W Kc C₀ =>
    CountRestores (countRule h) T V 𝒞 φ L H P Dlog W Kc C₀


/-- Holomorphy of all the restored lists in the disk (L7030–L7033). -/
def CountRuleHolomorphic.Stmt : Prop :=
  CountRuleOnDisk fun h X U U' a S =>
    CountRemainder.Holomorphic U' X.u' 7
      (fun z => (countRule h _ _ X U U' (a z)).remainder) S

/-- The two unrestricted raw outputs on the plane and the current torus (L7064–L7092).
The intermediate lists contain no counterterms. -/
noncomputable def countRawLists {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepData) (U : Periods G) (U' : Periods G') (a : CountRemainder n G) :
    CountRemainder n G' :=
  let Y := X.onTorus U U' a.smooth a.cover
  let Z := X.onPlane a.bulk
  ⟨Z.smoothOut, Z.coverOut, 0, 0, Y.smoothOut, Y.coverOut⟩

/-- One input and two towers, after restoration (L7055–L7092).
Use the raw estimate and the formulas of `Restoration`. -/
def CountRuleNear.Stmt : Prop :=
  CountContinuityFrame fun {n} {_ _} h T V 𝒞 φ L H P Dlog W Kc C₀ =>
  ∀ j : ℕ, 1 ≤ j →
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    (U : Periods G) (U' : Periods G') (w w' : ℝ),
    Periods.IsCoarse (ordinaryGrid φ L) U U' → U.Long w → U'.Long w' → (L : ℝ) * w' ≤ w →
    C₀ * stepM n L H j ≤ w → C₀ * stepM n L H (j - 1) ≤ w' →
    ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      ∀ b : ℝ, s.InRange i b → ∀ e : CountRemainder n G, e.Admitted U turnCodes s i 8 64 2 w →
        ((countRule h G G' (T.stepData 𝒞 s i b W Kc) U U' e).remainder -
          (countRule h G G' (V.stepData 𝒞 s i b W Kc) U U' e).remainder).atLevel
          U' s (i + 1) 7 32 ≤ ENNReal.ofReal ε


/-- Disk admissibility for the segment in the Cauchy estimate (L7030–L7040).
Leave a positive radius margin for holomorphy. The case of zero distance allows every radius. -/
def CountRuleDisk.Stmt : Prop :=
  CountContinuityFrame fun {n} {_ _} _ _ _ _ φ L H P Dlog _ _ C₀ =>
  CountDepthDomain n φ L H C₀ fun j U _ w _ =>
    ∀ i, 0 < i →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      (∀ k ∈ ({i, i + 1} : Set ℕ), 0 < s.δ k ∧ 0 < s.ω k) ∧
      ∀ a d : CountRemainder n _, a.Admitted U turnCodes s i 8 64 2 w →
        d.Admitted U turnCodes s i 8 64 2 w →
        let dist := (d - a).atLevel U s i 7 32
        dist < ∞ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ R : ℝ,
          0 < R → ENNReal.ofReal R * dist ≤ 1 →
          ∃ R' > R, ∀ z ∈ Metric.ball (t : ℂ) R',
            (a.line (d - a) z).Admitted U turnCodes s i 7 32 4 w

/-- The remainder distance uses the triangle inequality on smooth lists (L7094–L7099).
Lowering the exponential weight can only lower the distance. -/
def CountDistanceLaws.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] (U : Periods G) (s : StepScales n) (i : ℕ),
    0 < s.δ i → 0 < s.ω i → ∀ (a b c : CountRemainder n G),
    a.IsSmooth U 7 (s.u i) → b.IsSmooth U 7 (s.u i) → c.IsSmooth U 7 (s.u i) →
    (a - c).atLevel U s i 7 32 ≤ (a - b).atLevel U s i 7 32 + (b - c).atLevel U s i 7 32 ∧
    (a - b).atLevel U s i 7 32 ≤ (a - b).atLevel U s i 7 64

/-- Read an admitted list in the normalized norm (L6953–L6957), possibly lowering
the derivative order and exponent. The real amplitudes are positive. -/
def CountAdmittedNorm.Stmt : Prop :=
  ∀ {n : ℕ} {G : Type} [AddCommGroup G] (U : Periods G) (s : StepScales n)
    (i r r' : ℕ) (p p' B w : ℝ) (sym : Finset (Bool × Bool × Bool))
    (a : CountRemainder n G), 0 < s.δ i → 0 < s.ω i → r' ≤ r → p' ≤ p →
    a.Admitted U sym s i r p B w → a.atLevel U s i r' p' ≤ ENNReal.ofReal B

end SigmaModel
