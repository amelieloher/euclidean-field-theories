module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Statements.Spin.Means

/-!
# p.cal.scalar, P2:L4979–4993,L5083–5125
The strength exponent uses Paper 1 spinNu at degree one. Forward indices
are used throughout: j ≥ k means paper's j ≤ k. Sitewise Lp means a uniform
bound over sites with a MemLp guard.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

/-- Arbitrary-start reverse runs enter through their actual pointwise kernels. -/
def Cal.Supported {X : Type*} [MeasurableSpace X] (ν : Measure X) (A : Set X) : Prop :=
  IsProbabilityMeasure ν ∧ ν Aᶜ = 0

/-- The vector approximation, including the controlled-restart version
used in P2:L5094–5111,L5147. Moment constants are fixed at all orders
before asking for an output moment. Uniform in H for controlled restarts. -/
def CalScalarControlled.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
    ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Supported ν (levelSupport D r.t true w) →
      let μ := E.restart w ν
      (∀ q : ℝ≥0, 1 ≤ q → bondLp true w hs μ q ≤ Cp q * spinNoise (D.b w.val)) →
      ∀ i : Fin (s.J+1), i ≤ w →
      fieldLpLe μ p (fun z x => z.U D i x - (z.v i x : Amb s.n))
        (C * spinNoise (D.b i.val))

/-- First clause of p.cal.scalar for starts at zero, P2:L4980–4983.
The moment constant may depend on H. -/
def CalScalarApprox.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ ν : Measure (Level s true (Fin.last s.J)),
      Supported ν (levelSupport D r.t true (Fin.last s.J)) →
    ∀ i : Fin (s.J+1), fieldLpLe (E.fromEnd ν) p
      (fun z x => z.U D i x - (z.v i x : Amb s.n)) (C * spinNoise (D.b i.val))

/-- The universal reverse-start moment bound (P2:L4992,L5111).
The maximum in paper depth corresponds to the minimum in forward indices. -/
def CalScalarMoments.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
    ∀ i : Fin (s.J+1),
      fieldLpLe (E.givenV w V) p (fun z x => z.X hs i x)
        (C * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1)

/-- Scalar tail at a separated pair of levels (P2:L4984–4987,L5109).
The lag multiplier is independent of H; the error constant may depend on H. -/
def CalScalarTail.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∀ M : ℝ, 0 < M →
    ∃ B : ℝ, 0 < B ∧ ∀ H ≥ H₀, ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
    ∀ E : Reference D true, E.Valid r →
    ∀ ν : Measure (Level s true (Fin.last s.J)),
      Supported ν (levelSupport D r.t true (Fin.last s.J)) →
    ∀ (i j : Fin (s.J+1)), i ≤ j →
      B * logScale (D.b i.val)^2 ≤ (j.val-i.val : ℕ) →
      fieldLpLe (E.fromEnd ν) p
        (fun z x => z.X hs j x - E.meanX i j (z.v i) x) (C * (D.b i.val)^(-M))

/-- One deterministic lambda for all moments, accuracies and reverse runs.
P2:L4988–4991,L5113–5124. The threshold ensures the requested number of
averages fits in the tower; convergence is uniform in the torus and beta. -/
def CalScalarBump.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ (lam : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      Reference D true → Fin (s.J+1) → ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
        ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
        ∀ (E : Reference D true), E.Valid r →
        ∀ i : Fin (s.J+1), k₀ ≤ depth i →
          bumpLag (D.b i.val) ≤ depth i ∧ |lam s hs D E i - 1| ≤ ε) ∧
      ∀ p : ℝ≥0, 1 ≤ p → ∀ M : ℝ, 0 < M →
      ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ (E : Reference D true), E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (i j : Fin (s.J+1)), k₀ ≤ depth i → i ≤ j →
        j.val - i.val = bumpLag (D.b i.val) →
        fieldLpLe (E.fromEnd ν) p
          (fun z => bumpAverage s hs true r.φ i j
            (fun x => z.U D i x - lam s hs D E i • (z.v i x : Amb s.n)))
          (C * (D.b i.val)^(-M))

end SigmaModel

