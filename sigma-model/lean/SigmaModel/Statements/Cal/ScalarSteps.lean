module

public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Spin.Means

/-!
# p.cal.scalar steps, P2:L4998–5111
The common ratios are characterized by the alignment identity. The product
is literal and positive; it is calibrated against the Paper 1 spin means.
The indexing follows forward steps i=0,…,J-1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- Mean of v at the target index, averaged to a coarser level under the
pointwise reverse law from that level. -/
def Cal.alignMean (E : Reference D true) (i w : Fin (s.J+1))
    (e : Sph s.n) (y : s.LevelSite true w) : ℝ :=
  inner ℝ (e : Amb s.n) (∫ z, average s hs true i w (fun x => (z.v i x : Amb s.n)) y
    ∂E.givenV w (fun _ => e))

/-- Exact calibration on every alignment and root. The fallback is one
when the lag does not fit or the strength is below the fixed threshold.
P2:L5011–5021. -/
def Cal.ZSpec (E : Reference D true) (b₀ C : ℝ) (z : Fin s.J → ℝ) : Prop :=
  ∀ i : Fin s.J, let b := D.b (i.val+1 : ℕ)
    let h := longLag b
    0 < z i ∧ |1-z i| ≤ min (1/2) (C/b) ∧
    (b < b₀ ∨ s.J < i.val+1+h → z i = 1) ∧
    (b₀ ≤ b → ∀ w : Fin (s.J+1), w.val = i.val+1+h →
      ∀ e y, 0 < alignMean E i.succ w e y ∧
        z i * alignMean E i.succ w e y = alignMean E i.castSucc w e y)

def Cal.calProduct (s : Schedule) (z : Fin s.J → ℝ) (i : Fin (s.J+1)) : ℝ :=
  s.β^spinNu s.n 1 * ∏ k ∈ (Finset.univ.filter fun k : Fin s.J => k.val < i.val), z k

def Cal.meanDefect (hs : s.Valid) (z : Fin s.J → ℝ)
    (i : Fin s.J) (j : Fin (s.J+1)) (v : Run s true) (y : s.LevelSite true j) : Amb s.n :=
  average s hs true i.castSucc j (fun x => (v.v i.castSucc x : Amb s.n)) y -
    z i • average s hs true i.succ j (fun x => (v.v i.succ x : Amb s.n)) y

def Cal.ControlledStart (E : Reference D true) (r : Rules)
    (Cp : ℝ≥0 → ℝ) (w : Fin (s.J+1)) (ν : Measure (Level s true w)) : Prop :=
  Supported ν (levelSupport D r.t true w) ∧
    ∀ p : ℝ≥0, 1 ≤ p → bondLp true w hs (E.restart w ν) p ≤ Cp p*spinNoise (D.b w.val)

/-- One-step conditional spin mean defect from the signed prediction.
P2:L5000–5009. -/
def CalMeanStep.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
    ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ w ν, ControlledStart E r Cp w ν → ∀ i : Fin s.J, i.succ ≤ w →
      let g := s.grid hs true i
      fieldLpLe (E.restart w ν) p (fun v (x : g.X) =>
        (∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ)) -
          g.predict r.φ (D.incoming true i).K (v.v i.succ) x)
        (C*spinNoise (D.b (i.val+1 : ℕ))^2)

/-- A single set of deterministic ratios independent of moments and start.
P2:L5011–5021. -/
def CalRatioBound.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ b₀ C : ℝ, 1 ≤ H₀ ∧ 1 ≤ b₀ ∧ 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∃ z : Fin s.J → ℝ, ZSpec E b₀ C z

/-- Short arithmetic error P2:L5023–5039. The average can cross the period. -/
def CalScalarShort.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
    ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ w ν, ControlledStart E r Cp w ν →
    ∀ (i : Fin s.J) (j : Fin (s.J+1)), i.succ ≤ j → j ≤ w →
      let g := spinNoise (D.b (i.val+1 : ℕ))
      fieldLpLe (E.restart w ν) p (meanDefect hs z i j)
        (C*(g/(s.L : ℝ)^(j.val-i.succ.val) + g^2))

/-- Long arithmetic error P2:L5041–5062, after cancellation and weighted
averaging. -/
def CalScalarLong.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
    ∀ p : ℝ≥0, 1 ≤ p → ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ w ν, ControlledStart E r Cp w ν →
    ∀ (i : Fin s.J) (j : Fin (s.J+1)), i.succ ≤ j → j ≤ w →
      2*longLag (D.b (i.val+1 : ℕ)) ≤ j.val-i.succ.val →
      fieldLpLe (E.restart w ν) p (meanDefect hs z i j) (C*(D.b (i.val+1 : ℕ))^(-N))

/-- Relative spin error before the deterministic product is calibrated.
P2:L5083–5087. -/
def CalScalarRelative.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
    ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ w ν, ControlledStart E r Cp w ν → ∀ j : Fin (s.J+1), j ≤ w →
      fieldLpLe (E.restart w ν) p
        (fun v y => (calProduct s z j)⁻¹ • v.X hs j y - (v.v j y : Amb s.n))
        (C*spinNoise (D.b j.val))

/-- The product ratio exponent is fixed before the accuracy and moment order.
P2:L5064–5069. -/
def CalProductRatio.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ i j : Fin (s.J+1), i ≤ j →
      0 < calProduct s z j ∧ calProduct s z i / calProduct s z j ≤
        C*(D.b i.val/D.b j.val)^A

/-- Telescoped long tail before calibration, P2:L5072–5081. -/
def CalScalarRelativeTail.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ p : ℝ≥0, 1 ≤ p → ∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧
    ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ w ν, ControlledStart E r Cp w ν →
    ∀ i j : Fin (s.J+1), i ≤ j → j ≤ w →
      B*logScale (D.b i.val)^2 ≤ (j.val-i.val : ℕ) →
      fieldLpLe (E.restart w ν) p
        (fun v y => (calProduct s z i)⁻¹ • v.X hs j y -
          average s hs true i j (fun x => (v.v i x : Amb s.n)) y)
        (C*(D.b i.val)^(-M-2))

/-- Calibration using the same microscopic marginal and the admitted
ordinary tower of Paper 1 (P2:L5089–5108). Uniform in H. -/
def CalScalarProduct.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ j : Fin (s.J+1), 0 < calProduct s z j ∧
      |calProduct s z j/(D.b j.val)^spinNu s.n 1-1| ≤ C*spinNoise (D.b j.val)

/-- Bounded bonds at the end and b_J ≤ H+C give a controlled start with
a moment family depending only on H. P2:L4998,L5083,L5109. -/
def CalEndBondBound.Stmt : Prop :=
  ∀ r : Rules, r.Valid → ∀ H : ℝ, 1 ≤ H →
    ∃ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Supported ν (levelSupport D r.t true (Fin.last s.J)) →
        ControlledStart E r Cp (Fin.last s.J) ν

/-- A calibrated relative tail gives the true conditional-mean error under
the reverse law. P2:L5109: multiply the error by the positive scalar, then
conditional Jensen relative to v at the finer index costs at most two. -/
def CalTailFinish.Stmt : Prop :=
  ∀ (r : Rules) (s : Schedule) (hs : s.Valid) (D : Chain s hs)
    (E : Reference D true), E.Valid r →
    ∀ p : ℝ≥0, 1 ≤ p → ∀ M A C : ℝ, 0 < M → 0 ≤ A → 0 ≤ C →
    ∀ ν : Measure (Level s true (Fin.last s.J)),
      Supported ν (levelSupport D r.t true (Fin.last s.J)) →
    ∀ i j : Fin (s.J+1), i ≤ j → 1 ≤ D.b i.val →
      ∀ d : ℝ, 0 < d →
      |d/(D.b i.val)^spinNu s.n 1-1| ≤ A*spinNoise (D.b i.val) →
      fieldLpLe (E.fromEnd ν) p
        (fun v y => d⁻¹ • v.X hs j y -
          average s hs true i j (fun x => (v.v i x : Amb s.n)) y)
        (C*(D.b i.val)^(-M-2)) →
      fieldLpLe (E.fromEnd ν) p
        (fun v y => v.X hs j y-E.meanX i j (v.v i) y)
        (2*(1+A)*C*(D.b i.val)^(-M))

/-- Scaling the relative error by the calibrated product.
The supplied spin is unit length and the error scale is at most one. -/
def CalScalarScaling.Stmt : Prop :=
  ∀ (Ω F : Type*) [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0), 1 ≤ p →
    ∀ (d b g A C : ℝ), 0 < d → 0 < b → 0 ≤ g → g ≤ 1 → 0 ≤ A → 0 ≤ C →
      |d/b-1| ≤ A*g →
    ∀ (X v : Ω → F), AEStronglyMeasurable v μ → (∀ x, ‖v x‖ = 1) →
      MemLp (fun x => d⁻¹ • X x-v x) (p : ℝ≥0∞) μ →
      euclidLp μ p (fun x => d⁻¹ • X x-v x) ≤ C*g →
      MemLp (fun x => b⁻¹ • X x-v x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun x => b⁻¹ • X x-v x) ≤ ((1+A)*C+A)*g

end
end SigmaModel

