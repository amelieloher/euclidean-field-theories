module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Statements.Entropy.Moments
public import SigmaModel.Statements.Geom.WeightedPaths

/-!
# u.tilt.initialcouple, u.tilt.projected, u.tilt.intermediate, u.tilt.pathsum, t.tilt.local
P2:L5615–5667,L5695–5759. The intermediate estimate is in successive limits:
h,beta first at fixed k, then k large at fixed intermediate depth and offsets.
The spin-window result allows arbitrary finite enlargements at the fixed depth.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

/-- Initial and averaged microscopic discrepancies, P2:L5622–5633.
For each fixed k use an approximate profile coupling and lift it to the runs.
The common deterministic calibration cancels the averaged discrepancy.
The bound is at a finite set of prescribed offsets, with a tolerance for
the inner limit. -/
def TiltInitialCoupling.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ p : ℝ, 1 ≤ p →
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧
    ∀ k ≥ k₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H k fun s hs D E hk T o h =>
        let i := Cal.levelAt s k hk
        let lag := Cal.bumpLag (D.b i.val)
        let G := square o h
        ∃ hl : lag ≤ k, ∃ π : G → Measure (Cal.Run s true × Cal.Run s true),
          (∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x)) ∧
          (∀ a ∈ A,
            (∑ x : G, ∫⁻ z,
              ENNReal.ofReal (dist (z.1.v i (placed s.L k x.val a))
                (z.2.v i (placed s.L k x.val a)))^p ∂π x) / (G.card : ℝ≥0∞) ≤
              ENNReal.ofReal ((C * spinNoise (D.b i.val))^p + δ)) ∧
          let t := Cal.levelAt s (k-lag) (by omega)
          ∀ a ∈ A,
            (∑ x : G, ∫⁻ z,
              ENNReal.ofReal ‖Cal.bumpAverage s hs true r.φ i t
                (fun y => (z.1.v i y : Amb s.n) - (z.2.v i y : Amb s.n))
                (placed s.L (k-lag) x.val a)‖^p ∂π x) / (G.card : ℝ≥0∞) ≤
              ENNReal.ofReal ((C * spinNoise (D.b i.val)^4)^p + δ)

/-- Cubic gain after the first ceil(2 log²) observations (P2:L5635–5659).
The coupling is of the full spin runs, and the proof uses the shared
observations and their failure records. Use the paper's common lag, including
the dependence on the actual reference strength. -/
def TiltProjectedCoupling.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ p : ℝ, 1 ≤ p →
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧
    ∀ k ≥ k₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H k fun s hs D E hk T o h =>
        let i := Cal.levelAt s k hk
        let lag := Cal.bumpLag (D.b i.val)
        ∃ hl : lag ≤ k,
          let t := Cal.levelAt s (k-lag) (by omega)
          let G := square o h
          ∃ π : G → Measure (Cal.Run s true × Cal.Run s true),
            (∀ x, Bg.IsCoupling (E.Uk i T) E.P (π x)) ∧
            ∀ a ∈ A,
              (∑ x : G, ∫⁻ z,
                ENNReal.ofReal (dist (z.1.v t (placed s.L (k-lag) x.val a))
                  (z.2.v t (placed s.L (k-lag) x.val a)))^p ∂π x) /
                    (G.card : ℝ≥0∞) ≤
                ENNReal.ofReal ((C*(1+(lag : ℝ))^3*spinNoise (D.b i.val)^3)^p+δ)

/-- Intermediate exponentially small mean chord (P2:L5663–5667).
C and c are independent of the radius, number of offsets and intermediate
depth; loss from the first k steps can be absorbed in the inner tolerance. -/
def TiltIntermediate.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (i : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
    ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, i < k₀ ∧
    ∀ k ≥ k₀,
      UniformTilts r H k fun s _ _ E hk T o h =>
        let ik := Cal.levelAt s k hk
        ∀ hi : i ≤ s.J,
        let ii := Cal.levelAt s i hi
        let G := square o h
        ∃ π : G → Measure (Cal.Run s true × Cal.Run s true),
          (∀ x, Bg.IsCoupling (E.Uk ik T) E.P (π x)) ∧
          ∀ a ∈ A,
            (∑ x : G, ∫⁻ z, edist (z.1.v ii (placed s.L i x.val a))
              (z.2.v ii (placed s.L i x.val a)) ∂π x) / (G.card : ℝ≥0∞) ≤
              ENNReal.ofReal (C * Real.exp (-c*(H+i)) + δ)

/-- The two explicit errors before discarding the component cutoff and the
intermediate depth, P2:L5707–5711,L5745–5756. C_i may depend on the
intermediate depth and target window, but not on the cutoff m. -/
def TiltPathBound.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ (r₀ : ℕ) (C c c' : ℝ), 1 ≤ r₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ j ≥ r₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ i > j, ∃ Cᵢ : ℝ, 0 < Cᵢ ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H j fun s _ _ E hj T o h =>
        let G := square o h
        ∃ π : G → Measure (Config A s.n × Config A s.n),
          (∀ x : G, Bg.IsCoupling (T.map (Tilt.spinWindow j hj A x.val))
            (E.P.map (Tilt.spinWindow j hj A x.val)) (π x)) ∧
          (∑ x : G, ∫⁻ z, edist z.1 z.2 ∂π x) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal (C*A.card*Real.exp (-c*i) +
              Cᵢ*(1+(m : ℝ))^2*Real.exp (-c'*(H+j)*m) + δ)

/-- The fractional power path sum and prelimit large-component event yield
mean W1 on every fixed spin window at sufficiently large fixed depth.
P2:L5737–5757. The Pi metric on the spin window is the maximum chord. -/
def TiltSpinRecovery.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∃ r₀ : ℕ, 1 ≤ r₀ ∧
    ∀ j ≥ r₀, ∀ A : Finset (Site 0 0), A.Nonempty →
    ∀ δ : ℝ, 0 < δ →
      UniformTilts r H j fun s _ _ E hj T o h =>
        let G := square o h
        ∃ π : G → Measure (Config A s.n × Config A s.n),
          (∀ x : G, Bg.IsCoupling (T.map (Tilt.spinWindow j hj A x.val))
            (E.P.map (Tilt.spinWindow j hj A x.val)) (π x)) ∧
          (∑ x : G, ∫⁻ z, edist z.1 z.2 ∂π x) / (G.card : ℝ≥0∞) ≤
            ENNReal.ofReal δ

/-- The fixed-level noisy step turns mean W1 into TV. Further fixed
steps yield the actual terminal spin field, P2:L5759–5761. -/
def Tilt.TerminalSpinLaw (r : Cal.Rules) (H : ℝ) : Prop :=
  ∀ u : ℕ, ∀ δ : ℝ, 0 < δ →
    UniformTilts r H 0 fun s _ _ E _ T o h =>
      ∀ [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)))],
        let F := fun z : Cal.Run s true => Cal.output (K := s.mesh) E.samplers z.ω
        windowVariation (T.map F) (E.P.map F) (square o h) h u ≤ ENNReal.ofReal δ

def TiltTerminalSpin.Stmt : Prop :=
  Tilt.ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, TerminalSpinLaw r H

end SigmaModel




