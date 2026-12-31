module

public import SigmaModel.Statements.Loc.Bonds
public import SigmaModel.Statements.Loc.Prefix
public import SigmaModel.Statements.Bg.Lp.DifferenceDerivative

/-! p.loc.derivatives/i (L2858-L2864, L2873-L3008) and p.loc.derivatives/ii
(L2866-L2870, L3010-L3021). The side condition of L3021 is used for both parts. -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Fixed ordinary-grid data used in the Section 8 estimates. All fields come from Obs and
Step, chosen before `P_cut`, `D_log`, `H` and the torus. -/
def LocRegularRules (K : StepRules) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ) : Prop :=
  (ordinaryGrid φ L).IsRegular A ∧ K.grid = (fun _ => ordinaryGrid φ L) ∧
    K.sym = Finset.univ ∧ K.geom.IsValid φ L C_L ∧ K.geom.c₀ ≤ 1 ∧
    ∀ i, CoefBound (K.poly i) σ C_L

/-- The current rectangular sides in the corrected statement. `D` is the decay exponent of L2868 and L3021. -/
def LocDerivativeSides (D t w : ℕ) (b : ℝ) : Prop :=
  4 ∣ t ∧ 4 ∣ w ∧ b ^ (D + 2) ≤ (t : ℝ) ∧ b ^ (D + 2) ≤ (w : ℝ)

/-- Local approximation near a prescribed set. At level zero the action and the bare exponent
cancel up to the normalization. At positive levels `LocDensityIdentity.Stmt` gives the witnesses
and the pointwise comparison. `LocBondTail.Stmt` gives the measurable good set and
`Bg.RotWordFlow.Stmt` and `Bg.DividedDifference.Stmt` convert finite differences to ordered
derivatives. For a history of length `J`, take its prefix at `J` from
`∀ j ≤ s.N, K.HasPrefix s C β b Y j`, then restrict availability to `i`. -/
def LocDerivativeNear.AtExponent (D : ℕ) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    LocRegularRules K φ L A C_L σ →
    ∀ P Dlog : ℝ, 1000 ≤ P → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ Ksites : ℝ, 0 < Ksites → ∃ Csites b₀ : ℝ, 0 < Csites ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i t w : ℕ) [NeZero t] [NeZero w], b 0 = β → (∀ k < i, 1 ≤ b k) →
    LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) → b₀ ≤ b i →
    IsRemaining n β ((L : ℝ) ^ i) (B i) → s.InRange i (B i) →
    LocDerivativeSides D t w (b i) →
    let X := rectChain (towerSide L t i) (towerSide L w i)
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let U := X.locAction (n := n) K.grid b β i
    let s₀ := Real.log (b i)
    let sig := 1 + Real.log (B i)
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    ∀ S : Finset (X.Grp i), (S.card : ℝ) ≤ b i ^ Ksites →
    ∃ F : TermFamily ℝ n (X.Grp i),
      (0 < i → ∃ V : WeightFamily ℝ n (X.Grp i),
        F.IsRegular T 8 (s.M i) (s.u i) 64 (s.δ i) ∧
        V.IsRegular T (s.M i) (s.u i) 64 (s.ω i) ∧
        (Y i).Agrees T (min t w : ℝ) F V ∧
        ∀ q, X.observed K.grid b (X.gibbs β) i q =
          T.densityForm K.geom i K.sym (b i) (s.u i) (K.poly i) (Y i).vol F V q) ∧
      ∃ good : Set (Config (X.Grp i) n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (Csites * Real.exp (-c * sig ^ 12)) ∧
        ∀ q ∈ good,
          (∀ e : EdgeOf (X.Grp i), (∃ x ∈ S,
            (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ s₀ ^ 20) →
              ‖T.diff q e‖ ≤ (Real.sqrt (b i))⁻¹ * s₀ ^ 8) ∧
          ∀ (word : LocWord (X.Grp i) n), 1 ≤ word.length → word.length ≤ 7 →
            word.IsUnit → (∀ a ∈ word, a.1 ∈ S) → ∀ restore : Bool,
            let exponent := if i = 0 then fun q' => -periodEnergy T.proj β q'
              else locExponent T K i (b i) (s.u i) F restore (s₀ ^ 14) q
            |locWordDeriv word (fun q' => U q' + exponent q') q| ≤
              C * Real.exp (-c * sig ^ 9)

/-- Distant mixed derivative bound. `D` precedes the orders and is shared with the side
requirement in `LocDerivativeNear.AtExponent`. The derivative version is the pullback
`locWordDeriv`. For order two on distinct sites this is the mixed covariant Hessian
evaluated on the velocities of the two rotations (L3021). Measurability and a finite global
bound follow from `LocActionDerivative.Stmt`. Availability comes from the prefix as in
the near estimate. -/
def LocDerivativeFar.AtExponent (D : ℕ) : Prop :=
  ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
    ∀ (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
    LocRegularRules K φ L A C_L σ →
    ∀ P Dlog : ℝ, 1000 ≤ P → ∀ (r : ℕ) (p : ℝ), 2 ≤ r → 1 ≤ p →
    ∃ c C b₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (i t w : ℕ) [NeZero t] [NeZero w], b 0 = β → (∀ k < i, 1 ≤ b k) →
    LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) → b₀ ≤ b i →
    LocDerivativeSides D t w (b i) →
    let X := rectChain (towerSide L t i) (towerSide L w i)
    (i = 0 ∨ K.IsAvailable s β b Y i X) →
    let T := X.per i
    let μ := X.locMarginal (n := n) K.grid b β i
    let U := X.locAction (n := n) K.grid b β i
    ∀ (word : LocWord (X.Grp i) n) (l : ℕ), word.length = r → word.IsUnit →
    (∃ a ∈ word, ∃ a' ∈ word, l ≤ T.graphDist a.1 a'.1) →
    b i ^ (D + 1) ≤ (l : ℝ) →
    eLpNorm (locWordDeriv word U) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * Real.exp (-c * l / b i ^ D))

/-- The local action estimate with the fixed exponent chosen before the accuracy. -/
def LocDerivativeNear.Stmt : Prop := ∃ D : ℕ, 1 ≤ D ∧ LocDerivativeNear.AtExponent D

/-- The distant estimate with the fixed exponent chosen before the two orders. -/
def LocDerivativeFar.Stmt : Prop := ∃ D : ℕ, 1 ≤ D ∧ LocDerivativeFar.AtExponent D

/-- Both local estimates with a common exponent, chosen before the derivative and moment orders
and before the scale threshold. L3021 uses the side and divisibility, as required at L3100.
`locDerivativesAssembly` takes the maximum of the exponents in the two named inputs. -/
def LocDerivatives.Stmt : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ LocDerivativeNear.AtExponent D ∧ LocDerivativeFar.AtExponent D

end SigmaModel


