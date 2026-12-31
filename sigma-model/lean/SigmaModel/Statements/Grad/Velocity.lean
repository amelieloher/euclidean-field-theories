module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Statements.Grad.Metric

/-!
# u.grad.path, u.grad.velocityExpansion, u.grad.pairCancellation,
# u.grad.positiveForms, p.grad.velocity/lift
P2:L3324–3464. Local errors include the distance factors of L3329.
Starred bounds precede the choice of L and Kvel.
-/

@[expose] public section

open MeasureTheory SigmaModel.Grad SigmaModel.Compact SigmaModel.Stiff
open scoped NNReal

namespace SigmaModel

noncomputable section

def gradB {g : Grid} {d : ℕ} (α : ℝ) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (x : g.X) : ℝ :=
  ∑ Y, Real.exp (-α*siteDist (g.index x) Y) * Real.sqrt (projectedEdge V w Y)

def gradU {g : Grid} {d : ℕ} (D : ConditionalData g d) (α : ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X) : ℝ :=
  gradB α V w x + localScale D α V x * ‖w (g.index x)‖

def gradError {g : Grid} {d : ℕ} (D : ConditionalData g d) (α : ℝ)
    (V : Config g.Y (d+1)) (w : g.Y → Amb (d+1)) (x : g.X) : ℝ :=
  gradB α V w x ^ 2 + localScale D α V x ^ 3 * ‖w (g.index x)‖ ^ 2

/-- P2:L3333–3355, with the exponential distance in L3329 made explicit.
The spatial convolution constants do not depend on L. -/
def GradPathEstimates.Stmt : Prop :=
  ∀ α ε m : ℝ, 0 < α → 8*α < ε → 5/2 ≤ m →
    ∃ C : ℝ, 0 < C ∧
    ∀ (g : Grid) (d : ℕ) (τ g₀ : ℝ), g.Legal → 0 < τ → 8*τ < α → 0 ≤ g₀ →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
      let t := fun x => edgeAverage α (Bg.ambientConfig V) (g.index x)
      let l := fun x => g₀+t x
      (∀ x, l x ≤ 1) →
      (∀ x Y Z,
        let u := w (g.index x)
        let r := max (siteDist (g.index x) Y) (siteDist (g.index x) Z)
        |‖w Y-w Z‖^2-(inner ℝ u ((V Y : Amb (d+1))-(V Z : Amb (d+1))))^2| ≤
          C*Real.exp (ε*r)*(gradB α V w x^2+l x^3*‖u‖^2)) ∧
      (∑ x, gradB α V w x^2) ≤ C*(g.L : ℝ)^2*edgeForm V w ∧
      (∑ x, t x^m * ‖w (g.index x)‖^2) ≤ C*(g.L : ℝ)^2*
        (τ^(m-5/2)*chordForm V w + τ^m*edgeForm V w)

/-- P2:L3357–3379. The loss of n-2 directions comes from averaging
the squared rotating velocity, with the pair correction retaining its sign. -/
def GradVelocityExpansion.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp ε : ℝ), 0 < a → 0 < B → 0 < γ → 0 < csp → 0 < ε →
    ∃ α₀ τ₀ C : ℝ, 0 < α₀ ∧ 0 < τ₀ ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → 8*α < ε →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → 8*τ < α →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ (w : g.Y → Amb (d+1)), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      let μ := euclidLaw D.b (D.W V E)
      let v := liftVelocity D V E w u
      let Cmat := g.C D.φ D.incoming.K
      let pred := g.predict D.φ D.incoming.K V
      ∀ x, Integrable (fun z => ‖v z x‖^2) μ ∧
        |(∫ z, ‖v z x‖^2 ∂μ) -
          (‖dotT D V w x‖^2 - (d-1 : ℝ)*D.b⁻¹*Cmat x x*‖w (g.index x)‖^2)| ≤
          C*gradError D α V w x ∧
        ∀ y, Integrable (fun z => area (v z x) (D.q V E z y-D.q V E z x)) μ ∧
          |(∫ z, area (v z x) (D.q V E z y-D.q V E z x) ∂μ) -
            (area (w (g.index x)) (pred y-pred x) +
              (d-1 : ℝ)*D.b⁻¹*‖w (g.index x)‖^2*
                (Cmat x x+Cmat y y-2*Cmat x y))| ≤
            C*Real.exp (ε*siteDist (g.index x) (g.index y))*gradError D α V w x

/-- The common algebraic interface for both the zero diagonal addition on
the reference and the nonnegative addition on the irregular grid. P2:L3207,L3404. -/
def GradWeightTransport (g : Grid) (n : ℕ) (b c : ℝ)
    (P : Matrix g.X g.Y ℝ) (C W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) : Prop :=
  W.transpose = W ∧ W'.transpose = W' ∧
  (∀ x, 3/4 ≤ rowMass W x ∧ rowMass W x ≤ 5/4) ∧
  (∀ Y, 3/4 ≤ rowMass W' Y ∧ rowMass W' Y ≤ 5/4) ∧
  (∀ Y Z, Y ≠ Z → W' Y Z = pushWeight g.L P W Y Z) ∧
  (∀ Y, rowMass (pushWeight g.L P W) Y + ((n : ℝ)-2)*sigma g W C Y/b ≤
    lambda n b c*rowMass W' Y)

/-- P2:L3207–3213,L3274–3275. The defining diagonal increment gives
the mass inequality. The reference rule has zero increment. -/
def GradDiagonalCorrection.Stmt : Prop :=
  ∀ (g : Grid) (n : ℕ) (b c : ℝ), 3 ≤ n → 0 < b → 0 < lambda n b c →
    ∀ (P : Matrix g.X g.Y ℝ) (C W : Matrix g.X g.X ℝ),
      let W₀ := pushWeight g.L P W
      let W' := correctedWeight g n b c P W C
      (∀ Y Z, Y ≠ Z → W' Y Z = W₀ Y Z) ∧
      (∀ Y, rowMass W₀ Y + ((n : ℝ)-2)*sigma g W C Y/b ≤
        lambda n b c*rowMass W' Y) ∧
      ((∀ Y, sigma g W C Y = -c*rowMass W₀ Y) → W' = W₀)

/-- P2:L3413–3415. Cancellation of the signed brackets, summed before
absorbing the remaining local error. -/
def GradVelocityMassPair.Stmt : Prop :=
  ∀ (d L : ℕ), 2 ≤ d → 2 ≤ L →
    ∀ trunc : PassProfile (1/32) (1/16),
    ∀ (M : ℕ → ℝ) (M' p a B γ csp aW BW : ℝ),
      0 < a → 0 < B → 0 < γ → 0 < csp → 0 < aW → 0 < BW →
    ∃ α τ₀ C : ℝ, 0 < α ∧ 0 < τ₀ ∧ 0 < C ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
    ∀ (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (c : ℝ),
      GradWeightTransport g (d+1) D.b c (g.P D.φ D.incoming.K)
        (g.C D.φ D.incoming.K) W W' →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      let μ := euclidLaw D.b (D.W V E)
      let v := liftVelocity D V E w u
      (∫ z, (∑ x, rowMass W x * ‖v z x‖^2) +
        normalizedExtension (fun q => pairForm W q (v z)) (D.q V E z) ∂μ) ≤
        (L : ℝ)^2*(lambda (d+1) D.b c*(∑ Y, rowMass W' Y*‖w Y‖^2) +
          pairForm W' V w) + C*∑ x, gradError D α V w x

/-- P2:L3437–3445. The leading constants are fixed before L, and the
remainder is uniform as the cutoff decreases. -/
def GradVelocityPositiveForms.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ trunc : PassProfile (1/32) (1/16),
    ∀ a B γ : ℝ, 0 < a → 0 < B → 0 < γ →
    ∃ Cstar : ℝ, 0 < Cstar ∧
    ∀ L : ℕ, 2 ≤ L → ∀ (M : ℕ → ℝ) (M' p csp : ℝ), 0 < csp →
    ∃ τ₀ C : ℝ, 0 < τ₀ ∧ 0 < C ∧
    ∀ Kvel τ : ℝ, 1 ≤ Kvel → 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
      let μ := euclidLaw D.b (D.W V E)
      let v := liftVelocity D V E w u
      (∫ z, normalizedExtension (fun q => Kvel*edgeForm q (v z)+chordForm q (v z))
        (D.q V E z) ∂μ) ≤
        Cstar*Kvel*edgeForm V w+Cstar*(L : ℝ)^(-(1/2 : ℝ))*chordForm V w+
          C*Kvel*(Real.sqrt τ*(edgeForm V w+chordForm V w)+
            D.b^(-(5/4 : ℝ))*countSq w)

/-- P2:L3314–3318,L3457–3464. One step metric estimate with the
constant enlargement uniform in the strength and the grid. -/
def GradVelocityCost.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ trunc : PassProfile (1/32) (1/16),
    ∀ a B γ aW BW : ℝ, 0 < a → 0 < B → 0 < γ →
    0 < aW → 0 < BW →
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ (M : ℕ → ℝ) (M' p csp Ctrace : ℝ), 0 < csp → 0 < Ctrace →
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ Kvel ≥ K₀, ∃ τ₀ Ecost : ℝ, 0 < τ₀ ∧ 0 < Ecost ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid) (D : ConditionalData g d), g.L = L → D.tests.τ = τ → D.trunc = trunc → b₀ ≤ D.b →
    ∀ (V : Config g.Y (d+1)), V ∈ chart τ →
    ∀ E : Frame d g.X, GradRegularInput D M M' p a B γ csp V E →
    ∀ w : g.Y → Amb (d+1), Tangent V w →
    ∀ u, Measurable u → IsResponse D V E w u →
    ∀ (W : Matrix g.X g.X ℝ) (W' : Matrix g.Y g.Y ℝ) (c : ℝ), 0 ≤ c → c ≤ Ctrace →
      GradWeightTransport g (d+1) D.b c (g.P D.φ D.incoming.K)
        (g.C D.φ D.incoming.K) W W' →
      (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|W x y| ≤ BW) →
      (∀ Y, ∑ Z, Real.exp (aW*siteDist Y Z)*|W' Y Z| ≤ BW) →
      let μ := euclidLaw D.b (D.W V E)
      let v := liftVelocity D V E w u
      Integrable (fun z => normalizedExtension (fun q => metric Kvel W q (v z))
        (D.q V E z)) μ ∧
      (∫ z, normalizedExtension (fun q => metric Kvel W q (v z)) (D.q V E z) ∂μ) ≤
        multiplier (d+1) L D.b c Ecost * metric Kvel W' V w

end
end SigmaModel


