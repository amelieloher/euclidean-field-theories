module

public import SigmaModel.Proofs.Spin.Source.ScalarSource
public import SigmaModel.Proofs.Spin.Source.PointIdentity
public import SigmaModel.Proofs.Spin.Source.PointComponents

/-!
# The source estimate at a prepared realized chart
L3472–L3500. All analytic estimates are combined at the actual point
before taking the seminorm suprema.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction ObsTorus

/-- The actual row and its two coefficient families, with geometry and action
data at every prescribed velocity. -/
structure SourcePointPrepared {L r n : ℕ} [NeZero L] [NeZero n] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (l : ℕ) (p : S → ℝ) (p' : S' → ℝ)
    (K M η κ : ℝ) (d : ℕ) where
  q : (spinAux L r).Grp 0 → ℝ
  qMass : ∑ x, q x = 1
  outMass : ∑ x, p' x = 1
  qAbs : ∑ x, |q x| ≤ K
  outAbs : ∑ x, |p' x| ≤ K
  read : ∀ z : Src L r n, spinLinear (n := n) l p (ambientConfig (P.q z)) =
    spinLinear l q (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z))
  jets : ∀ L₁ : Tensor n l →L[ℝ] ℝ, ‖L₁‖ ≤ 1 →
    ∃ (J : ScalarChartJet P.pole P.D.σ q L₁) (J' : ScalarChartJet P.pole P.D.σ p' L₁),
      (∀ m, spinWickAnchor (fun i j => pointJointDist P (Sum.inl i) (Sum.inl j)) η
        (P.inLabel P.x, 0) (J.scalar m) ≤ K) ∧
      ∀ m, spinWickAnchor (fun i j => euclNorm (i.1.1 - j.1.1)) η (P.Y, 0) (J'.scalar m) ≤ K
  hemisphere : ∀ y, 0 < inner ℝ (P.pole : Amb n) (P.V y : Amb n)
  room : ∀ y, ‖(spinNoise P.D.b)⁻¹ • spinProj P.pole (P.V y : Amb n)‖ < P.D.σ ^ 20
  data : ∀ u, SpinVelocity P.Y P.b' P.V u →
    let g := spinNoise P.D.b
    let w := fullCoords P.pole g (ambientConfig P.V)
    let v := fullCoords P.pole g u
    SourceJointBounds (pointJointDist P) (P.inLabel P.x, 0) P.covariance P.mean
      (P.translated u) P.coords (P.dir u) K M P.D.σ η ∧
    ReadoutChartBounds 0 w v (fun i j => euclNorm (i.1.1 - j.1.1)) (P.Y, 0) P.D.σ K M ∧
    SourceRowComparison (l := l) P.pole q p' P.D.ops.cov P.mean (P.translated u) w v g M K κ ∧
    ∃ A : SourceActionData (pointJointDist P) (P.translated u) P.coords (P.dir u) g P.D.σ K η d,
      A.W = (fun z => P.potential (z, P.coords)) ∧ A.s = P.score u

/-- The prepared point has uniform full and longitudinal source bounds. -/
theorem uniform_prepared_source (n l : ℕ) [NeZero n] (hn : 3 ≤ n) (hl : 1 ≤ l)
    (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) (d : ℕ) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧
      ∀ {L r : ℕ} [NeZero L] {S S' : Finset Lattice}
        (P : PredictionPoint L r n S S') (A : ℕ → ℝ),
        b₀ ≤ P.D.b → 1 + Real.log P.D.b / 2 ≤ P.D.σ →
        P.D.σ ≤ 2 * (1 + Real.log P.D.b) → (n : ℝ) ≤ P.D.σ ^ 2 →
        P.grid.IsRegular A → P.Y.1 = P.grid.index P.o →
        ∀ (M κ : ℝ), 1 ≤ M →
        ∀ (M₀ D₀ T H E : ℝ) (k : ℕ), P.Ready M₀ D₀ T H E k →
        ∀ (U : In L r n → ℝ), ContDiff ℝ 1 U → (∀ q, U (ambientConfig q) = P.D.action q) →
        ∀ (p : S → ℝ) (p' : S' → ℝ), SourcePointPrepared P l p p' K M η κ d →
        ∀ (Q : (S' → Amb n) → Tensor n l), DifferentiableAt ℝ Q (ambientConfig P.V) →
        (∀ V, Q (ambientConfig V) = P.D.predictOn P.grid P.o P.Y (spinLinear l p) V) →
        ∀ u, SpinVelocity P.Y P.b' P.V u →
          let g := spinNoise P.D.b
          let f := fun V => Q V - (1 - κ * g ^ 2) • spinLinear l p' V
          ‖f (ambientConfig P.V)‖ ≤ C * g ^ 3 * M ^ 6 ∧
          |spinParallel P.Y f (ambientConfig P.V)| ≤ C * g ^ 4 * M ^ 6 ∧
          ‖fderiv ℝ f (ambientConfig P.V) u‖ ≤ C * g ^ 3 * M ^ 6 ∧
          |fderiv ℝ (spinParallel P.Y f) (ambientConfig P.V) u| ≤ C * g ^ 4 * M ^ 6 := by
  obtain ⟨C, b₀, hC, hb₀, HS⟩ := scalar_source_estimate n l hn hl K η hK hη d
  refine ⟨C, b₀, hC, hb₀, ?_⟩
  intro L r _ S S' P A hb hσ hσ' hnσ hreg hY M κ hM M₀ D₀ T H E k B U hU hUa p p' J
    Q hQ hQread u hu g f
  have hdiff : DifferentiableAt ℝ f (ambientConfig P.V) := by
    change DifferentiableAt ℝ (Q - (1 - κ * g ^ 2) • spinLinear l p') (ambientConfig P.V)
    exact hQ.sub (((spinLinear_smooth (n := n) (l := l) (by omega) p').differentiable
      one_ne_zero (ambientConfig P.V)).const_smul (1 - κ * g ^ 2))
  have hu₀ : u P.Y = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa [euclNorm] using (hu P.Y).2) (norm_nonneg _)
  apply source_component_bounds (by omega) P.Y P.V f hdiff u hu₀ g C M B.noise.le hC.le
    (by linarith)
  intro L₁ hL₁ r₀ hr₀ hlong
  obtain ⟨J₀, J₁, hj₀, hj₁⟩ := J.jets L₁ hL₁
  obtain ⟨Hjoint, Hout, Hrow, act, hW, hs⟩ := J.data u hu
  have hl' (hr : r₀ = 2) (z : Tensor n l) : L₁ z = inner ℝ z (harmonic l (P.pole : Amb n)) := by
    rw [P.pole_eq hY]
    exact hlong hr z
  have HS' := HS P.D.b P.D.σ hb hσ B.sigma hσ' hnσ B.clip
    P.pole J.q p' L₁ J.qMass J.outMass J.qAbs J.outAbs hL₁ J₀ J₁
    (pointJointDist P) (P.inLabel P.x, 0) (fun i j => euclNorm (i.1.1 - j.1.1)) (P.Y, 0)
    hj₀ hj₁ P.D.ops.cov P.mean (P.translated u) P.coords (P.dir u)
    (fullCoords P.pole g (ambientConfig P.V)) (fullCoords P.pole g u) M κ hM
    Hjoint Hout Hrow act r₀ hr₀ hl'
  have HI := point_source_identity P A (by omega) hreg hY B U hU hUa p J.q p' J.read
    Q hQ hQread L₁ (1 - κ * g ^ 2) u hu J.hemisphere J.room
  rw [hW, hs] at HS'
  exact ⟨HI.1 ▸ HS'.1, HI.2 ▸ HS'.2⟩

end SigmaModel.SpinSource
