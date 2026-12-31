module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Residual
public import SigmaModel.Statements.Grad.StepAssembly

/-!
# The pair moments of the residual law at one coarse field, P2:L5480–5497

The outputs of the inverse estimates, the chart of the truncated spins and the coordinate moments
at one coarse field give the second and fourth moments of every pair of nearby sites.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad
open scoped RealInnerProductSpace ENNReal NNReal

variable {g : Grid} {d : ℕ}

/-- What the inverse estimates give at one coarse field and one frame. -/
structure FrameFacts (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (cstar Cstar CE : ℝ) (N₀ : ℕ) (Cp cp : ℝ≥0 → ℝ) : Prop where
  convex : EuclidPotential (W.W V E) (cstar / (g.L : ℝ)^2)
  prob : IsProbabilityMeasure (euclidLaw W.b (W.W V E))
  inverse : ConditionalInverseBound W.b cstar Cstar (W.W V E)
  wall : ∀ m, N₀ ≤ m → EuclidPotential (W.WM V E m) (cstar / (g.L : ℝ)^2)
  coupling : ∀ N ≥ N₀, ConditionalCoupling W V E N cstar CE Cp cp

/-- The regular facts at one coarse field and every frame. -/
@[expose] def RegularFacts (W : ConditionalData g d) (V : Config g.Y (d+1))
    (cstar Cstar α C1 Cr Cm : ℝ) (N₀ : ℕ) (Cp cp : ℝ≥0 → ℝ) : Prop :=
  (∀ x, 3/4 < ‖g.predict W.φ W.incoming.K V x‖) ∧
  (∃ E : Frame d g.X, Stiff.IsFrame (W.pred V) E) ∧
  (∀ Y, ∑ x, g.Q W.φ Y x = 1) ∧
  ∀ E : Frame d g.X, Stiff.IsFrame (W.pred V) E →
    FrameFacts W V E cstar Cstar 1 N₀ Cp cp ∧
    (∀ z, (∀ x, ‖W.q V E z x‖ = 1) ∧ W.q V E z ∈ ambientChart (chart (W.tests.τ/2))) ∧
    SiteMoments W V E α C1 Cr Cm

/-- The second and fourth moments of the difference of the spins at `a` and `c` under `μ`. -/
@[expose] def PairMoments {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (μ : Measure (Config g.X n)) (b τ α M extra : ℝ) (a c : g.X) : Prop :=
  (∫ q, pairPow a c 1 q ∂μ) ≤
      ‖g.T φ K V a - g.T φ K V c‖^2 + b⁻¹ * (n - 1 : ℝ) *
        (g.C φ K a a + g.C φ K c c - 2 * g.C φ K a c) +
        M * (b ^ (-(3/2 : ℝ)) + τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2)) +
        extra ∧
  (∫ q, pairPow a c 2 q ∂μ) ≤
    M * (b ^ (-(3/2 : ℝ)) + τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2)) + extra

/-- The pair moments of the residual law from the facts at one coarse field. -/
theorem residual_step (hd : 2 ≤ d) (hN : GradNormalizedWallLimit.Stmt)
    {Ct K2 C1 Cr Cm KC K : ℝ} (hCm : 0 ≤ Cm)
    (Hpair : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (χ : PassProfile (1/32) (1/16)) (τ r ta tb : ℝ), 0 < τ → τ ≤ 1 → 0 < r → r ≤ τ^3 →
      0 ≤ ta → 0 ≤ tb → ta ≤ Ct*τ → tb ≤ Ct*τ → Ct*τ ≤ 1 →
      ∀ (T T' : Amb (d+1)), ‖T‖ = 1 → ‖T'‖ = 1 → ‖T - T'‖ ≤ K2*(ta+tb) →
      ∀ (e e' : Amb d →ₗᵢ[ℝ] Amb (d+1)) (Z Z' : Ω → Amb d), MemLp Z 6 μ → MemLp Z' 6 μ →
      (eLpNorm Z 6 μ).toReal ≤ C1*ta^3 + (2*Cr)/2*r →
      (eLpNorm Z' 6 μ).toReal ≤ C1*tb^3 + (2*Cr)/2*r →
      ‖∫ a, Z a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+ta)^3 →
      ‖∫ a, Z' a ∂μ‖ ≤ (Cm * Real.exp 3)*(r+tb)^3 →
      ∀ c₁ c₂ c₁₂ : ℝ, |c₁₂| ≤ KC →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e (Z a)⟫ ∂μ) -
          r^2 * c₁ * ⟪u, Bg.spinProj T (Bg.spinProj T v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e' (Z' a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₂ * ⟪u, Bg.spinProj T' (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+tb)^4) →
      (∀ u v : Amb (d+1), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        |(∫ a, ⟪u, e (Z a)⟫ * ⟪v, e' (Z' a)⟫ ∂μ) -
          r^2 * c₁₂ * ⟪u, Bg.spinProj T (Bg.spinProj T' v)⟫| ≤ (Cm * Real.exp 3)*(r+ta)^4) →
      (∫ a, ‖spinAt T e (cutCoord χ τ (Z a)) - spinAt T' e' (cutCoord χ τ (Z' a))‖^2 ∂μ ≤
          ‖T-T'‖^2 + r^2 * d * (c₁ + c₂ - 2*c₁₂) + K * (r^3 + τ*(ta^2+tb^2))) ∧
        ∫ a, (‖spinAt T e (cutCoord χ τ (Z a)) -
            spinAt T' e' (cutCoord χ τ (Z' a))‖^2)^2 ∂μ ≤ K * (r^3 + τ*(ta^2+tb^2)))
    (W : ConditionalData g d)
    {c B a₀ csp M' p Cc ac Ch ch vh cstar Cstar Λ α : ℝ} {M Ader : ℕ → ℝ}
    {j₀ N₀ : ℕ} {Cp cp : ℝ≥0 → ℝ}
    (hI : W.Input c B a₀ csp M' p Cc ac Ch ch vh M Ader j₀)
    (hL : 0 < g.L) (hcs : 0 < cstar)
    {V : Config g.Y (d+1)} (hV : V ∈ chart W.tests.τ)
    (hR : RegularFacts W V cstar Cstar α C1 Cr Cm N₀ Cp cp)
    (hpos : 0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V)
    (hτ : 0 < W.tests.τ) (hτ1 : W.tests.τ ≤ 1) (hb : 0 < W.b)
    (hbτ : W.b ^ (-(1/2 : ℝ)) ≤ W.tests.τ^3) (hCt : Ct * W.tests.τ ≤ 1)
    (ht : ∀ x, tav α V (g.index x) ≤ Ct * W.tests.τ)
    (hC : ∀ x y, |g.C W.φ W.incoming.K x y| ≤ KC)
    (hcen : ∀ x, ‖(W.centres V x : Amb (d+1)) - W.pred V x‖ + 2*W.tests.σ < W.tests.τ/32)
    (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord W.trunc τ z - cutCoord W.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (a c' : g.X) (hac : siteDist (g.index a) (g.index c') ≤ 3)
    (hT : ‖W.pred V a - W.pred V c'‖ ≤ K2 * (tav α V (g.index a) + tav α V (g.index c'))) :
    PairMoments g W.φ W.incoming.K V (compactResidual W V) W.b W.tests.τ α K
      (128 * Λ * (Cp 2 * Real.exp (-cp 2 * W.b))) a c' := by
  obtain ⟨-, ⟨E, hE⟩, -, hall⟩ := hR
  obtain ⟨F, hchart, hmom⟩ := hall E hE
  have := F.prob
  have hLr : (0 : ℝ) < g.L := by exact_mod_cast hL
  have hreg' := regular_pair hCm Hpair W V E hE hmom hb hτ hτ1 hbτ hCt ht hC a c' hac hT
  have h (j : ℕ) (hj : j = 1 ∨ j = 2) := residual_pair hN hd W hI hV hE hτ hτ1 hcen hchart
    (div_pos hcs (pow_pos hLr 2)) F.wall F.coupling hpos hΛ hlip a c' hj
  refine ⟨?_, ?_⟩
  · have h1 := (h 1 (Or.inl rfl)).trans (add_le_add hreg'.1 le_rfl)
    have e : ((d+1 : ℕ) : ℝ) - 1 = d := by
      push_cast
      ring
    rw [e]
    exact h1
  · exact (h 2 (Or.inr rfl)).trans (add_le_add hreg'.2 le_rfl)

end SigmaModel.TiltGrowthMeans
