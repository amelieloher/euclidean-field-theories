module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Regular
public import SigmaModel.Proofs.Tilt.GrowthMeans.Transfer
public import SigmaModel.Proofs.Tilt.GrowthMeans.Prediction
public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Grad.Lift

/-!
# The pair moments of the residual law of one step, P2:L5480–5497

The moments of a difference of two spins under the residual law, from the moments of the
coordinates of the regular law and the wall coupling.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Compact Stiff Grad
open scoped RealInnerProductSpace ENNReal NNReal

variable {g : Grid} {d : ℕ}

/-- The bounds on the coordinates of the regular law which the estimate uses. -/
@[expose] def SiteMoments (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (α C1 Cr Cm : ℝ) : Prop :=
  (∀ x, MemLp (fun z => euclidSite z x) 6 (euclidLaw W.b (W.W V E)) ∧
    (eLpNorm (fun z => euclidSite z x) 6 (euclidLaw W.b (W.W V E))).toReal ≤
      C1 * tav α V (g.index x)^3 + Cr * W.b ^ (-(1/2 : ℝ))) ∧
  (∀ x, ‖∫ z, euclidSite z x ∂euclidLaw W.b (W.W V E)‖ ≤ Cm * localScale W α V x^3) ∧
  ∀ x y (u s : Amb (d+1)), ‖u‖ ≤ 1 → ‖s‖ ≤ 1 →
    |(∫ z, ⟪u, E x (euclidSite z x)⟫ * ⟪s, E y (euclidSite z y)⟫
        ∂euclidLaw W.b (W.W V E)) -
      W.b⁻¹ * g.C W.φ W.incoming.K x y *
        ⟪u, Bg.spinProj (W.pred V x) (Bg.spinProj (W.pred V y) s)⟫| ≤
      Cm * Real.exp (siteDist (g.index x) (g.index y)) * localScale W α V x^4

theorem rpow_neg_half_sq {b : ℝ} (hb : 0 < b) : (b ^ (-(1/2 : ℝ)))^2 = b⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_neg_one]
  norm_num

theorem rpow_neg_half_cube {b : ℝ} (hb : 0 < b) :
    (b ^ (-(1/2 : ℝ)))^3 = b ^ (-(3/2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  norm_num

/-- The second and fourth moments of a difference of two spins under the regular law. -/
theorem regular_pair {Ct K2 C1 Cr Cm KC K : ℝ} (hCm : 0 ≤ Cm)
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
    (W : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (hE : Stiff.IsFrame (W.pred V) E) [IsProbabilityMeasure (euclidLaw W.b (W.W V E))]
    {α : ℝ} (hS : SiteMoments W V E α C1 Cr Cm)
    (hb : 0 < W.b) (hτ : 0 < W.tests.τ) (hτ1 : W.tests.τ ≤ 1)
    (hbτ : W.b ^ (-(1/2 : ℝ)) ≤ W.tests.τ^3) (hCt : Ct * W.tests.τ ≤ 1)
    (ht : ∀ x, tav α V (g.index x) ≤ Ct * W.tests.τ)
    (hC : ∀ x y, |g.C W.φ W.incoming.K x y| ≤ KC)
    (a c : g.X) (hac : siteDist (g.index a) (g.index c) ≤ 3)
    (hT : ‖W.pred V a - W.pred V c‖ ≤ K2 * (tav α V (g.index a) + tav α V (g.index c))) :
    (∫ z, (‖W.q V E z a - W.q V E z c‖^2)^1 ∂euclidLaw W.b (W.W V E)) ≤
        ‖W.pred V a - W.pred V c‖^2 + W.b⁻¹ * d * (g.C W.φ W.incoming.K a a +
          g.C W.φ W.incoming.K c c - 2 * g.C W.φ W.incoming.K a c) +
          K * (W.b ^ (-(3/2 : ℝ)) +
            W.tests.τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2)) ∧
      (∫ z, (‖W.q V E z a - W.q V E z c‖^2)^2 ∂euclidLaw W.b (W.W V E)) ≤
        K * (W.b ^ (-(3/2 : ℝ)) +
          W.tests.τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2)) := by
  obtain ⟨hsite, hmean, hcov⟩ := hS
  have hCm3 : Cm ≤ Cm * Real.exp 3 :=
    le_mul_of_one_le_right hCm (Real.one_le_exp (by norm_num))
  have hr : 0 < W.b ^ (-(1/2 : ℝ)) := Real.rpow_pos_of_pos hb _
  have hls (x : g.X) : 0 ≤ localScale W α V x := add_nonneg hr.le (tav_nonneg _ _ _)
  have hnorm (x : g.X) : (eLpNorm (fun z => euclidSite z x) 6
      (euclidLaw W.b (W.W V E))).toReal ≤
        C1 * tav α V (g.index x)^3 + (2*Cr)/2 * W.b ^ (-(1/2 : ℝ)) := by
    rw [mul_div_cancel_left₀ Cr two_ne_zero]
    exact (hsite x).2
  have hmean' (x : g.X) : ‖∫ z, euclidSite z x ∂euclidLaw W.b (W.W V E)‖ ≤
      (Cm * Real.exp 3) * (W.b ^ (-(1/2 : ℝ)) + tav α V (g.index x))^3 :=
    (hmean x).trans (mul_le_mul_of_nonneg_right hCm3 (pow_nonneg (hls x) 3))
  obtain ⟨ea, hea⟩ := (hE a).2.1
  obtain ⟨ec, hec⟩ := (hE c).2.1
  have hcov' (x y : g.X) (hxy : siteDist (g.index x) (g.index y) ≤ 3)
      (u s : Amb (d+1)) (hu : ‖u‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
      |(∫ z, ⟪u, E x (euclidSite z x)⟫ * ⟪s, E y (euclidSite z y)⟫
          ∂euclidLaw W.b (W.W V E)) -
        (W.b ^ (-(1/2 : ℝ)))^2 * g.C W.φ W.incoming.K x y *
          ⟪u, Bg.spinProj (W.pred V x) (Bg.spinProj (W.pred V y) s)⟫| ≤
        (Cm * Real.exp 3) * (W.b ^ (-(1/2 : ℝ)) + tav α V (g.index x))^4 := by
    rw [rpow_neg_half_sq hb]
    refine (hcov x y u s hu hs).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCm)
      (pow_nonneg (hls x) 4)
    exact Real.exp_le_exp.mpr (by exact_mod_cast hxy)
  have h0 (x : g.X) : siteDist (g.index x) (g.index x) ≤ 3 := by simp [siteDist]
  have haa := hcov' a a (h0 a)
  have hcc := hcov' c c (h0 c)
  have hac' := hcov' a c hac
  rw [hea] at haa hac'
  rw [hec] at hcc hac'
  have h := Hpair (EuclidCoords g.X d) (euclidLaw W.b (W.W V E)) W.trunc W.tests.τ
    (W.b ^ (-(1/2 : ℝ))) (tav α V (g.index a)) (tav α V (g.index c)) hτ hτ1 hr hbτ
    (tav_nonneg _ _ _) (tav_nonneg _ _ _) (ht a) (ht c) hCt (W.pred V a) (W.pred V c)
    (hE a).1 (hE c).1 hT ea ec _ _ (hsite a).1 (hsite c).1 (hnorm a) (hnorm c)
    (hmean' a) (hmean' c) _ _ _ (hC a c) haa hcc hac'
  rw [rpow_neg_half_sq hb, rpow_neg_half_cube hb] at h
  have hqa (z : EuclidCoords g.X d) : W.q V E z a =
      spinAt (W.pred V a) ea (cutCoord W.trunc W.tests.τ (euclidSite z a)) := by
    rw [← hea]
    rfl
  have hqc (z : EuclidCoords g.X d) : W.q V E z c =
      spinAt (W.pred V c) ec (cutCoord W.trunc W.tests.τ (euclidSite z c)) := by
    rw [← hec]
    rfl
  simp only [hqa, hqc, pow_one]
  exact h

/-- The second and fourth moments of a difference of two spins under the residual law: the
regular law up to the wall coupling. -/
theorem residual_pair (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    (W : ConditionalData g d)
    {c B a₀ csp M' p Cc ac Ch ch vh cstar CE Λ : ℝ} {M Ader : ℕ → ℝ} {j₀ N₀ : ℕ}
    {Cp cp : ℝ≥0 → ℝ}
    (hI : W.Input c B a₀ csp M' p Cc ac Ch ch vh M Ader j₀)
    {V : Config g.Y (d+1)} (hV : V ∈ chart W.tests.τ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (W.pred V) E)
    (hτ : 0 < W.tests.τ) (hτ1 : W.tests.τ ≤ 1)
    (hcen : ∀ x, ‖(W.centres V x : Amb (d+1)) - W.pred V x‖ + 2*W.tests.σ < W.tests.τ/32)
    (hchart : ∀ z, (∀ x, ‖W.q V E z x‖ = 1) ∧
      W.q V E z ∈ ambientChart (chart (W.tests.τ/2)))
    (hγ : 0 < cstar / (g.L : ℝ)^2)
    (hpot : ∀ m, N₀ ≤ m → EuclidPotential (W.WM V E m) (cstar / (g.L : ℝ)^2))
    (hcoup : ∀ N ≥ N₀, ConditionalCoupling W V E N cstar CE Cp cp)
    (hpos : 0 < g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V)
    [IsProbabilityMeasure (euclidLaw W.b (W.W V E))]
    (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord W.trunc τ z - cutCoord W.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (x y : g.X) {j : ℕ} (hj : j = 1 ∨ j = 2) :
    ∫ q, pairPow x y j q ∂compactResidual W V ≤
      (∫ z, (‖W.q V E z x - W.q V E z y‖^2)^j ∂euclidLaw W.b (W.W V E)) +
        128 * Λ * (Cp 2 * Real.exp (-cp 2 * W.b)) := by
  refine integral_pairPow_compact_le hN hd W hI hV hE hτ hτ1 hcen hchart
    ⟨_, N₀, hγ, hpot⟩ hpos hΛ hlip (N₁ := N₀) (fun N hN => ?_) x y hj
  obtain ⟨ν, hν, hc, hz⟩ := hcoup N hN
  refine ⟨ν, hν, hc, fun x => ?_⟩
  have h := (hz 2 le_rfl).1 x
  exact_mod_cast h

end SigmaModel.TiltGrowthMeans
