module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Statements.Grad.StepAssembly
public import SigmaModel.Proofs.Cal.MeanStep.Pointwise
public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit

/-!
# The mean of the residual field of one step, for CalMeanStep, P2:L5000–5009
The conclusions of the conditional inverse, of the Taylor bounds and of the coordinate moments
at one coarse field give the mean of a residual spin with an error of the square of the local
scale.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.CalMeanStep

open Compact Stiff Grad

variable {d : ℕ} {g : Grid}

/-- The conclusions of `GradCoordinateMoments` at one coarse field. -/
@[expose] def MomentBounds (D : ConditionalData g d) (α Cm : ℝ) (V : Config g.Y (d+1))
    (E : Frame d g.X) : Prop :=
  (∀ x, MemLp (fun z => euclidSite z x) 2 (euclidLaw D.b (D.W V E)) ∧
    ‖∫ z, euclidSite z x ∂euclidLaw D.b (D.W V E)‖ ≤ Cm * localScale D α V x ^ 3) ∧
  ∀ x y (u s : Amb (d+1)), ‖u‖ ≤ 1 → ‖s‖ ≤ 1 →
    |(∫ z, inner ℝ u (E x (euclidSite z x)) * inner ℝ s (E y (euclidSite z y))
        ∂euclidLaw D.b (D.W V E)) -
      D.b⁻¹ * g.C D.φ D.incoming.K x y *
        inner ℝ u (Bg.spinProj (D.pred V x) (Bg.spinProj (D.pred V y) s))| ≤
      Cm * Real.exp (1 * siteDist (g.index x) (g.index y)) * localScale D α V x ^ 4

/-- The bound on the mean of one residual spin from the data at one coarse field. -/
theorem residual_mean_le (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    {D : ConditionalData g d}
    {c B a csp M' p Cc ac Ch ch vh cstar CE α lmax Cm KC : ℝ} {M Ader : ℕ → ℝ}
    {j N₀ : ℕ} {Cp cp : ℝ≥0 → ℝ}
    (hI : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hc : 0 < c) (hcs : 0 < cstar)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    (hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    [IsProbabilityMeasure (euclidLaw D.b (D.W V E))]
    (hwall : ∀ m, N₀ ≤ m → EuclidPotential (D.WM V E m) (cstar / (g.L : ℝ)^2))
    (hcoup : ∀ N ≥ N₀, ConditionalCoupling D V E N cstar CE Cp cp)
    (hchart : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
      D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    (hmom : MomentBounds D α Cm V E)
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    [IsProbabilityMeasure (compactResidual D V)]
    (hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hb : 0 < D.b) (hL : 0 < g.L)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    (hCm : 0 < Cm) (hC : ∀ x, |g.C D.φ D.incoming.K x x| ≤ KC)
    (x : g.X) (hl : localScale D α V x ≤ lmax) :
    ‖(∫ q, (q x : Amb (d+1)) ∂compactResidual D V) - g.predict D.φ D.incoming.K V x‖ ≤
      2*Λ*(Cp 2 * Real.exp (-cp 2 * D.b)) +
      (Cm * lmax + (1 + 32/D.tests.τ) * ((d : ℝ) * (KC + Cm * lmax^2))) *
        localScale D α V x ^ 2 +
      ∑ Y, |g.P D.φ D.incoming.K x Y| *
        ‖(V Y : Amb (d+1)) - g.predict D.φ D.incoming.K V x‖^2 := by
  set l := localScale D α V x with hldef
  have hav : 0 ≤ edgeAverage α (Bg.ambientConfig V) (g.index x) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  have hbl : D.b ^ (-(1/2 : ℝ)) ≤ l := by
    rw [hldef]
    exact le_add_of_nonneg_right hav
  have hbl0 : 0 ≤ D.b ^ (-(1/2 : ℝ)) := Real.rpow_nonneg hb.le _
  have hl0 : 0 ≤ l := hbl0.trans hbl
  have hinv : D.b⁻¹ ≤ l^2 := by
    have h := pow_le_pow_left₀ hbl0 hbl 2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      show (-(1/2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h
  obtain ⟨hz, hm1⟩ := hmom.1 x
  have hTx : ‖D.pred V x‖ = 1 := (hE x).1
  obtain ⟨e, he⟩ := (hE x).2.1
  have hcov (u : Amb (d+1)) (hu : ‖u‖ ≤ 1) :
      |(∫ z, ⟪u, e (euclidSite z x)⟫ * ⟪u, e (euclidSite z x)⟫ ∂euclidLaw D.b (D.W V E)) -
        D.b⁻¹ * g.C D.φ D.incoming.K x x *
          ⟪u, Bg.spinProj (D.pred V x) (Bg.spinProj (D.pred V x) u)⟫| ≤ Cm * l^4 := by
    have h := hmom.2 x x u u hu hu
    have h0 : siteDist (g.index x) (g.index x) = 0 := by simp [siteDist]
    rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, he] at h
    exact h
  have hm2 : ∫ z, ‖euclidSite z x‖^2 ∂euclidLaw D.b (D.W V E) ≤
      (d : ℝ) * (KC + Cm * lmax^2) * l^2 := by
    have hA : 0 ≤ D.b⁻¹ * |g.C D.φ D.incoming.K x x| :=
      mul_nonneg (inv_nonneg.mpr hb.le) (abs_nonneg _)
    have h := second_moment_le (μ := euclidLaw D.b (D.W V E)) (T := D.pred V x) e
      (z := fun z => euclidSite z x) hz (A := D.b⁻¹ * g.C D.φ D.incoming.K x x)
      (M := Cm * l^4)
    have hCxx : 0 ≤ g.C D.φ D.incoming.K x x := by
      have hpd : (g.A D.φ D.incoming.K).PosDef :=
        grad_posDef_of_precision D hc hL hI.2.2.2.1
      exact hpd.inv.posSemidef.diag_nonneg
    refine (h (mul_nonneg (inv_nonneg.mpr hb.le) hCxx) hcov hTx).trans ?_
    have h1 : D.b⁻¹ * g.C D.φ D.incoming.K x x ≤ l^2 * KC := by
      refine mul_le_mul hinv ((le_abs_self _).trans (hC x)) hCxx (sq_nonneg _)
    have h2 : Cm * l^4 ≤ Cm * lmax^2 * l^2 := by
      have h3 := pow_le_pow_left₀ hl0 hl 2
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg l)
      have h5 := mul_le_mul_of_nonneg_left h4 hCm.le
      nlinarith
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    nlinarith
  have hm1' : ‖∫ z, euclidSite z x ∂euclidLaw D.b (D.W V E)‖ ≤ Cm * lmax * l^2 := by
    refine hm1.trans ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (sq_nonneg l)) hCm.le
    change Cm * l^3 ≤ _
    nlinarith
  have hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1 := hI.2.2.2.1.2.2.2.2.1
  have hc2 : ∀ N ≥ N₀, ∃ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
      IsProbabilityMeasure ν ∧
      Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν ∧
      ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) 2 ν ∧
        euclidLp ν 2 (fun z => euclidSite (z.2-z.1) x) ≤ Cp 2 * Real.exp (-cp 2 * D.b) := by
    intro N hN'
    obtain ⟨ν, hν, hc, h⟩ := hcoup N hN'
    exact ⟨ν, hν, hc, fun y => (h 2 le_rfl).1 y⟩
  have hmain := compact_mean_predict_le hN hd D hI hV hE hτ hτ1 hcen hchart
    ⟨cstar / (g.L : ℝ)^2, N₀, div_pos hcs (pow_pos (by exact_mod_cast hL) 2), hwall⟩ hpos
    hΛ hlip hc2 hrow hne hz hm1' hm2
  refine hmain.trans (le_of_eq ?_)
  ring

end SigmaModel.CalMeanStep
