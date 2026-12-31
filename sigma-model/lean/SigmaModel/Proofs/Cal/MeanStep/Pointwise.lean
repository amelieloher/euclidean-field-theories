module

public import SigmaModel.Proofs.Cal.MeanStep.Regular

/-!
# The mean of one residual spin at one coarse field, for CalMeanStep, P2:L5000–5009
The defect of the radius of the prediction is carried by the signed row of the prediction
matrix, and the second moment of the regular coordinate comes from its covariance.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel.CalMeanStep

open Compact Stiff Grad

variable {d : ℕ}

/-- The radius of a signed average of unit vectors differs from one by at most the weighted
squared distances from the average. -/
theorem radius_defect_le {Y : Type*} [Fintype Y] (P : Y → ℝ) (hP : ∑ y, P y = 1)
    (v : Y → Amb (d+1)) (hv : ∀ y, ‖v y‖ = 1) (a : Amb (d+1)) (ha : a = ∑ y, P y • v y) :
    |1 - ‖a‖| ≤ ∑ y, |P y| * ‖v y - a‖^2 := by
  have h1 : ∑ y, P y * ‖v y - a‖^2 = 1 - ‖a‖^2 := by
    have h2 (y : Y) : P y * ‖v y - a‖^2 =
        P y * (1 + ‖a‖^2) - 2 * ⟪P y • v y, a⟫ := by
      rw [norm_sub_sq_real, hv, real_inner_smul_left]
      ring
    simp only [h2]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP, ← Finset.mul_sum, ← sum_inner, ← ha,
      real_inner_self_eq_norm_sq]
    ring
  have h3 : |1 - ‖a‖| ≤ |1 - ‖a‖^2| := by
    have h4 : 1 - ‖a‖^2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
    rw [h4, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    linarith [norm_nonneg a]
  refine h3.trans ?_
  rw [← h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v y - a‖)]

/-- The second moment of a coordinate from the covariance in the frame directions. -/
theorem second_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) {z : Ω → Amb d} (hz : MemLp z 2 μ)
    {A M : ℝ} (hA : 0 ≤ A)
    (hcov : ∀ u : Amb (d+1), ‖u‖ ≤ 1 →
      |(∫ a, ⟪u, e (z a)⟫ * ⟪u, e (z a)⟫ ∂μ) -
        A * ⟪u, Bg.spinProj T (Bg.spinProj T u)⟫| ≤ M)
    (hT : ‖T‖ = 1) :
    ∫ a, ‖z a‖^2 ∂μ ≤ d * (A + M) := by
  have hcoord (j : Fin d) : MemLp (fun a => z a j) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j).comp_memLp' hz
  have h1 : ∫ a, ‖z a‖^2 ∂μ = ∑ j : Fin d, ∫ a, (z a j)^2 ∂μ := by
    rw [← integral_finsetSum _ fun j _ => (hcoord j).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have h2 (j : Fin d) : ∫ a, (z a j)^2 ∂μ ≤ A + M := by
    set u := e (EuclideanSpace.single j (1 : ℝ)) with hu
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, e.norm_map, PiLp.norm_single, norm_one]
    have h3 (a : Ω) : ⟪u, e (z a)⟫ = z a j := by
      rw [hu, e.inner_map_map, EuclideanSpace.inner_single_left]
      simp
    have h4 := hcov u hu1
    simp only [h3, ← sq] at h4
    have h5 : A * ⟪u, Bg.spinProj T (Bg.spinProj T u)⟫ ≤ A := by
      refine mul_le_of_le_one_right hA ?_
      have hp (v : Amb (d+1)) : ‖Bg.spinProj T v‖ ≤ ‖v‖ := by
        have h : ‖Bg.spinProj T v‖^2 ≤ ‖v‖^2 := by
          have h6 : Bg.spinProj T v = v - ⟪T, v⟫ • T := by
            simp [Bg.spinProj]
          rw [h6, norm_sub_sq_real, real_inner_smul_right, norm_smul, hT, mul_one,
            Real.norm_eq_abs, sq_abs, real_inner_comm T v]
          nlinarith [sq_nonneg ⟪T, v⟫]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
      refine (real_inner_le_norm _ _).trans ?_
      have h8 := (hp (Bg.spinProj T u)).trans ((hp u).trans hu1)
      exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans h8
    have h7 := (abs_le.mp h4).2
    linarith
  rw [h1]
  refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The compact mean of one spin against the prediction. -/
theorem compact_mean_predict_le (hN : GradNormalizedWallLimit.Stmt) (hd : 2 ≤ d)
    {g : Grid} (D : ConditionalData g d)
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hI : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    {V : Config g.Y (d+1)} (hV : V ∈ chart D.tests.τ)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hcen : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2*D.tests.σ < D.tests.τ/32)
    (hchart : ∀ z, (∀ x, ‖D.q V E z x‖ = 1) ∧
      D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    (hconv : ∃ (γ : ℝ) (N₀ : ℕ), 0 < γ ∧ ∀ m ≥ N₀, EuclidPotential (D.WM V E m) γ)
    (hpos : 0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V)
    [IsFiniteMeasure (compactResidual D V)]
    [IsProbabilityMeasure (euclidLaw D.b (D.W V E))]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlip : ∀ τ : ℝ, 0 < τ → ∀ z z' : Amb d,
      ‖cutCoord D.trunc τ z - cutCoord D.trunc τ z'‖ ≤ Λ * ‖z - z'‖)
    {ε : ℝ} {N₁ : ℕ} (hcoup : ∀ N ≥ N₁, ∃ ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d),
      IsProbabilityMeasure ν ∧
      Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E N)) ν ∧
      ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) 2 ν ∧
        euclidLp ν 2 (fun z => euclidSite (z.2-z.1) x) ≤ ε)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {x : g.X} (hz : MemLp (fun z => euclidSite z x) 2 (euclidLaw D.b (D.W V E)))
    {m₁ m₂ : ℝ} (h1 : ‖∫ z, euclidSite z x ∂euclidLaw D.b (D.W V E)‖ ≤ m₁)
    (h2 : ∫ z, ‖euclidSite z x‖^2 ∂euclidLaw D.b (D.W V E) ≤ m₂) :
    ‖(∫ q, (q x : Amb (d+1)) ∂compactResidual D V) - g.predict D.φ D.incoming.K V x‖ ≤
      2*Λ*ε + (∑ Y, |g.P D.φ D.incoming.K x Y| *
        ‖(V Y : Amb (d+1)) - g.predict D.φ D.incoming.K V x‖^2) +
      m₁ + (1 + 32/D.tests.τ) * m₂ := by
  set a₀ := g.predict D.φ D.incoming.K V x with ha₀
  have hwall := compact_mean_sub_le hN hd D hI hV hE hτ hτ1 hcen hchart hconv hpos hΛ hlip
    hcoup x
  have hTx : ‖D.pred V x‖ = 1 := (hE x).1
  obtain ⟨e, he⟩ := (hE x).2.1
  have hsplit : ‖a₀‖ • D.pred V x = a₀ := by
    change ‖a₀‖ • (‖a₀‖⁻¹ • a₀) = a₀
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne x)), one_smul]
  have hreg : (∫ z, D.q V E z x ∂euclidLaw D.b (D.W V E)) =
      ∫ z, spinAt (D.pred V x) e (cutCoord D.trunc D.tests.τ (euclidSite z x))
        ∂euclidLaw D.b (D.W V E) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change spinAt (D.pred V x) (E x) _ = _
    rw [he]
  have hrad := radial_mean (μ := euclidLaw D.b (D.W V E)) hTx e D.trunc hτ hτ1 hz ‖a₀‖
  rw [hsplit, ← hreg] at hrad
  have hdef := radius_defect_le (fun Y => g.P D.φ D.incoming.K x Y) (hrow x)
    (fun Y => (V Y : Amb (d+1))) (fun Y => mem_sphere_zero_iff_norm.mp (V Y).2) a₀ ha₀
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∫ q, (q x : Amb (d+1)) ∂compactResidual D V)
    (∫ z, D.q V E z x ∂euclidLaw D.b (D.W V E)) a₀
  have h3 : (1 + 32/D.tests.τ) * (∫ z, ‖euclidSite z x‖^2 ∂euclidLaw D.b (D.W V E)) ≤
      (1 + 32/D.tests.τ) * m₂ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end SigmaModel.CalMeanStep
