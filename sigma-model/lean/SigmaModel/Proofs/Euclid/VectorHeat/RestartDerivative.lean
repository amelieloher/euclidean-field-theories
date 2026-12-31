module

public import SigmaModel.Proofs.Euclid.Flow.Contraction
public import SigmaModel.Proofs.Euclid.Covariance.HeatTools
public import SigmaModel.Statements.Euclid.Flow

/-!
# Differentiating a synchronous pair expectation
Used in EuclidVectorHeatSemigroup, P2:L2581–2584.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidVectorHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Differentiating a weighted expectation of a uniformly Lipschitz family.
Centering at the base point makes the test integrable under an L¹ weight. -/
theorem weighted_derivative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → ℝ → ℝ} {D w : Ω → ℝ}
    (hm : ∀ h, Measurable (fun ξ => A ξ h)) (hD : Measurable D)
    (hw : Measurable w) (hi : Integrable w μ)
    (hl : ∀ ξ, LipschitzWith 1 (A ξ))
    (hd : ∀ ξ, HasDerivAt (A ξ) (D ξ) 0) :
    Integrable (fun ξ => D ξ * w ξ) μ ∧
      HasDerivAt (fun h => ∫ ξ, (A ξ h - A ξ 0) * w ξ ∂μ)
        (∫ ξ, D ξ * w ξ ∂μ) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip (s := Set.univ)
    (bound := fun ξ => ‖w ξ‖) Filter.univ_mem
  · exact Eventually.of_forall fun h => ((hm h).sub (hm 0) |>.mul hw).aestronglyMeasurable
  · simp only [sub_self, zero_mul]
    exact integrable_zero _ _ _
  · exact (hD.mul hw).aestronglyMeasurable
  · filter_upwards with ξ
    apply LipschitzWith.lipschitzOnWith
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [show (A ξ x - A ξ 0) * w ξ - (A ξ y - A ξ 0) * w ξ =
      (A ξ x - A ξ y) * w ξ by ring, norm_mul, Real.coe_nnabs,
      abs_of_nonneg (norm_nonneg _)]
    have h := (lipschitzWith_iff_norm_sub_le.mp (hl ξ)) x y
    simp only [NNReal.coe_one, one_mul] at h
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right h (norm_nonneg (w ξ))
  · exact hi.norm
  · exact ae_of_all _ fun ξ => ((hd ξ).sub_const (A ξ 0)).mul_const (w ξ)

/-- A Euclidean contraction restricted to a coordinate line is 1-Lipschitz
in each output coordinate. -/
theorem line_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (A : (I → ℝ) → I → ℝ)
    (hA : ∀ u v, ‖(WithLp.toLp 2 (A u - A v) : EuclideanSpace ℝ I)‖ ≤
      ‖(WithLp.toLp 2 (u - v) : EuclideanSpace ℝ I)‖)
    (z : I → ℝ) (c e : I) :
    LipschitzWith 1 (fun h : ℝ => A (z + h • Pi.single c 1) e) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simp only [NNReal.coe_one, one_mul]
  calc
    _ ≤ ‖(WithLp.toLp 2 (A (z + x • Pi.single c 1) - A (z + y • Pi.single c 1)) :
        EuclideanSpace ℝ I)‖ := PiLp.norm_apply_le _ e
    _ ≤ ‖(WithLp.toLp 2 ((z + x • Pi.single c 1) - (z + y • Pi.single c 1)) :
        EuclideanSpace ℝ I)‖ := hA _ _
    _ = ‖x-y‖ := by
      rw [show (z + x • Pi.single c 1) - (z + y • Pi.single c 1) =
        Pi.single c (x-y) by
          ext i
          by_cases hi : i = c <;> simp [hi, Pi.add_apply, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul]]
      exact PiLp.norm_single 2 _ _ _

theorem flow_nonexpansive {γ b : ℝ} {N : EuclidNoise ι d}
    {X : EuclidFlow N} {W : EuclidCoords ι d → ℝ}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) (ξ : N.Ω) {t : ℝ} (ht : 0 ≤ t) (u v : EuclidCoords ι d) :
    ‖(WithLp.toLp 2 (X ξ u t - X ξ v t) : EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
      ‖(WithLp.toLp 2 (u-v) : EuclideanSpace ℝ (EuclidCoord ι d))‖ := by
  have h := EuclidFlowContraction.proof d γ b W N X hb hN hW hX ξ u v t ht
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hW.1])))

/-- The derivative of the trajectory along an initial coordinate line is the
corresponding propagator column. -/
theorem flow_line_derivative (hr : EuclidFlowRegularity.Stmt) (hj : EuclidFlowJacobian.Stmt)
    {γ b : ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N} {W : EuclidCoords ι d → ℝ}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ ξ z t, 0 ≤ t → ∀ c e,
        HasDerivAt (fun h : ℝ => X ξ (z + h • Pi.single c 1) t e)
          (G (ξ,z) t 0 e c) 0 := by
  let _ := N.space
  intro G hG ξ z t ht c e
  have hreg := (hr d γ b W N X hb hN hW hX).1 ξ t ht
  have hd : HasDerivAt (fun h : ℝ => z + h • Pi.single c (1 : ℝ))
      (Pi.single c 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ))).const_add z
  have hF : Differentiable ℝ (fun u => X ξ u t e) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) e).contDiff.comp
      hreg).differentiable (by simp)
  have h := (hF (z + (0 : ℝ) • Pi.single c 1)).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [zero_smul, add_zero, Function.comp_def] at h
  change HasDerivAt _ (Bg.coordDeriv c (fun u => X ξ u t e) z) 0 at h
  rwa [hj d γ b W N X hb hN hW hX G hG ξ z t e c ht] at h

theorem composed_flow_line_derivative (hr : EuclidFlowRegularity.Stmt)
    (hj : EuclidFlowJacobian.Stmt)
    {γ b : ℝ} {N : EuclidNoise ι d} {X : EuclidFlow N} {W : EuclidCoords ι d → ℝ}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidPotential W γ)
    (hX : X.IsSolution N W) :
    letI := N.space
    ∀ G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d,
      G.IsSolution W (fun p => X p.1 p.2) →
      ∀ ξ η z s t, 0 ≤ s → 0 ≤ t → ∀ c e,
        HasDerivAt (fun h : ℝ => X η (X ξ (z + h • Pi.single c 1) s) t e)
          (∑ k, G (ξ,z) s 0 k c * G (η,X ξ z s) t 0 e k) 0 := by
  let _ := N.space
  intro G hG ξ η z s t hs ht c e
  have hin : HasDerivAt (fun h : ℝ => X ξ (z + h • Pi.single c 1) s)
      (fun k => G (ξ,z) s 0 k c) 0 :=
    hasDerivAt_pi.mpr fun k => flow_line_derivative hr hj hb hN hW hX G hG ξ z s hs c k
  have hreg := (hr d γ b W N X hb hN hW hX).1 η t ht
  have hd : Differentiable ℝ (fun u => X η u t e) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) e).contDiff.comp
      hreg).differentiable (by simp)
  have h := (hd (X ξ (z + (0 : ℝ) • Pi.single c 1) s)).hasFDerivAt.comp_hasDerivAt 0 hin
  simp only [zero_smul, add_zero] at h
  rw [EuclidCovariance.linear_apply_sum] at h
  change HasDerivAt _ (∑ k, G (ξ,z) s 0 k c *
    Bg.coordDeriv k (fun u => X η u t e) (X ξ z s)) 0 at h
  simp_rw [hj d γ b W N X hb hN hW hX G hG η (X ξ z s) t e _ ht] at h
  exact h

end SigmaModel.EuclidVectorHeatTools


