module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectionDirect.Basic

/-!
# GradProjectionDirect: the second moments of the coupled velocities
P2:L3567–3575. The energy of the regular velocity and the square moment of the
compact velocity are bounded by the fixed tangent direction, uniformly in the volume.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory Compact Stiff Grad
open scoped ENNReal NNReal

noncomputable section

/-- The square integral is the square of the `L²` seminorm. -/
theorem integral_norm_sq_eq {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} (h : MemLp f 2 μ) :
    ∫ z, ‖f z‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∫ z, ‖f z‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0]
  norm_num

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)}
  {E : Frame d g.X} {w : g.Y → Amb (d+1)}
  {u : EuclidCoords g.X d → EuclidCoords g.X d} {a B c : ℝ}
  {ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d)}

/-- The regular velocity is square integrable against the Euclidean law. -/
private theorem regular_moment (hν : GradCompactCoupling D V E w u a B c ν) (x : g.X) :
    MemLp (fun z => liftVelocity D V E w u z x) 2 (euclidLaw D.b (D.W V E)) ∧
      (eLpNorm (fun z => liftVelocity D V E w u z x) 2
        (euclidLaw D.b (D.W V E))).toReal ≤ B * D.H a w x := by
  have := hν.1
  have : IsProbabilityMeasure (euclidLaw D.b (D.W V E)) := by
    rw [← hν.2.1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨-, -, -, h4, -, -, hle⟩ := hν.2.2.2.2.1 x
  refine ⟨h4.mono_exponent (by norm_num), le_trans ?_ hle⟩
  unfold euclidLp
  refine ENNReal.toReal_mono h4.eLpNorm_lt_top.ne ?_
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- The energy of the regular velocity is uniformly bounded, P2:L3567. -/
theorem lift_energy_le (hg : g.Legal) (ha : 0 < a) {K BW : ℝ} (hK : 0 ≤ K) (hBW : 0 ≤ BW)
    (W : Matrix g.X g.X ℝ) (hW : ∀ x, ∑ y, |W x y| ≤ BW)
    (hν : GradCompactCoupling D V E w u a B c ν)
    (hInt : Integrable (fun z => normalizedExtension
      (fun q => metric K W q (liftVelocity D V E w u z)) (D.q V E z))
      (euclidLaw D.b (D.W V E))) :
    (∫ z, normalizedExtension (fun q => metric K W q (liftVelocity D V E w u z))
      (D.q V E z) ∂euclidLaw D.b (D.W V E)) ≤
      metricBound BW K * (B ^ 2 * (max (kernelBound a g.L) 0 * countSq w)) := by
  set μ := euclidLaw D.b (D.W V E) with hμ
  have hC := metricBound_nonneg hBW hK
  have hi (x : g.X) : Integrable (fun z => ‖liftVelocity D V E w u z x‖ ^ 2) μ :=
    (regular_moment hν x).1.integrable_norm_pow two_ne_zero
  have hs : Integrable (fun z => metricBound BW K *
      ∑ x, ‖liftVelocity D V E w u z x‖ ^ 2) μ :=
    (integrable_finsetSum _ fun x _ => hi x).const_mul _
  refine (integral_mono hInt hs fun z => ?_).trans ?_
  · unfold normalizedExtension
    split
    · exact metric_le_countSq hK W hW _ _
    · exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [integral_const_mul, integral_finsetSum _ fun x _ => hi x]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hx (x : g.X) : ∫ z, ‖liftVelocity D V E w u z x‖ ^ 2 ∂μ ≤ B ^ 2 * D.H a w x ^ 2 := by
    rw [integral_norm_sq_eq (regular_moment hν x).1, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (regular_moment hν x).2 2
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (sum_H_sq_le D hg ha w).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (countSq_nonneg w))

/-- The constant of the square moment of the joint velocity. -/
def velocityBound (a B : ℝ) (L : ℕ) : ℝ := 4 * B ^ 2 * max (kernelBound a L) 0 + 1

theorem velocityBound_pos (a B : ℝ) (L : ℕ) : 0 < velocityBound a B L := by
  have : 0 ≤ 4 * B ^ 2 * max (kernelBound a L) 0 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_max_right _ _)
  unfold velocityBound
  linarith

/-- The square moment of the compact velocity, P2:L3553. -/
theorem velocity_moment (hg : g.Legal) (ha : 0 < a) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hb : 0 ≤ D.b) (hν : GradCompactCoupling D V E w u a B c ν) :
    Integrable (fun z => countSq (Sum.elim z.2.2 w)) ν ∧
      ∫ z, countSq (Sum.elim z.2.2 w) ∂ν ≤ velocityBound a B g.L * countSq w := by
  have := hν.1
  have he (z : EuclidCoords g.X d × Grad.SpinVelocity g d) :
      countSq (Sum.elim z.2.2 w) = (∑ x, ‖z.2.2 x‖ ^ 2) + countSq w := by
    unfold countSq
    rw [Fintype.sum_sum_type]
    rfl
  have hm (x : g.X) : MemLp (fun z => z.2.2 x) 2 ν := (hν.2.2.2.2.1 x).1
  have hi (x : g.X) : Integrable (fun z => ‖z.2.2 x‖ ^ 2) ν :=
    (hm x).integrable_norm_pow two_ne_zero
  have hsum : Integrable (fun z => ∑ x, ‖z.2.2 x‖ ^ 2) ν :=
    integrable_finsetSum _ fun x _ => hi x
  have hx (x : g.X) : ∫ z, ‖z.2.2 x‖ ^ 2 ∂ν ≤ 4 * B ^ 2 * D.H a w x ^ 2 := by
    obtain ⟨-, -, h3, -, -, h6, -⟩ := hν.2.2.2.2.1 x
    have hv := regular_moment hν x
    have hv' : MemLp (fun z => liftVelocity D V E w u z.1 x) 2 ν := by
      have h := hv.1
      rw [← hν.2.1] at h
      exact h.comp_of_map measurable_fst.aemeasurable
    have heq : eLpNorm (fun z => liftVelocity D V E w u z.1 x) 2 ν =
        eLpNorm (fun z => liftVelocity D V E w u z x) 2 (euclidLaw D.b (D.W V E)) := by
      have h := hv.1.aestronglyMeasurable
      rw [← hν.2.1] at h ⊢
      exact (eLpNorm_map_measure h measurable_fst.aemeasurable).symm
    have hH := H_nonneg D a w x
    have hdiff : (eLpNorm (fun z => z.2.2 x - liftVelocity D V E w u z.1 x) 2 ν).toReal ≤
        B * D.H a w x := by
      refine le_trans h6 (mul_le_mul_of_nonneg_right ?_ hH)
      refine mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr ?_)
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hc hb)
    have htri : eLpNorm (fun z => z.2.2 x) 2 ν ≤
        eLpNorm (fun z => z.2.2 x - liftVelocity D V E w u z.1 x) 2 ν +
          eLpNorm (fun z => liftVelocity D V E w u z.1 x) 2 ν := by
      refine le_trans (le_of_eq ?_) (eLpNorm_add_le one_le_two)
      congr 1
      funext z
      simp
    have h2 : (eLpNorm (fun z => z.2.2 x) 2 ν).toReal ≤ 2 * (B * D.H a w x) := by
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨h3.eLpNorm_lt_top.ne, hv'.eLpNorm_lt_top.ne⟩) htri).trans ?_
      rw [ENNReal.toReal_add h3.eLpNorm_lt_top.ne hv'.eLpNorm_lt_top.ne, two_mul]
      exact add_le_add hdiff (heq ▸ hv.2)
    rw [integral_norm_sq_eq (hm x)]
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2).trans_eq ?_
    ring
  refine ⟨(hsum.add (integrable_const (countSq w))).congr
    (.of_forall fun z => (he z).symm), ?_⟩
  simp_rw [he]
  rw [integral_add hsum (integrable_const _), integral_finsetSum _ fun x _ => hi x,
    integral_const, probReal_univ, one_smul]
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [← Finset.mul_sum] at h
  have h' := (sum_H_sq_le D hg ha w).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ 0) (countSq_nonneg w))
  have h'' := mul_le_mul_of_nonneg_left h' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg B))
  unfold velocityBound
  linear_combination h + h''

end

end SigmaModel.GradProjectionDirect
