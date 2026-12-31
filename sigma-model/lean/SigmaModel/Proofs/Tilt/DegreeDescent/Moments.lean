module

public import SigmaModel.Defs.Cal.Setup
public import SigmaModel.Proofs.Cal.ScalarLong.Average
public import Mathlib.Analysis.MeanInequalities

/-!
# Products of averaged spins under the reference laws, for `TiltDegreeDescent` (P2:L5418)

A bound for the `m`-th moment of the averaged spin, uniform over supported data at the end,
bounds every product of `m` components under the laws `E.P` and `E.T0 T` (Hölder).
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal

namespace SigmaModel.TiltDegreeDescent

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {E : Cal.Reference D true}

/-- The reference law is the run from the law of its terminal field. -/
theorem law_eq_fromEnd (hE : E.Valid r) :
    E.P = E.fromEnd (E.P.map (Run.v (Fin.last s.J))) := by
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hG : ∀ i, IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1
  have _ := hG (Fin.last s.J)
  have hm : Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) := by
    unfold Run.v
    fun_prop
  have h := congrArg Measure.snd (hE.2.2.2.2.2.1.2.2.1 (Fin.last s.J))
  rw [Measure.snd_map_prodMk hm, Measure.snd_compProd] at h
  · exact Measure.map_id'.symm.trans h
  · exact measurable_id

private theorem norm_X_le (z : Run s true) (i : Fin (s.J+1)) (y : s.LevelSite true i) :
    ‖z.X hs i y‖ ≤ s.β ^ spinNu s.n 1 := by
  have hβ0 : 0 ≤ s.β := by
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
    linarith
  have hβ := Real.rpow_nonneg hβ0 (spinNu s.n 1)
  unfold Run.X
  rw [norm_smul, Real.norm_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ
    (CalScalarLong.norm_average_le 0 i _ y zero_le_one fun x => (norm_eq_of_mem_sphere _).le)

private theorem measurable_X (i : Fin (s.J+1)) (y : s.LevelSite true i) :
    Measurable fun z : Run s true => z.X hs i y := by
  unfold Cal.Run.X Cal.average Cal.Run.q
  fun_prop

/-- The `m`-th moment of an averaged spin under a supported run from the end. -/
private theorem integral_norm_pow_le (hE : E.Valid r)
    (ν : Measure (Level s true (Fin.last s.J))) [IsProbabilityMeasure ν]
    (hν : ν (levelSupport D r.t true (Fin.last s.J))ᶜ = 0) (i : Fin (s.J+1)) {m : ℕ}
    (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (m : ℝ≥0) (fun z x => z.X hs i x) c)
    (y : s.LevelSite true i) :
    ∫ z, ‖z.X hs i y‖ ^ m ∂E.fromEnd ν ≤ c ^ m := by
  have hG : ∀ i, IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1
  have _ := hG (Fin.last s.J)
  have hprob : IsProbabilityMeasure (E.fromEnd ν) := by
    unfold Cal.Reference.fromEnd Cal.Reference.restart
    infer_instance
  have hmeas := measurable_X (hs := hs) i y
  have hint : Integrable (fun z => ‖z.X hs i y‖ ^ m) (E.fromEnd ν) := by
    refine Integrable.of_bound (hmeas.norm.pow_const m).aestronglyMeasurable
      ((s.β ^ spinNu s.n 1) ^ m) (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_X_le z i y) m
  have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfib : ∀ᵐ V ∂ν, ∫⁻ z, ‖z.X hs i y‖ₑ ^ m ∂E.givenV (Fin.last s.J) V ≤
      ENNReal.ofReal c ^ m := by
    have hsupp : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true (Fin.last s.J) := ae_iff.mpr hν
    refine hsupp.mono fun V hV => ?_
    obtain ⟨hL, hle⟩ := hb V hV y
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := E.givenV (Fin.last s.J) V) hm0
      hmeas.aestronglyMeasurable
    simp only [NNReal.coe_natCast, ENNReal.rpow_natCast] at h
    rw [← h]
    exact pow_le_pow_left' ((ENNReal.le_ofReal_iff_toReal_le hL.eLpNorm_ne_top hc).mpr hle) m
  have hlin : ∫⁻ z, ‖z.X hs i y‖ₑ ^ m ∂E.fromEnd ν ≤ ENNReal.ofReal c ^ m := by
    unfold Cal.Reference.fromEnd Cal.Reference.restart
    rw [Measure.lintegral_bind (Kernel.aemeasurable _)
      (hmeas.enorm.pow_const m).aemeasurable]
    refine (lintegral_mono_ae hfib).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg hc m),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => by positivity),
    ENNReal.ofReal_pow hc]
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hlin
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem prod_le_mean_pow {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) (hu : ∀ t, 0 ≤ u t) :
    ∏ t, u t ≤ ∑ t, (m : ℝ)⁻¹ * u t ^ m := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun t => u t ^ m) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm'])
    fun t _ => pow_nonneg (hu t) m
  simpa only [Real.pow_rpow_inv_natCast (hu _) hm.ne'] using h

/-- Every product of `m` components of averaged spins of one level has mean at most `c ^ m`. -/
theorem abs_integral_prod_le (hE : E.Valid r)
    (ν : Measure (Level s true (Fin.last s.J))) [IsProbabilityMeasure ν]
    (hν : ν (levelSupport D r.t true (Fin.last s.J))ᶜ = 0) (i : Fin (s.J+1)) {m : ℕ}
    (hm : 0 < m) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (m : ℝ≥0) (fun z x => z.X hs i x) c)
    (y : Fin m → s.LevelSite true i) (k : Fin m → Fin s.n) :
    |∫ z, ∏ t, z.X hs i (y t) (k t) ∂E.fromEnd ν| ≤ c ^ m := by
  have hG : ∀ i, IsMarkovKernel (E.givenV i) := hE.2.2.2.1.2.2.2.2.2.2.1
  have _ := hG (Fin.last s.J)
  have hprob : IsProbabilityMeasure (E.fromEnd ν) := by
    unfold Cal.Reference.fromEnd Cal.Reference.restart
    infer_instance
  have hint : ∀ t, Integrable (fun z => (m : ℝ)⁻¹ * ‖z.X hs i (y t)‖ ^ m) (E.fromEnd ν) := by
    intro t
    refine (Integrable.of_bound ((measurable_X (hs := hs) i (y t)).norm.pow_const
      m).aestronglyMeasurable ((s.β ^ spinNu s.n 1) ^ m)
      (Filter.Eventually.of_forall fun z => ?_)).const_mul _
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_X_le z i (y t)) m
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum Finset.univ fun t _ => hint t)
    (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ?_)
      (prod_le_mean_pow hm _ fun t => norm_nonneg _)
    exact PiLp.norm_apply_le _ _
  · rw [integral_finsetSum _ fun t _ => hint t]
    refine (Finset.sum_le_sum (g := fun _ => (m : ℝ)⁻¹ * c ^ m) fun t _ => ?_).trans_eq ?_
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_pow_le hE ν hν i hm hc hb (y t))
        (by positivity)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

end SigmaModel.TiltDegreeDescent
