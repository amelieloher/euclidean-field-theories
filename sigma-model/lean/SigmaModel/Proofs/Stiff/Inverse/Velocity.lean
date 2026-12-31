module

public import SigmaModel.Proofs.Euclid.Pair.ResponseMoment

/-!
# ConditionalInverse: lifting response comparisons through the spin chart
P2:L2494, P2:L2514 and P2:L2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {X : Type} {E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- The chart differential and its inhomogeneous first variation at one site. -/
structure VelocityChart (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L G : ℝ≥0) where
  direct : E → F
  diff : E → E →L[ℝ] F
  direct_bound : ∀ z, ‖direct z‖ ≤ G
  direct_lipschitz : LipschitzWith G direct
  diff_bound : ∀ z, ‖diff z‖ ≤ L
  diff_lipschitz : LipschitzWith L diff

omit [NormedSpace ℝ F] in
private theorem lp_of_pointwise {μ : Measure X} [IsProbabilityMeasure μ] {p : ℝ≥0}
    (hp : 1 ≤ p) {f : X → F} (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, ‖f x‖ ≤ A) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A := by
  have hc : MemLp (fun _ : X => A) (p : ℝ≥0∞) μ := memLp_const _
  have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp))
  refine ⟨hc.of_le hf (.of_forall fun x => (h x).trans (le_abs_self _)), ?_⟩
  refine (lpNorm_mono_real hc h).trans_eq ?_
  rw [lpNorm_const hp' (NeZero.ne μ) A]
  simp [measureReal_def, Real.norm_eq_abs, abs_of_nonneg hA]

variable {μ : Measure X}
variable {L G : ℝ≥0} (Q : VelocityChart E F L G)

/-- The regular velocity moment from the block moment of the response. -/
theorem velocity_norm [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (z r : X → E) (hz : Measurable z) (hr : MemLp r (p : ℝ≥0∞) μ) :
    MemLp (fun x => Q.direct (z x) - Q.diff (z x) (r x)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun x => Q.direct (z x) - Q.diff (z x) (r x)) ≤
        G + L * euclidLp μ p r := by
  have hd : AEStronglyMeasurable (fun x => Q.direct (z x)) μ :=
    Q.direct_lipschitz.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hdiff : AEStronglyMeasurable (fun x => Q.diff (z x) (r x)) μ :=
    (continuous_fst.clm_apply continuous_snd :
      Continuous fun q : (E →L[ℝ] F) × E => q.1 q.2).comp_aestronglyMeasurable₂
      (Q.diff_lipschitz.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      hr.aestronglyMeasurable
  have hb := lp_of_pointwise hp hd (NNReal.coe_nonneg G) (fun x => Q.direct_bound (z x))
  let f := fun x => Q.diff (z x) (r x)
  let major := fun x => (L : ℝ) * ‖r x‖
  have hm : MemLp major (p : ℝ≥0∞) μ := hr.norm.const_smul (L : ℝ)
  have hle (x : X) : ‖f x‖ ≤ major x := ((Q.diff (z x)).le_opNorm (r x)).trans
    (mul_le_mul_of_nonneg_right (Q.diff_bound (z x)) (norm_nonneg _))
  have hf := hm.of_le hdiff (.of_forall fun x =>
    (hle x).trans (le_abs_self _))
  refine ⟨hb.1.sub hf, ?_⟩
  have hnorm : lpNorm major (p : ℝ≥0∞) μ = L * euclidLp μ p r := by
    change lpNorm ((L : ℝ) • (fun x => ‖r x‖)) (p : ℝ≥0∞) μ = _
    rw [lpNorm_const_smul, lpNorm_norm hr.aestronglyMeasurable,
      Real.nnnorm_of_nonneg (NNReal.coe_nonneg L)]
    rfl
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  refine (lpNorm_sub_le hb.1 hp').trans (add_le_add hb.2 ?_)
  exact (lpNorm_mono_real hm hle).trans_eq hnorm

/-- The same pointwise spin readout on both marginals gives one mixed Hölder term. -/
theorem velocity_difference {p : ℝ≥0} (hp : 1 ≤ p)
    (z z' r r' : X → E) (hz : Measurable z) (hz' : Measurable z')
    (hr : AEStronglyMeasurable r μ) (hr' : AEStronglyMeasurable r' μ)
    (hzz : MemLp (z' - z) (p : ℝ≥0∞) μ)
    (hrr : MemLp (r' - r) (p : ℝ≥0∞) μ)
    (hzz₂ : MemLp (z' - z) ((2*p : ℝ≥0) : ℝ≥0∞) μ)
    (hr₂ : MemLp r ((2*p : ℝ≥0) : ℝ≥0∞) μ) :
    let V := fun x => (Q.direct (z' x) - Q.diff (z' x) (r' x)) -
      (Q.direct (z x) - Q.diff (z x) (r x))
    MemLp V (p : ℝ≥0∞) μ ∧ euclidLp μ p V ≤
      G * euclidLp μ p (z' - z) + L * euclidLp μ p (r' - r) +
        L * (euclidLp μ (2*p) (z' - z) * euclidLp μ (2*p) r) := by
  let V := fun x => (Q.direct (z' x) - Q.diff (z' x) (r' x)) -
    (Q.direct (z x) - Q.diff (z x) (r x))
  have hsm (z₀ : X → E) (hz₀ : Measurable z₀) (r₀ : X → E)
      (hr₀ : AEStronglyMeasurable r₀ μ) :
      AEStronglyMeasurable (fun x => Q.direct (z₀ x) - Q.diff (z₀ x) (r₀ x)) μ :=
    (Q.direct_lipschitz.continuous.comp_aestronglyMeasurable hz₀.aestronglyMeasurable).sub
      ((continuous_fst.clm_apply continuous_snd :
          Continuous fun q : (E →L[ℝ] F) × E => q.1 q.2).comp_aestronglyMeasurable₂
        (Q.diff_lipschitz.continuous.comp_aestronglyMeasurable hz₀.aestronglyMeasurable) hr₀)
  have hV : AEStronglyMeasurable V μ := (hsm z' hz' r' hr').sub (hsm z hz r hr)
  let J : Fin 3 → X → ℝ := ![fun x => G * ‖(z' - z) x‖,
    fun x => L * ‖(r' - r) x‖, fun x => L * ‖(z' - z) x‖ * ‖r x‖]
  let C : Fin 3 → ℝ := ![G * euclidLp μ p (z' - z), L * euclidLp μ p (r' - r),
    L * (euclidLp μ (2*p) (z' - z) * euclidLp μ (2*p) r)]
  suffices hJ : ∀ i, MemLp (J i) (p : ℝ≥0∞) μ ∧ lpNorm (J i) (p : ℝ≥0∞) μ ≤ C i by
    have hn := EuclidPair.sum_majorant_lp hp hV J C hJ (fun x => by
      simp only [Fin.sum_univ_three, J, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      have he : V x = (Q.direct (z' x) - Q.direct (z x)) -
          (Q.diff (z' x) ((r' - r) x) + (Q.diff (z' x) - Q.diff (z x)) (r x)) := by
        simp only [V, Pi.sub_apply, map_sub, sub_apply]
        abel
      rw [he]
      have hd1 := Q.direct_lipschitz.dist_le_mul (z' x) (z x)
      have hd2 := Q.diff_lipschitz.dist_le_mul (z' x) (z x)
      simp only [dist_eq_norm] at hd1 hd2
      have hb := ((Q.diff (z' x)).le_opNorm ((r' - r) x)).trans
        (mul_le_mul_of_nonneg_right (Q.diff_bound _) (norm_nonneg _))
      have hc := ((Q.diff (z' x) - Q.diff (z x)).le_opNorm (r x)).trans
        (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
      have ha := (norm_sub_le _ _).trans
        (add_le_add hd1 ((norm_add_le _ _).trans (add_le_add hb hc)))
      exact ha.trans_eq (add_assoc _ _ _).symm)
    change MemLp V (p : ℝ≥0∞) μ ∧ _
    refine ⟨hn.1, hn.2.trans_eq ?_⟩
    rw [Fin.sum_univ_three]
    rfl
  intro i
  fin_cases i
  · refine ⟨hzz.norm.const_smul (G : ℝ), le_of_eq ?_⟩
    change lpNorm ((G : ℝ) • fun x => ‖(z' - z) x‖) (p : ℝ≥0∞) μ = _
    rw [lpNorm_const_smul, lpNorm_norm hzz.aestronglyMeasurable,
      Real.nnnorm_of_nonneg (NNReal.coe_nonneg G)]
    rfl
  · refine ⟨hrr.norm.const_smul (L : ℝ), le_of_eq ?_⟩
    change lpNorm ((L : ℝ) • fun x => ‖(r' - r) x‖) (p : ℝ≥0∞) μ = _
    rw [lpNorm_const_smul, lpNorm_norm hrr.aestronglyMeasurable,
      Real.nnnorm_of_nonneg (NNReal.coe_nonneg L)]
    rfl
  · exact EuclidPair.scaled_norm_mul_lp (zero_lt_one.trans_le hp) hzz₂ hr₂ (NNReal.coe_nonneg L)

end

end SigmaModel.ConditionalInverse
