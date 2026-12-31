module

public import SigmaModel.Proofs.FieldLimit.KineticScore.Kinetic
public import SigmaModel.Proofs.FieldLimit.KineticScore.Polynomial
public import SigmaModel.Proofs.Spin.Divergence.ActualScore
public import SigmaModel.Proofs.Field.Paths.NoiseMoments

/-! Fixed rotations and the vector score in L8036–L8049. -/

public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace SigmaModel.FieldKinetic

open Bg LocFreeMoment
noncomputable section

variable {G : Type} [Fintype G] {n : ℕ}

def coordinateGenerator (i j : Fin n) : Amb n →L[ℝ] Amb n :=
  (1/2 : ℝ) • spinGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem coordinateGenerator_skew (i j : Fin n) : SpinSkew (coordinateGenerator i j) := by
  intro u v
  simp only [coordinateGenerator, smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [spinGenerator_skew _ _ u v]
  ring

theorem coordinateGenerator_norm (i j : Fin n) : ‖coordinateGenerator i j‖ ≤ 1 := by
  rw [coordinateGenerator, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  have h := spinGenerator_norm (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  simp at h
  linarith

private theorem spin_sum_basis (v : Amb n) :
    ∑ i : Fin n, v i • EuclideanSpace.single i 1 = v := by
  ext j
  simp [Pi.single_apply]

theorem spinGenerator_expand (v u : Amb n) (j : Fin n) :
    spinGenerator v (EuclideanSpace.single j 1) u =
      ∑ i : Fin n, (2 * v i) • coordinateGenerator i j u := by
  have he := spin_sum_basis v
  conv_lhs => rw [← he]
  simp only [spinGenerator_apply, coordinateGenerator, smul_apply, smul_smul,
    sum_inner, real_inner_smul_left, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  module

open Classical in
theorem variable_rotation (F : (G → Amb n) → ℝ) (x : G) (q : Config G n) (j : Fin n) :
    rotDeriv x (spinGenerator (q x) (EuclideanSpace.single j 1)) F (ambientConfig q) =
      ∑ i : Fin n, (2 * (q x : Amb n) i) *
        rotDeriv x (coordinateGenerator i j) F (ambientConfig q) := by
  unfold rotDeriv
  have he : siteGenerator x (spinGenerator (q x) (EuclideanSpace.single j 1))
      (ambientConfig q) =
        ∑ i : Fin n, (2 * (q x : Amb n) i) •
          siteGenerator x (coordinateGenerator i j) (ambientConfig q) := by
    funext y
    simp only [siteGenerator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply, Finset.sum_apply, Pi.smul_apply, ambientConfig]
    by_cases hy : y = x
    · subst y
      simpa using spinGenerator_expand (q x : Amb n) (q x : Amb n) j
    · simp [hy]
  rw [he, map_sum]
  simp [map_smul, smul_eq_mul]

open Classical in
theorem fixed_rotation_measurable {F : (G → Amb n) → ℝ} (hF : ContDiff ℝ 1 F)
    (x : G) (R : Amb n →L[ℝ] Amb n) :
    StronglyMeasurable (fun q : Config G n => rotDeriv x R F (ambientConfig q)) :=
  ((hF.continuous_fderiv (by norm_num)).clm_apply (siteGenerator x R).continuous |>.comp
    (show Continuous (ambientConfig : Config G n → G → Amb n) from
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).stronglyMeasurable

open Classical in
theorem variable_rotation_lp {F : (G → Amb n) → ℝ} (hF : ContDiff ℝ 1 F) (x : G)
    (μ : Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p) {E : ℝ} (_hE : 0 ≤ E)
    (herror : ∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
      eLpNorm (fun q => rotDeriv x R F (ambientConfig q)) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E)
    (j : Fin n) :
    let f := fun q : Config G n => rotDeriv x
      (spinGenerator (q x) (EuclideanSpace.single j 1)) F (ambientConfig q)
    StronglyMeasurable f ∧ eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * n * E) := by
  intro f
  let g (i : Fin n) (q : Config G n) := (2 * (q x : Amb n) i) *
    rotDeriv x (coordinateGenerator i j) F (ambientConfig q)
  have he : f = ∑ i, g i := by
    funext q
    simpa only [f, g, Finset.sum_apply] using variable_rotation F x q j
  have hq (i : Fin n) : Continuous (fun q : Config G n => (q x : Amb n) i) := by fun_prop
  have hg (i : Fin n) : StronglyMeasurable (g i) :=
    ((hq i).stronglyMeasurable.const_mul 2).mul (fixed_rotation_measurable hF x _)
  rw [he]
  refine ⟨Finset.stronglyMeasurable_sum _ fun i _ => hg i, ?_⟩
  refine (eLpNorm_sum_le (by exact_mod_cast hp)).trans ?_
  have hgLp (i : Fin n) : eLpNorm (g i) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * E) := by
    have hh := herror (coordinateGenerator i j) (coordinateGenerator_skew i j)
      (coordinateGenerator_norm i j)
    have hval (q : Config G n) : ‖g i q‖ ≤
        ‖(2 : ℝ) * rotDeriv x (coordinateGenerator i j) F (ambientConfig q)‖ := by
      have hc : |(q x : Amb n) i| ≤ 1 := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (q x : Amb n) i)
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      nlinarith [mul_le_mul_of_nonneg_right hc
        (abs_nonneg (rotDeriv x (coordinateGenerator i j) F (ambientConfig q)))]
    refine (eLpNorm_mono_ae (hg i).aestronglyMeasurable (ae_of_all _ hval)).trans ?_
    change eLpNorm ((2 : ℝ) • fun q => rotDeriv x (coordinateGenerator i j) F (ambientConfig q))
      _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : 0 ≤ (2:ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    gcongr
  refine (Finset.sum_le_sum fun i _ => hgLp i).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Smooth extension of the finite quadratic kinetic action. -/
@[expose] def kineticAmbient [AddCommGroup G] (T : Periods G) (b σ : ℝ) (κ : Lattice → ℝ)
    (v : G → Amb n) : ℝ :=
  b / 2 * ∑ x : G, ∑ z ∈ spinActionSites σ,
    spinActionKernel σ κ z * inner ℝ (v x) (v (x + T.proj z))

theorem kineticAmbient_smooth [AddCommGroup G] (T : Periods G) (b σ : ℝ)
    (κ : Lattice → ℝ) : ContDiff ℝ (⊤ : ENat) (kineticAmbient (n := n) T b σ κ) := by
  unfold kineticAmbient
  apply contDiff_const.mul
  apply ContDiff.sum
  intro x _
  apply ContDiff.sum
  intro z _
  exact contDiff_const.mul
    ((by fun_prop : ContDiff ℝ (⊤ : ENat) (fun v : G → Amb n => v x)).inner ℝ (by fun_prop))

open Classical in
theorem kineticAmbient_derivative [AddCommGroup G] (T : Periods G)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {σ : ℝ} (hσ : 1 ≤ σ) (b : ℝ) (q : Config G n)
    (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) :
    rotDeriv x R (kineticAmbient T b σ κ) (ambientConfig q) =
      b * inner ℝ (R (q x)) (∑ z ∈ spinActionSites σ,
        spinActionKernel σ κ z • (q (x + T.proj z) : Amb n)) := by
  rw [← Tools.locWordDeriv_singleton_eq_rotDeriv x R hR
    ((kineticAmbient_smooth T b σ κ).differentiable (by simp)) q]
  exact LocScore.wordDeriv_singleton x R q _ (cut_energy_derivative T hκ hσ b q x R hR)

open Classical in
/-- The error vector from changing the smooth action, by its coordinate rotations. -/
theorem variable_rotation_vector_lp {F : (G → Amb n) → ℝ} (hF : ContDiff ℝ 1 F) (x : G)
    (μ : Measure (Config G n)) (p : ℝ≥0) (hp : 1 ≤ p) {E : ℝ} (hE : 0 ≤ E)
    (herror : ∀ R : Amb n →L[ℝ] Amb n, SpinSkew R → ‖R‖ ≤ 1 →
      eLpNorm (fun q => rotDeriv x R F (ambientConfig q)) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal E) :
    let f := fun q : Config G n => WithLp.toLp 2 fun j => rotDeriv x
      (spinGenerator (q x) (EuclideanSpace.single j 1)) F (ambientConfig q)
    StronglyMeasurable f ∧ eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * n^2 * E) := by
  intro f
  have hj := variable_rotation_lp hF x μ p hp hE herror
  have hm : StronglyMeasurable f := by
    apply Measurable.stronglyMeasurable
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact Measurable.of_eval fun j => (hj j).1.measurable
  refine ⟨hm, (FieldPaths.euclidean_eLpNorm_le_sum f hm.aestronglyMeasurable
    (by exact_mod_cast hp)).trans ?_⟩
  refine (Finset.sum_le_sum fun j _ => (hj j).2).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end
end SigmaModel.FieldKinetic
