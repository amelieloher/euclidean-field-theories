module

public import SigmaModel.Statements.Cal.ScalarSteps
public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import SigmaModel.Proofs.Spin.Accumulation.Weights
public import SigmaModel.Proofs.Cal.ScalarMoments.Common

/-!
# `CalTailFinish`: from the calibrated relative tail to the conditional mean, P2:L5109

The relative error is multiplied by the positive scalar `d`, which costs at most `(1+A) b^ν`.
Under the law of the run from the end, the mean of the error given the field at the finer index
is read from the pointwise kernel there, and it is the difference of the conditional mean of the
block spin and the scaled average. So by conditional Jensen the replacement costs at most two.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal CalScalarMoments

namespace CalTailFinish

/-- The mean of a function given the values of a Markov kernel contracts its `Lp` norm. -/
theorem eLpNorm_integral_kernel_le {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure X) (κ : Kernel X Y)
    [IsMarkovKernel κ] {p : ℝ≥0} (hp : 1 ≤ p) (f : Y → E)
    (hf : MemLp f (p : ℝ≥0∞) (μ.bind κ)) :
    MemLp (fun x => ∫ y, f y ∂κ x) (p : ℝ≥0∞) μ ∧
      eLpNorm (fun x => ∫ y, f y ∂κ x) (p : ℝ≥0∞) μ ≤ eLpNorm f (p : ℝ≥0∞) (μ.bind κ) := by
  have h := Bg.LpTools.proof.2.2.2.2.1 X Y E μ κ (p : ℝ) f (by exact_mod_cast hp)
    (by rwa [ENNReal.ofReal_coe_nnreal])
  rw [ENNReal.ofReal_coe_nnreal] at h
  obtain ⟨-, hmem, hle⟩ := h
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm] at hle
  exact (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top hf.eLpNorm_ne_top).mp hle

/-- The relative error multiplied by the scalar, and the conditional mean in place of the scaled
average: the error against the conditional mean is at most twice the scaled error. -/
theorem error_le {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) {p : ℝ≥0} (hp : 1 ≤ p)
    (ν : Measure (Level s true (Fin.last s.J)))
    (hν : Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)))
    (i j : Fin (s.J+1)) (d : ℝ) (y : s.LevelSite true j)
    (hZ : MemLp (fun z : Run s true => z.X hs j y -
      d • average s hs true i j (fun x => (z.v i x : Amb s.n)) y) (p : ℝ≥0∞) (E.fromEnd ν)) :
    MemLp (fun z : Run s true => z.X hs j y - E.meanX i j (z.v i) y) (p : ℝ≥0∞)
        (E.fromEnd ν) ∧
      eLpNorm (fun z : Run s true => z.X hs j y - E.meanX i j (z.v i) y) (p : ℝ≥0∞)
        (E.fromEnd ν) ≤
      2 * eLpNorm (fun z : Run s true => z.X hs j y -
        d • average s hs true i j (fun x => (z.v i x : Amb s.n)) y) (p : ℝ≥0∞) (E.fromEnd ν) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have := CalScalarLong.isMarkov_givenV hE i
  have := hν.1
  set μ := E.fromEnd ν with hμ
  have : IsProbabilityMeasure μ := isProbability_restart hE (Fin.last s.J) ν
  set lam := μ.map (Run.v i) with hlam
  have hsupp : Cal.Supported lam (levelSupport D r.t true i) :=
    supported_level hE i (Fin.last s.J) (Fin.le_last i) ν hν
  have := hsupp.1
  have hv := CalScalarLong.measurable_level (s := s) i
  set a : Level s true i → Amb s.n :=
    fun V => d • average s hs true i j (fun x => (V x : Amb s.n)) y with ha
  have hacont : Continuous a := by
    have h : Continuous fun (V : Level s true i) (x : s.LevelSite true i) => (V x : Amb s.n) := by
      unfold Level
      fun_prop
    exact ((continuous_average (hs := hs) i j y).comp h).const_smul d
  set Z : Run s true → Amb s.n := fun z => z.X hs j y - a (z.v i) with hZdef
  have hZm : StronglyMeasurable Z :=
    (measurable_X j y).stronglyMeasurable.sub (hacont.stronglyMeasurable.comp_measurable hv)
  set G : Level s true i → Amb s.n := fun V => ∫ z, Z z ∂E.givenV i V with hG
  have hGm : StronglyMeasurable G := hZm.integral_kernel
  -- the norm of `Z` is the same in the run restarted at `i`
  have hZlam : eLpNorm Z (p : ℝ≥0∞) (lam.bind (E.givenV i)) = eLpNorm Z (p : ℝ≥0∞) μ := by
    let f : Prefix s true i → Amb s.n := fun q =>
      s.β ^ spinNu s.n 1 • average s hs true 0 j (fun x => (q.1 x : Amb s.n)) y -
        a (q.2 ⟨i, le_rfl⟩)
    have hf : StronglyMeasurable f := by
      have h1 : Continuous fun q : Prefix s true i => q.2 ⟨i, le_rfl⟩ :=
        (continuous_apply (A := fun k : {k : Fin (s.J+1) // k ≤ i} => Level s true k.val)
          ⟨i, le_rfl⟩).comp continuous_snd
      exact (((continuous_micro (hs := hs) j y).comp continuous_fst).sub
        (hacont.comp h1)).stronglyMeasurable
    exact (eLpNorm_restart hE i (Fin.last s.J) (Fin.le_last i) ν hν f hf p).symm
  have hZμ : MemLp Z (p : ℝ≥0∞) μ := hZ
  have hZbind : MemLp Z (p : ℝ≥0∞) (lam.bind (E.givenV i)) := by
    rw [memLp_iff, hZlam]
    exact hZμ.eLpNorm_lt_top
  obtain ⟨hGlp, hGle⟩ := eLpNorm_integral_kernel_le lam (E.givenV i) hp Z hZbind
  rw [hZlam] at hGle
  have hGv : MemLp (fun z => G (z.v i)) (p : ℝ≥0∞) μ :=
    (memLp_map_measure_iff hGm.aestronglyMeasurable hv.aemeasurable).mp hGlp
  have hGvle : eLpNorm (fun z => G (z.v i)) (p : ℝ≥0∞) μ ≤ eLpNorm Z (p : ℝ≥0∞) μ := by
    refine le_trans (le_of_eq ?_) hGle
    exact (eLpNorm_map_measure hGm.aestronglyMeasurable hv.aemeasurable).symm
  -- on the support `G` is the conditional mean minus the scaled average
  have hmean : ∀ V ∈ levelSupport D r.t true i, G V = E.meanX i j V y - a V := by
    intro V hV
    have hfix := CalScalarLong.given_level hE i hV
    have hXint : Integrable (fun z : Run s true => z.X hs j y) (E.givenV i V) :=
      Integrable.of_bound (measurable_X j y).aestronglyMeasurable (s.β ^ spinNu s.n 1)
        (Filter.Eventually.of_forall fun z => norm_X_le z j y)
    have h : G V = ∫ z, (z.X hs j y - a V) ∂E.givenV i V := by
      refine integral_congr_ae (hfix.mono fun z hz => ?_)
      simp only [hZdef, hz]
    rw [h, integral_sub hXint (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  have hae : (fun z : Run s true => z.X hs j y - E.meanX i j (z.v i) y) =ᵐ[μ]
      Z - fun z => G (z.v i) := by
    have h : ∀ᵐ z ∂μ, z.v i ∈ levelSupport D r.t true i :=
      ae_of_ae_map hv.aemeasurable
        (ae_iff.mpr hsupp.2 : ∀ᵐ V ∂lam, V ∈ levelSupport D r.t true i)
    refine h.mono fun z hz => ?_
    rw [Pi.sub_apply, hmean _ hz]
    exact (sub_sub_sub_cancel_right _ _ (a (z.v i))).symm
  refine ⟨(memLp_congr_ae hae).mpr (hZμ.sub hGv), ?_⟩
  rw [eLpNorm_congr_ae hae, two_mul]
  exact (eLpNorm_sub_le hp1).trans (add_le_add le_rfl hGvle)

end CalTailFinish

open CalTailFinish in
/-- A calibrated relative tail gives the error of the true conditional mean, P2:L5109. -/
theorem CalTailFinish.proof : CalTailFinish.Stmt := by
  intro r s hs D E hE p hp M A C _ hA hC ν hν i j _ hb d hd hdA h y
  set b := D.b i.val with hbdef
  have hb0 : 0 < b := one_pos.trans_le hb
  obtain ⟨hmem, hnorm⟩ := h y
  set W : Run s true → Amb s.n := fun v => d⁻¹ • v.X hs j y -
    average s hs true i j (fun x => (v.v i x : Amb s.n)) y
  have hZW : (fun z : Run s true => z.X hs j y -
      d • average s hs true i j (fun x => (z.v i x : Amb s.n)) y) = d • W := by
    funext z
    simp only [W, Pi.smul_apply, smul_sub, smul_inv_smul₀ hd.ne']
  have hZ : MemLp (fun z : Run s true => z.X hs j y -
      d • average s hs true i j (fun x => (z.v i x : Amb s.n)) y) (p : ℝ≥0∞) (E.fromEnd ν) := by
    rw [hZW]
    exact hmem.const_smul d
  obtain ⟨hT, hTle⟩ := error_le hE hp ν hν i j d y hZ
  refine ⟨hT, ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hZ.eLpNorm_ne_top) hTle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, hZW, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_enorm, Real.norm_of_nonneg hd.le] at h1
  unfold euclidLp at hnorm ⊢
  have hν1 := (SpinAccumulation.nu_range hs.1).2
  have hbν : 0 < b ^ spinNu s.n 1 := Real.rpow_pos_of_pos hb0 _
  have hnoise : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hdle : d ≤ (1 + A) * b ^ spinNu s.n 1 := by
    have h2 : d / b ^ spinNu s.n 1 ≤ 1 + A := by
      have h3 := (le_abs_self _).trans (hdA.trans (mul_le_of_le_one_right hA hnoise))
      linarith
    exact (div_le_iff₀ hbν).mp h2
  have hpow : b ^ spinNu s.n 1 * b ^ (-M - 2) ≤ b ^ (-M) := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hC' : 0 ≤ C * b ^ (-M - 2) := mul_nonneg hC (Real.rpow_nonneg hb0.le _)
  calc _ ≤ 2 * (d * (eLpNorm W (p : ℝ≥0∞) (E.fromEnd ν)).toReal) := h1
    _ ≤ 2 * (((1 + A) * b ^ spinNu s.n 1) * (C * b ^ (-M - 2))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hdle hnorm ENNReal.toReal_nonneg ?_)
        zero_le_two
      exact mul_nonneg (by linarith) hbν.le
    _ = 2 * (1 + A) * C * (b ^ spinNu s.n 1 * b ^ (-M - 2)) := by ring
    _ ≤ 2 * (1 + A) * C * b ^ (-M) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) hC)

end SigmaModel
