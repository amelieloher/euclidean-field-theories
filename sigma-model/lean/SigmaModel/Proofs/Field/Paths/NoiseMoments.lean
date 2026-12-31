module

public import SigmaModel.Proofs.Bg.Paths.Noise.NoiseOfCharFun
public import SigmaModel.Defs.Dynamics
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
Gaussian bounds for the limit noise in `FieldLimitMoments` (L499–L504, L8266).
The direction argument uses `Proofs/Field/Laws/LimitLaw.lean` from this repository.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldPaths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}

omit [IsProbabilityMeasure P] in
private theorem scalar_gaussian_norm {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hm : ∫ o, X o ∂P = 0) (v : ℝ) (hv : 0 ≤ v)
    (hvar : Var[X; P] = v ^ 2) (p : ℝ≥0∞) :
    eLpNorm X p P = ENNReal.ofReal v * eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  have hs : (v ^ 2).toNNReal = ⟨v ^ 2, sq_nonneg v⟩ := by
    ext
    exact Real.coe_toNNReal _ (sq_nonneg v)
  change eLpNorm (id ∘ X) p P = _
  rw [← eLpNorm_map_measure (g := id) continuous_id.aestronglyMeasurable hX.aemeasurable,
    hX.map_eq_gaussianReal, hm, hvar, hs]
  have he : (gaussianReal 0 1).map (fun x => v * x) =
      gaussianReal 0 ⟨v ^ 2, sq_nonneg v⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  rw [← he, eLpNorm_map_measure continuous_id.aestronglyMeasurable (by fun_prop)]
  change eLpNorm (v • (id : ℝ → ℝ)) p _ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hv]


private theorem coordinate_noise_norm (hd : IsLimitData P E W)
    {a : ℝ × E2 → ℝ} (ha : MemLp a 2 volume) (i : Fin n) (p : ℝ≥0∞) :
    eLpNorm (fun o => W a o i) p P =
      eLpNorm a 2 volume * eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  obtain ⟨hg, -, hm, hcov, -, -⟩ :=
    Bg.NoiseOfCharFun.proof P n E W hd.measurable_dir hd.measurable_noise hd.charFun
  let test : {a : ℝ × E2 → ℝ // MemLp a 2 volume} := ⟨a, ha⟩
  let v : Amb n := EuclideanSpace.single i 1
  let X : Ω → ℝ := fun o => inner ℝ v (W a o)
  have hX : HasGaussianLaw X P :=
    (hg.hasGaussianLaw_eval test).map_fun ((innerSL ℝ) v)
  have he (o : Ω) : X o = W a o i := by simp [X, v, EuclideanSpace.inner_single_left]
  have hmean : ∫ o, X o ∂P = 0 := by
    change ∫ o, (innerSL ℝ v) (W a o) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ ((hm test).1.integrable (by norm_num))]
    rw [(hm test).2, map_zero]
  have hv : Var[X; P] = ∫ z, a z ^ 2 := by
    rw [variance_of_integral_eq_zero hX.aemeasurable hmean]
    have h := hcov test test v v
    simp only [test, ← sq] at h
    rw [show inner ℝ v v = 1 by simp [v]] at h
    simpa only [one_mul] using h
  have hL : eLpNorm a 2 volume = ENNReal.ofReal (Real.sqrt (∫ z, a z ^ 2)) := by
    rw [ha.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  rw [show (fun o => W a o i) = X from funext fun o => (he o).symm, hL]
  refine scalar_gaussian_norm hX hmean _ (Real.sqrt_nonneg _) ?_ p
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact hv


omit [IsProbabilityMeasure P] in
/-- A bound by the sum of the coordinate norms, also for finite families of tests. -/
theorem euclidean_eLpNorm_le_sum {ι : Type*} [Fintype ι]
    (X : Ω → EuclideanSpace ℝ ι) (hX : AEStronglyMeasurable X P)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm X p P ≤ ∑ i, eLpNorm (fun o => X o i) p P := by
  calc
    _ ≤ eLpNorm (∑ i, fun o => ‖X o i‖) p P := by
      apply eLpNorm_mono_ae_real hX
      refine ae_of_all _ fun o => ?_
      simp only [Finset.sum_apply, EuclideanSpace.norm_eq]
      apply (Real.sqrt_le_iff).2
      exact ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
    _ ≤ _ := by
      refine (eLpNorm_sum_le (μ := P) (s := Finset.univ) (f := fun i o => ‖X o i‖) hp).trans_eq ?_
      exact Finset.sum_congr rfl fun i _ =>
        eLpNorm_norm (f := fun o => X o i) ((EuclideanSpace.proj i).continuous.measurable
          |>.comp_aemeasurable hX.aemeasurable |>.aestronglyMeasurable)

omit [IsProbabilityMeasure P] in
private theorem norm_dir (hd : IsLimitData P E W) : ∀ᵐ o ∂P, ‖E o‖ = 1 := by
  have hs : MeasurableSet {z : Amb n | ‖z‖ = 1} :=
    measurableSet_eq_fun measurable_norm measurable_const
  have h : ∀ᵐ z ∂(P.map E), ‖z‖ = 1 := by
    rw [hd.uniform, ae_map_iff measurable_subtype_coe.aemeasurable hs]
    exact ae_of_all _ fun x => by simp
  exact (ae_map_iff hd.measurable_dir.aemeasurable hs).mp h

/-- White noise after multiplication by the direction-dependent projection and by `√2`. -/
@[expose] noncomputable def projectedNoise (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (a : ℝ × E2 → ℝ) (o : Ω) : Amb n :=
  √2 • (W a o - inner ℝ (E o) (W a o) • E o)

omit [IsProbabilityMeasure P] in
theorem measurable_projectedNoise (hd : IsLimitData P E W)
    {a : ℝ × E2 → ℝ} (ha : MemLp a 2 volume) : Measurable (projectedNoise E W a) := by
  unfold projectedNoise
  have hW := hd.measurable_noise a ha
  have hI : Measurable (fun o => inner ℝ (E o) (W a o)) := hd.measurable_dir.inner hW
  exact (measurable_const (a := (√2 : ℝ))).smul (hW.sub (hI.smul hd.measurable_dir))

theorem projectedNoise_moments (n : ℕ) (p : ℝ≥0) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
          ∀ a, MemLp a 2 volume →
            eLpNorm (projectedNoise E W a) p P ≤ ENNReal.ofReal K * eLpNorm a 2 volume := by
  let G := eLpNorm (id : ℝ → ℝ) (p : ℝ≥0∞) (gaussianReal 0 1)
  let K := 2 * √2 * (n : ℝ) * G.toReal
  have hG : G ≠ ∞ := (memLp_id_gaussianReal p).eLpNorm_ne_top
  refine ⟨K + 1, by dsimp [K]; positivity, ?_⟩
  intro Ω _ P _ E W hd a ha
  have hn := euclidean_eLpNorm_le_sum (P := P) (W a) (hd.measurable_noise a ha).aestronglyMeasurable
    (p := (p : ℝ≥0∞)) (by exact_mod_cast hp)
  simp only [coordinate_noise_norm hd ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hn
  calc
    _ ≤ ENNReal.ofReal (2 * √2) * eLpNorm (W a) p P := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (measurable_projectedNoise hd ha).aestronglyMeasurable
      filter_upwards [norm_dir hd] with o ho
      rw [projectedNoise, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hx := norm_sub_le (W a o) (inner ℝ (E o) (W a o) • E o)
      rw [norm_smul, Real.norm_eq_abs, ho, mul_one] at hx
      have hi := abs_real_inner_le_norm (E o) (W a o)
      rw [ho, one_mul] at hi
      nlinarith only [mul_le_mul_of_nonneg_left (hx.trans (add_le_add_right hi _))
        (Real.sqrt_nonneg 2)]
    _ ≤ ENNReal.ofReal K * eLpNorm a 2 volume := by
      refine (mul_le_mul' le_rfl hn).trans_eq ?_
      have hGn : ENNReal.ofReal G.toReal = G := ENNReal.ofReal_toReal hG
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * √2 * (n : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * √2), ENNReal.ofReal_natCast, hGn]
      dsimp only [G]
      ac_rfl
    _ ≤ _ := by gcongr; linarith

theorem projectedNoise_sub (hd : IsLimitData P E W)
    {a b : ℝ × E2 → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    projectedNoise E W (a - b) =ᵐ[P]
      fun o => projectedNoise E W a o - projectedNoise E W b o := by
  obtain ⟨-, -, -, -, hlin, -⟩ :=
    Bg.NoiseOfCharFun.proof P n E W hd.measurable_dir hd.measurable_noise hd.charFun
  have hw : W (a - b) =ᵐ[P] fun o => W a o - W b o := by
    change W (fun z => a z - b z) =ᵐ[P] _
    simpa only [Pi.sub_apply, neg_one_mul, sub_eq_add_neg, neg_one_smul] using
      hlin ⟨a, ha⟩ ⟨b, hb⟩ (-1)
  filter_upwards [hw] with o ho
  simp only [projectedNoise, ho, inner_sub_right, sub_smul, smul_sub]
  abel

end SigmaModel.FieldPaths
