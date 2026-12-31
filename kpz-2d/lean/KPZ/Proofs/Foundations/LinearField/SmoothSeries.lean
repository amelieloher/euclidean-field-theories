module

public import KPZ.Proofs.Foundations.LinearField.HeatSeries
import KPZ.Proofs.Foundations.Flow.Weak.LocalSeries
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Common.Cell

/-! Uniform derivative estimates for real parts of Fourier series. -/

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

private noncomputable def phase (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * Complex.I)

private theorem norm_phase (v : ℝ) : ‖phase v‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem contDiff_phase : ContDiff ℝ (⊤ : ℕ∞) phase := by
  have he : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
  exact (he.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem deriv_phase (v : ℝ) : HasDerivAt phase (Complex.I * phase v) v := by
  have hh : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he := (hh.mul_const Complex.I).cexp
  change HasDerivAt phase _ v at he
  simpa only [phase, one_mul, mul_one, mul_comm Complex.I] using he

private theorem iteratedDeriv_phase (j : ℕ) :
    iteratedDeriv j phase = fun v => Complex.I ^ j * phase v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((deriv_phase x).const_mul _).deriv, pow_succ, mul_assoc]

private theorem contDiff_character (k : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (character k) :=
  contDiff_phase.comp (innerSL ℝ k).contDiff

private theorem norm_iteratedCharacter (j : ℕ) (k x : Plane) :
    ‖iteratedFDeriv ℝ j (character k) x‖ ≤ ‖k‖ ^ j := by
  change ‖iteratedFDeriv ℝ j (phase ∘ innerSL ℝ k) x‖ ≤ _
  rw [(innerSL ℝ k).iteratedFDeriv_comp_right contDiff_phase x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_phase, norm_mul, norm_pow,
    Complex.norm_I, norm_phase, one_pow, mul_one, one_mul]
  have h : ‖innerSL ℝ k‖ ≤ ‖k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    exact abs_real_inner_le_norm k y
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private theorem contDiff_term (z : ℂ) (k : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (z * character k x).re) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_character k))

private theorem norm_iteratedTerm (j : ℕ) (z : ℂ) (k x : Plane) :
    ‖iteratedFDeriv ℝ j (fun y => (z * character k y).re) x‖ ≤ ‖z‖ * ‖k‖ ^ j := by
  have hL : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      simpa only [one_mul, Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm w
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y => z * character k y) :=
    contDiff_const.mul (contDiff_character k)
  have he := Complex.reCLM.norm_iteratedFDeriv_comp_left (f := fun y => z * character k y)
    (x := x) (n := j) hf.contDiffAt (by simp)
  refine he.trans ?_
  have hchar := (contDiff_character k).contDiffAt (x := x)
  change ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ j (z • character k) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hchar.of_le (by simp)), norm_smul]
  calc
    _ ≤ 1 * (‖z‖ * ‖k‖ ^ j) :=
      mul_le_mul hL (mul_le_mul_of_nonneg_left (norm_iteratedCharacter j k x) (norm_nonneg _))
        (by positivity) zero_le_one
    _ = _ := one_mul _

private theorem lattice_character_one (l : ℝ≥0∞) (hl : l.toReal ≠ 0)
    (m : Fin 2 → ℤ) {a : Plane} (ha : a ∈ lattice l) :
    character (angularFrequency l m) a = 1 := by
  obtain ⟨n, rfl⟩ := ha
  have he : ⟪angularFrequency l m,
      l.toReal • WithLp.toLp 2 (fun i => (n i : ℝ))⟫_ℝ =
      (2 * Real.pi) * ((∑ i, m i * n i : ℤ) : ℝ) := by
    simp only [angularFrequency, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [← mul_assoc, show l.toReal * (2 * Real.pi / l.toReal) = 2 * Real.pi by field_simp]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [character, he]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  rw [show (2 * (Real.pi : ℂ) * (↑(∑ i, m i * n i : ℤ) : ℂ)) * Complex.I =
    (↑(∑ i, m i * n i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- Absolute summability with all polynomial weights gives a smooth periodic series. -/
public theorem real_series_smooth {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (Z : (Fin 2 → ℤ) → ℂ) (hZ : ∀ j : ℕ, Summable (fun m =>
      (1 + ‖angularFrequency l m‖) ^ j * ‖Z m‖)) :
    let f := fun x => ∑' m, (Z m * character (angularFrequency l m) x).re
    ContDiff ℝ (⊤ : ℕ∞) f ∧ IsPeriodic l f ∧
      ∀ j x, ‖iteratedFDeriv ℝ j f x‖ ≤
        ∑' m, (1 + ‖angularFrequency l m‖) ^ j * ‖Z m‖ := by
  dsimp only
  let k := angularFrequency l
  let g (m : Fin 2 → ℤ) := fun x => (Z m * character (k m) x).re
  let w (j : ℕ) (m : Fin 2 → ℤ) := (1 + ‖k m‖) ^ j * ‖Z m‖
  have hb (j : ℕ) (m : Fin 2 → ℤ) (x : Plane) :
      ‖iteratedFDeriv ℝ j (g m) x‖ ≤ w j m := by
    refine (norm_iteratedTerm j (Z m) (k m) x).trans ?_
    rw [mul_comm ‖Z m‖]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (norm_nonneg _)
  have hs := flowMild_smooth_series isOpen_univ (convex_univ (𝕜 := ℝ))
    (fun m => contDiff_term (Z m) (k m)) hZ (fun j m x _ => hb j m x)
  refine ⟨contDiffOn_univ.mp hs, ?_, ?_⟩
  · intro a ha x
    apply tsum_congr
    intro m
    rw [character_add_right, lattice_character_one l (ENNReal.toReal_pos hl.ne' hlt.ne).ne' m ha,
      mul_one]
  · intro j x
    rw [flowMild_iterated_series isOpen_univ (convex_univ (𝕜 := ℝ))
      (fun m => contDiff_term (Z m) (k m)) hZ (fun j m x _ => hb j m x) j x (mem_univ x)]
    have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hb j m x) (hZ j)
    exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum (fun m => hb j m x) (hZ j))

/-- A continuous function is integrable on the bounded cell. -/
public theorem integrable_cell_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {f : Plane → E} (hf : Continuous f) :
    IntegrableOn f (cell l) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (KPZ.cell_subset_ball hl hlt)

/-- A sum of real Fourier terms has the mean given by its constant coefficient. -/
public theorem real_series_mean {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (Z : (Fin 2 → ℤ) → ℂ) (hZ : Summable (fun m => ‖Z m‖)) (hzero : Z 0 = 0) :
    cellMean l (fun x => ∑' m, (Z m * character (angularFrequency l m) x).re) = 0 := by
  let f (m : Fin 2 → ℤ) (x : Plane) := (Z m * character (angularFrequency l m) x).re
  have ha (m : Fin 2 → ℤ) : IntegrableOn (f m) (cell l) :=
    integrable_cell_continuous hl hlt (contDiff_term _ _).continuous
  have hb (m : Fin 2 → ℤ) : ∫ x in cell l, ‖f m x‖ ≤ (volume.restrict (cell l)).real univ * ‖Z m‖ := by
    have hc : IntegrableOn (fun _ : Plane => ‖Z m‖) (cell l) :=
      integrable_cell_continuous hl hlt continuous_const
    refine (integral_mono (ha m).norm hc (fun x => ?_)).trans_eq ?_
    · change |(Z m * character (angularFrequency l m) x).re| ≤ _
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_character, mul_one])
    · rw [integral_const, smul_eq_mul]
  have hs : Summable (fun m => ∫ x in cell l, ‖f m x‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb (hZ.mul_left _)
  have hz (m : Fin 2 → ℤ) : ∫ x in cell l, f m x = 0 := by
    have hi := integrable_cell_continuous hl hlt
      (continuous_const.mul (continuous_character (angularFrequency l m)))
        (E := ℂ) (f := fun x => Z m * character (angularFrequency l m) x)
    change (∫ x in cell l, Complex.reCLM (Z m * character (angularFrequency l m) x)) = _
    rw [Complex.reCLM.integral_comp_comm hi, integral_const_mul, integral_character hl hlt]
    by_cases hm : m = 0
    · simp [hm, hzero]
    · simp [hm]
  change ((l.toReal ^ 2)⁻¹ * ∫ x in cell l, ∑' m, f m x) = _
  rw [← integral_tsum_of_summable_integral_norm ha hs]
  simp only [hz, tsum_zero, mul_zero]

end KPZ.Foundations.LinearField
