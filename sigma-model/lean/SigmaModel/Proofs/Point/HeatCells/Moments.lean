module

public import SigmaModel.Proofs.Point.HeatCells.Graph
public import SigmaModel.Proofs.Bg.Oper.Kernels.Operator
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds
public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! Tensor moment estimates and homogeneous extension for L7682–L7704. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- A second-moment bound gives an integral bound, for real or vector-valued functions. -/
theorem integral_sq_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} {A : ℝ} (hA : 0 ≤ A)
    (_hf : AEStronglyMeasurable f μ) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) :
    (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ A ^ 2 := by
  have hm : MemLp f 2 μ := by
    rw [memLp_iff]
    exact h.trans_lt ENNReal.ofReal_lt_top
  rw [← Bg.KernelProof.norm_sq_L2 hm]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hA)

/-- Obtain the integrated squared length error from the length moment in L7694. -/
theorem integral_length_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E} {A : ℝ} (hA : 0 ≤ A)
    (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm (fun q => ‖f q‖ - 1) 2 μ ≤ ENNReal.ofReal A) :
    |(∫ q, ‖f q‖ ^ 2 ∂μ) - 1| ≤ 2 * A + A ^ 2 := by
  let e := fun q => ‖f q‖ - 1
  have he : AEStronglyMeasurable e μ := hf.norm.sub aestronglyMeasurable_const
  have hm : MemLp e 2 μ := by
    rw [memLp_iff]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have h1 : MemLp e 1 μ := hm.mono_exponent (by norm_num)
  have he1 : eLpNorm e 1 μ ≤ ENNReal.ofReal A :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans h
  have hlin : |∫ q, e q ∂μ| ≤ A := by
    refine (norm_integral_le_integral_norm e).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm he] at he1
    rw [← ENNReal.ofReal_le_ofReal_iff hA,
      ofReal_integral_eq_lintegral_ofReal ((memLp_one_iff_integrable.mp h1).norm)
        (ae_of_all _ fun q => norm_nonneg (e q))]
    simpa only [ofReal_norm] using he1
  have hs := integral_sq_le hA he h
  have hi := (memLp_two_iff_integrable_sq_norm he).mp hm
  simp only [Real.norm_eq_abs, sq_abs] at hs hi
  have heq : (fun q => ‖f q‖ ^ 2) = fun q =>
      (1 : ℝ) + 2 * e q + e q ^ 2 := by
    funext q
    dsimp [e]
    ring
  have hi1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hi2 : Integrable (fun q => (2 : ℝ) * e q) μ :=
    (memLp_one_iff_integrable.mp h1).const_mul _
  have hsum := integral_add (hi1.add hi2) hi
  simp only [Pi.add_apply] at hsum
  rw [heq, hsum, integral_add hi1 hi2, integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
  have hnon := integral_nonneg (μ := μ) (fun q => sq_nonneg (e q))
  apply abs_le.mpr
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlin
  constructor <;> linarith

/-- The harmonic has the homogeneous smooth extension used in L7680.
Its derivative and Lipschitz constant on the unit ball are independent of the cell. -/
theorem harmonic_extension (n l : ℕ) (hn : 2 ≤ n) :
    ∃ (H : Amb n → Tensor n l) (K : ℝ), 0 < K ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) H ∧ (∀ e : Sph n, H e = harmonic l e) ∧
      (∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ H z‖ ≤ K) ∧
      (∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖H z - H w‖ ≤ K * ‖z - w‖) := by
  obtain ⟨P, c, hp⟩ := Bg.Harmonics.proof n l hn
  let H := Bg.spinHarmonic P c
  have hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H :=
    (Bg.Harmonics.harmonic_smooth P c).of_le le_top
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by simp)
  have hcomp : IsCompact (Metric.closedBall (0 : Amb n) 1) := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hcomp.bddAbove_image
    (hH1.continuous_fderiv (by simp)).norm.continuousOn
  let K := max 1 A
  have hbound (z : Amb n) (hz : ‖z‖ ≤ 1) : ‖fderiv ℝ H z‖ ≤ K :=
    (hA ⟨z, by simpa [Metric.mem_closedBall] using hz, rfl⟩).trans (le_max_right _ _)
  refine ⟨H, K, zero_lt_one.trans_le (le_max_left _ _), hH,
    (fun e => (Bg.HarmonicDefs.proof n l P c hp).2 e), hbound, ?_⟩
  intro z w hz hw
  exact (convex_closedBall (0 : Amb n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hH1.differentiable (by simp) v)
    (fun v hv => hbound v (by simpa [Metric.mem_closedBall] using hv))
    (by simpa [Metric.mem_closedBall] using hw) (by simpa [Metric.mem_closedBall] using hz)

/-- A normalized harmonic average, expressed in lifted cell coordinates. -/
@[expose] def cellAverage {ell n : ℕ} (l : ℕ) (S : ℝ)
    (q : Config (MobOffset ell) n) : Tensor n l :=
  (((ell : ℝ) ^ 2 * S)⁻¹ : ℝ) • ∑ d, harmonic l (q d : Amb n)

theorem cellAverage_eq {R ell n : ℕ} (o : Site R R) (hell : ell ≤ R)
    (l : ℕ) (S : ℝ) (q : Config (Site R R) n) :
    cellAverage l S (mobCellSpins (s := ell) o q) =
      (((square o ell).card : ℝ) * S)⁻¹ • ∑ x ∈ square o ell, harmonic l (q x : Amb n) := by
  classical
  unfold cellAverage
  rw [CostTuples.square_card o hell, Nat.cast_pow]
  congr 1
  calc
    _ = ∑ x : square o ell, harmonic l (q x : Amb n) :=
      Equiv.sum_comp (CostTuples.squareEquiv o hell) (fun x => harmonic l (q x : Amb n))
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (square o ell) (fun x => harmonic l (q x : Amb n))

theorem continuous_cellAverage {ell n : ℕ} (hn : 2 ≤ n) (l : ℕ) (S : ℝ) :
    Continuous (cellAverage (ell := ell) (n := n) l S) := by
  obtain ⟨H, _, _, hH, he, _, _⟩ := harmonic_extension n l hn
  have h : cellAverage (ell := ell) l S =
      fun q : Config (MobOffset ell) n =>
        (((ell : ℝ) ^ 2 * S)⁻¹ : ℝ) • ∑ d, H (q d : Amb n) := by
    funext q
    simp [cellAverage, he]
  rw [h]
  exact (continuous_finsetSum _ fun d _ =>
    hH.continuous.comp (continuous_subtype_val.comp (continuous_apply d))).const_smul
      (((ell : ℝ) ^ 2 * S)⁻¹ : ℝ)

/-- The sum of component L² norms equals the integral of the Euclidean squared norm. -/
theorem tensor_l2 {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    (F : Ω → EuclideanSpace ℝ I) (u : I → Lp ℂ 2 μ)
    (hu : ∀ i, u i =ᵐ[μ] (fun q => (F q i : ℂ))) :
    (∑ i, ‖u i‖ ^ 2) = ∫ q, ‖F q‖ ^ 2 ∂μ := by
  simp_rw [PointDual.lp_norm_sq_eq_integral _ (hu _), Complex.norm_real,
    EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum]
  intro i _
  have hm := (Lp.memLp (u i)).ae_eq (hu i)
  simpa only [Complex.norm_real] using
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem cellAverage_l2_rep {R ell n : ℕ} [NeZero R] (o : Site R R) (hell : ell ≤ R)
    (β : ℝ) (l : ℕ) (S : ℝ) (i : Fin l → Fin n) :
    (((((square o ell).card : ℝ) * S)⁻¹ : ℝ) •
      ∑ x ∈ square o ell, harmonicL2 (torusLaw β R R n) l x i :
        FunL2 (torusLaw β R R n)) =ᵐ[torusLaw β R R n]
      fun q => (cellAverage l S (mobCellSpins (s := ell) o q) i : ℂ) := by
  classical
  let μ := torusLaw β R R n
  have hs (T : Finset (Site R R)) :
      (∑ x ∈ T, harmonicL2 μ l x i : FunL2 μ) =ᵐ[μ]
        (fun q => ∑ x ∈ T, (harmonic l (q x : Amb n) i : ℂ)) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero _ _ _
    | @insert x T hx ih =>
      rw [Finset.sum_insert hx]
      filter_upwards [Lp.coeFn_add (harmonicL2 μ l x i)
        (∑ v ∈ T, harmonicL2 μ l v i), (memLp_harmonic μ l x i).coeFn_toLp, ih]
        with q hadd hq hT
      change harmonicL2 μ l x i q = _ at hq
      simpa only [Finset.sum_insert hx, hq, hT, Pi.add_apply] using hadd
  filter_upwards [Lp.coeFn_smul ((((square o ell).card : ℝ) * S)⁻¹ : ℝ)
    (∑ x ∈ square o ell, harmonicL2 μ l x i), hs (square o ell)] with q hq hs'
  rw [cellAverage_eq o hell]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sum]
  simpa only [Pi.smul_apply, hs', Complex.real_smul] using hq

end

end SigmaModel.PointHeatCells

