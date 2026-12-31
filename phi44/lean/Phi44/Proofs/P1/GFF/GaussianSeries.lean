module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Moments.Variance

/-! Gaussian series in a real Hilbert space, with scalar laws and a second moment bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal NNReal RealInnerProductSpace

namespace Phi44.Proofs.GFF

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The squared `L²` norm of an element of `Lp E 2 P` is the integral of the squared norm. -/
private theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Lp E 2 P) : ‖F‖ ^ 2 = ∫ ω, ‖F ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp

/-- On a probability space the `L¹` norm is at most the `L²` norm. -/
private theorem integral_abs_le_norm (Y : Lp ℝ 2 P) : ∫ ω, |Y ω| ∂P ≤ ‖Y‖ := by
  have hY : MemLp Y 2 P := Lp.memLp Y
  have h1 : MemLp (fun ω => |Y ω|) 2 P := hY.abs
  have h2 := variance_nonneg (fun ω => |Y ω|) P
  rw [variance_eq_sub h1] at h2
  have h3 : P[(fun ω => |Y ω|) ^ 2] = ‖Y‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    simp [sq_abs]
  rw [h3] at h2
  have h4 : (∫ ω, |Y ω| ∂P) ^ 2 ≤ ‖Y‖ ^ 2 := by linarith
  exact le_of_sq_le_sq h4 (norm_nonneg _)

omit [IsProbabilityMeasure P] in
/-- The characteristic function of the law of an `L²` variable. -/
theorem charFun_map_Lp (W : Lp ℝ 2 P) (t : ℝ) :
    charFun (P.map W) t = ∫ ω, exp (↑(t * W ω) * I) ∂P := by
  have hW : AEMeasurable W P := (Lp.aestronglyMeasurable W).aemeasurable
  rw [charFun_apply_real, integral_map hW (by fun_prop)]
  simp

/-- The map `x ↦ e^{ix}` is `1`-Lipschitz from `ℝ` to `ℂ`. -/
private theorem norm_exp_mul_I_sub_le (x y : ℝ) : ‖exp (↑x * I) - exp (↑y * I)‖ ≤ |x - y| := by
  have h : exp (↑x * I) - exp (↑y * I) = exp (↑y * I) * (exp (I * ↑(x - y)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

omit [IsProbabilityMeasure P] in
/-- A centered Gaussian element of `L²(P)` has law `N(0, ‖Y‖²)`. -/
theorem map_eq_gaussianReal_of_isGaussian {Y : Lp ℝ 2 P} (hG : IsGaussian (P.map Y))
    (h0 : ∫ ω, Y ω ∂P = 0) : P.map Y = gaussianReal 0 (‖Y‖₊ ^ 2) := by
  have hm : AEMeasurable Y P := (Lp.aestronglyMeasurable Y).aemeasurable
  have hmean : ∫ x, id x ∂(P.map Y) = 0 := by
    rw [integral_map hm aestronglyMeasurable_id]
    exact h0
  have hvar : (Var[id; P.map Y]).toNNReal = ‖Y‖₊ ^ 2 := by
    have hsq : ∫ ω, (Y ω) ^ 2 ∂P = ‖Y‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      simp
    rw [variance_id_map hm, variance_of_integral_eq_zero hm h0, hsq]
    ext
    simp
  conv_lhs => rw [IsGaussian.eq_gaussianReal _ hG, hmean, hvar]

/-- **An `L²` limit of centered real Gaussian variables is a centered real Gaussian.**
If `Y a → Z` in `L²(P)` along a filter `l` and each `Y a` is a centered Gaussian variable, then
`Z` has law `N(0, ‖Z‖²)`. The proof compares characteristic functions:
`|E e^{itY} - E e^{itZ}| ≤ |t| ‖Y - Z‖₂` and the variances `‖Y a‖²` converge to `‖Z‖²`. -/
theorem map_eq_gaussianReal_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {Y : α → Lp ℝ 2 P} {Z : Lp ℝ 2 P} (hG : ∀ a, IsGaussian (P.map (Y a)))
    (h0 : ∀ a, ∫ ω, Y a ω ∂P = 0) (h : Tendsto Y l (𝓝 Z)) :
    P.map Z = gaussianReal 0 (‖Z‖₊ ^ 2) := by
  refine Measure.ext_of_charFun ?_
  ext t
  have hcf : ∀ W : Lp ℝ 2 P, charFun (P.map W) t = ∫ ω, exp (↑(t * W ω) * I) ∂P :=
    fun W => charFun_map_Lp W t
  -- characteristic functions converge
  have hlim : Tendsto (fun a => charFun (P.map (Y a)) t) l (𝓝 (charFun (P.map Z) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ a, ‖charFun (P.map (Y a)) t - charFun (P.map Z) t‖ ≤ |t| * ‖Y a - Z‖ := by
      intro a
      rw [hcf, hcf]
      have hint : ∀ W : Lp ℝ 2 P, Integrable (fun ω => exp (↑(t * W ω) * I)) P := by
        intro W
        refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
        · exact (by fun_prop : Measurable fun x : ℝ => exp (↑(t * x) * I)).comp_aemeasurable
            (Lp.aestronglyMeasurable W).aemeasurable |>.aestronglyMeasurable
        · rw [Complex.norm_exp_ofReal_mul_I]
      have hsub : Integrable (fun ω => |Y a ω - Z ω|) P :=
        (((Lp.memLp (Y a)).sub (Lp.memLp Z)).integrable (by norm_num)).abs
      rw [← integral_sub (hint _) (hint _)]
      calc ‖∫ ω, (exp (↑(t * Y a ω) * I) - exp (↑(t * Z ω) * I)) ∂P‖
          ≤ ∫ ω, ‖exp (↑(t * Y a ω) * I) - exp (↑(t * Z ω) * I)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, |t| * |Y a ω - Z ω| ∂P := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hsub.const_mul _) (Eventually.of_forall fun ω => ?_)
            calc _ ≤ |t * Y a ω - t * Z ω| := norm_exp_mul_I_sub_le _ _
              _ = |t| * |Y a ω - Z ω| := by rw [← mul_sub, abs_mul]
        _ = |t| * ∫ ω, |Y a ω - Z ω| ∂P := integral_const_mul _ _
        _ ≤ |t| * ‖Y a - Z‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            refine le_trans (le_of_eq ?_) (integral_abs_le_norm (Y a - Z))
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (Y a) Z] with ω hω
            rw [hω]
            rfl
    have hnorm : Tendsto (fun a => |t| * ‖Y a - Z‖) l (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul |t|
      simpa using this
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hnorm
  -- and the Gaussian characteristic functions converge to the right limit
  have hform : ∀ W : Lp ℝ 2 P, IsGaussian (P.map W) → ∫ ω, W ω ∂P = 0 →
      charFun (P.map W) t = exp (-((‖W‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) := by
    intro W hW hW0
    rw [map_eq_gaussianReal_of_isGaussian hW hW0, charFun_gaussianReal]
    push_cast
    simp
  have hlim' : Tendsto (fun a => charFun (P.map (Y a)) t) l
      (𝓝 (exp (-((‖Z‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hn : Tendsto (fun a => ‖Y a‖) l (𝓝 ‖Z‖) := h.norm
    have : Tendsto (fun a => exp (-((‖Y a‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) l
        (𝓝 (exp (-((‖Z‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)))) := by
      refine ((Complex.continuous_exp.tendsto _).comp ?_)
      refine (Complex.continuous_ofReal.tendsto _).comp ?_ |>.neg
      exact ((hn.pow 2).mul_const _).div_const _
    simpa only [fun a => hform (Y a) (hG a) (h0 a)] using this
  have hZ : charFun (P.map Z) t = exp (-((‖Z‖ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) :=
    tendsto_nhds_unique hlim hlim'
  rw [hZ, charFun_gaussianReal]
  push_cast
  simp

end Limit

section StdSeq

variable (ι : Type*)

/-- The probability measure of the **standard Gaussian sequence**: the product
`⨂_{j ∈ ι} N(0, 1)` on `ι → ℝ` (Mathlib's `Measure.infinitePi`). Under it the coordinates
`ω ↦ ω j` are independent standard normal variables. -/
noncomputable def stdGaussianSeq : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 1

/-- The standard Gaussian sequence law is a probability measure. -/
instance : IsProbabilityMeasure (stdGaussianSeq ι) := by
  unfold stdGaussianSeq
  infer_instance

variable {ι}

/-- Each coordinate of the standard Gaussian sequence is a standard normal variable. -/
theorem map_coord (j : ι) :
    (stdGaussianSeq ι).map (fun ω : ι → ℝ => ω j) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ j

/-- The coordinates of the standard Gaussian sequence are independent. -/
theorem iIndepFun_coord :
    iIndepFun (fun (j : ι) (ω : ι → ℝ) => ω j) (stdGaussianSeq ι) :=
  iIndepFun_infinitePi (X := fun _ x => x) (P := fun _ => gaussianReal 0 1)
    (fun _ => measurable_id)

/-- Each coordinate is a Gaussian random variable. -/
theorem hasGaussianLaw_coord (j : ι) :
    HasGaussianLaw (fun ω : ι → ℝ => ω j) (stdGaussianSeq ι) where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  isGaussian_map := by
    rw [map_coord]
    infer_instance

/-- Each coordinate is square integrable. -/
theorem memLp_coord (j : ι) : MemLp (fun ω : ι → ℝ => ω j) 2 (stdGaussianSeq ι) := by
  have h : MemLp (id : ℝ → ℝ) 2 ((stdGaussianSeq ι).map (fun ω : ι → ℝ => ω j)) := by
    rw [map_coord]
    exact memLp_id_gaussianReal' 2 (by simp)
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply j).aemeasurable).1 h

/-- Each coordinate has mean zero. -/
theorem integral_coord (j : ι) : ∫ ω, ω j ∂(stdGaussianSeq ι) = 0 := by
  have h := integral_map (μ := stdGaussianSeq ι) (φ := fun ω : ι → ℝ => ω j)
    (f := id) (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
  simp only [id_eq] at h
  rw [map_coord, integral_id_gaussianReal] at h
  exact h.symm

/-- The second moment of the centered real Gaussian `N(0, v)` is `v`. -/
private theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp)
  rw [variance_id_gaussianReal] at this
  simpa using this.symm

/-- The coordinates are orthonormal in `L²`: `E[ξⱼ ξₖ] = δⱼₖ`. -/
theorem integral_coord_mul [DecidableEq ι] (j k : ι) :
    ∫ ω, ω j * ω k ∂(stdGaussianSeq ι) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    have h := integral_map (μ := stdGaussianSeq ι) (φ := fun ω : ι → ℝ => ω j)
      (f := fun x : ℝ => x ^ 2) (measurable_pi_apply j).aemeasurable (by fun_prop)
    rw [map_coord] at h
    simp only [← sq]
    rw [← h, integral_sq_gaussianReal]
    simp
  · have hind := (iIndepFun_coord (ι := ι)).indepFun hjk
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind (measurable_pi_apply j).aestronglyMeasurable
      (measurable_pi_apply k).aestronglyMeasurable, integral_coord, zero_mul]

/-- The coordinate `ξⱼ` as an element of `L²(P)` for `P = stdGaussianSeq ι`. -/
noncomputable def coordLp (j : ι) : Lp ℝ 2 (stdGaussianSeq ι) :=
  (memLp_coord j).toLp _

/-- `coordLp j` is represented by the coordinate function `ω ↦ ω j`. -/
theorem coeFn_coordLp (j : ι) :
    ⇑(coordLp j) =ᵐ[stdGaussianSeq ι] fun ω : ι → ℝ => ω j :=
  (memLp_coord j).coeFn_toLp

/-- The standard Gaussian coordinates form an orthonormal family in `L²(P)`. -/
theorem orthonormal_coordLp : Orthonormal ℝ (coordLp (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [L2.inner_def, show (if j = k then (1 : ℝ) else 0) = if k = j then 1 else 0 by
    simp [eq_comm], ← integral_coord_mul k j]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coordLp j, coeFn_coordLp k] with ω hj hk
  simp [hj, hk, mul_comm]

end StdSeq

section WhiteNoise

variable {ι : Type*}

/-- The **white-noise map** `ℓ²(ι) →ₗᵢ L²(P)`, `a ↦ Σⱼ aⱼ ξⱼ`, as the linear isometry induced by
the orthonormal family `ξⱼ` of `L²(P)` (Mathlib's `OrthogonalFamily.linearIsometry`); the series
converges in `L²(P)` by orthonormality (`hasSum_whiteNoise`). -/
noncomputable def whiteNoise (ι : Type*) :
    lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianSeq ι) :=
  orthonormal_coordLp.orthogonalFamily.linearIsometry

/-- `whiteNoise a = Σⱼ aⱼ ξⱼ`, the sum converging in `L²(P)`. -/
theorem hasSum_whiteNoise (a : lp (fun _ : ι => ℝ) 2) :
    HasSum (fun j => a j • coordLp j) (whiteNoise ι a) := by
  have := orthonormal_coordLp.orthogonalFamily.hasSum_linearIsometry a
  simp only [LinearIsometry.toSpanSingleton_apply] at this
  exact this

/-- A finite partial sum of the white-noise series is a real Gaussian variable. -/
theorem hasGaussianLaw_sum_coord (a : ι → ℝ) (s : Finset ι) :
    HasGaussianLaw (fun ω : ι → ℝ => ∑ j ∈ s, a j * ω j) (stdGaussianSeq ι) := by
  have h1 : ∀ j : s, HasGaussianLaw (fun ω : ι → ℝ => a j * ω j) (stdGaussianSeq ι) := by
    intro j
    simpa using (hasGaussianLaw_coord (j : ι)).fun_smul (a j)
  have h2 : iIndepFun (fun (j : s) (ω : ι → ℝ) => a j * ω j) (stdGaussianSeq ι) := by
    have := (iIndepFun_coord (ι := ι)).comp (fun j x => a j * x) (fun j => by fun_prop)
    exact this.precomp (g := ((↑) : s → ι)) Subtype.val_injective
  have h3 := h2.hasGaussianLaw_fun_sum h1
  have h4 : (fun ω : ι → ℝ => ∑ j : s, a j * ω j) = fun ω => ∑ j ∈ s, a j * ω j := by
    ext ω
    exact Finset.sum_coe_sort s fun j => a j * ω j
  rwa [h4] at h3

/-- A finite linear combination in `L²(P)`, as a function. -/
private theorem coeFn_finsetSum_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {κ : Type*} (c : κ → ℝ) (g : κ → Lp ℝ 2 P) (s : Finset κ) :
    ⇑(∑ i ∈ s, c i • g i) =ᵐ[P] fun ω => ∑ i ∈ s, c i * g i ω := by
  refine (Lp.coeFn_fun_finsetSum s _).trans ?_
  have h : ∀ i ∈ s, ∀ᵐ ω ∂P, (c i • g i) ω = c i * g i ω := by
    intro i _
    filter_upwards [Lp.coeFn_smul (c i) (g i)] with ω h1
    rw [h1]
    rfl
  exact ((Filter.eventually_all_finset s).2 h).mono fun ω hω => Finset.sum_congr rfl hω

/-- Finite partial sums of the white-noise series, as functions on `ι → ℝ`. -/
theorem coeFn_partialSum (a : ι → ℝ) (s : Finset ι) :
    ⇑(∑ j ∈ s, a j • coordLp j) =ᵐ[stdGaussianSeq ι]
      fun ω : ι → ℝ => ∑ j ∈ s, a j * ω j := by
  refine (coeFn_finsetSum_smul a coordLp s).trans ?_
  have h : ∀ j ∈ s, ∀ᵐ ω ∂(stdGaussianSeq ι), a j * coordLp j ω = a j * ω j := by
    intro j _
    filter_upwards [coeFn_coordLp j] with ω h2
    rw [h2]
  exact ((Filter.eventually_all_finset s).2 h).mono fun ω hω => Finset.sum_congr rfl hω

/-- The mean of a finite partial sum is zero. -/
theorem integral_partialSum (a : ι → ℝ) (s : Finset ι) :
    ∫ ω, (∑ j ∈ s, a j • coordLp j) ω ∂(stdGaussianSeq ι) = 0 := by
  rw [integral_congr_ae (coeFn_partialSum a s),
    integral_finsetSum _ fun j _ => ((memLp_coord j).integrable (by simp)).const_mul (a j)]
  simp [integral_const_mul, integral_coord]

/-- **The white-noise variables are Gaussian**: `Σⱼ aⱼ ξⱼ ∼ N(0, ‖a‖²)` for every `a ∈ ℓ²(ι)`
(an `L²` limit of centered Gaussian partial sums; `map_eq_gaussianReal_of_tendsto`). -/
theorem map_whiteNoise (a : lp (fun _ : ι => ℝ) 2) :
    (stdGaussianSeq ι).map (whiteNoise ι a) = gaussianReal 0 (‖a‖₊ ^ 2) := by
  have h := map_eq_gaussianReal_of_tendsto (l := Filter.atTop)
    (Y := fun s : Finset ι => ∑ j ∈ s, (a j) • coordLp j) (Z := whiteNoise ι a)
    (fun s => ((hasGaussianLaw_sum_coord a s).congr (coeFn_partialSum a s).symm).isGaussian_map)
    (fun s => integral_partialSum a s) (hasSum_whiteNoise a)
  rw [h, LinearIsometry.nnnorm_map]

end WhiteNoise

section Noise

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `ω ↦ ξⱼ(ω) h` is square integrable. -/
theorem memLp_coord_smul (j : ι) (h : H) :
    MemLp (fun ω : ι → ℝ => ω j • h) 2 (stdGaussianSeq ι) := by
  have := (ContinuousLinearMap.toSpanSingleton ℝ h).comp_memLp' (memLp_coord (ι := ι) j)
  simpa [Function.comp_def] using this

/-- The multiplication `h ↦ ξⱼ h`, as a linear map `H → L²(P; H)`. -/
noncomputable def noiseMulLin (j : ι) : H →ₗ[ℝ] Lp H 2 (stdGaussianSeq ι) where
  toFun h := (memLp_coord_smul j h).toLp _
  map_add' h h' := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add ((memLp_coord_smul j h).toLp _) ((memLp_coord_smul j h').toLp _),
      (memLp_coord_smul j (h + h')).coeFn_toLp, (memLp_coord_smul j h).coeFn_toLp,
      (memLp_coord_smul j h').coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, h2]
    simp [h3, h4, smul_add]
  map_smul' c h := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul c ((memLp_coord_smul j h).toLp _),
      (memLp_coord_smul j (c • h)).coeFn_toLp, (memLp_coord_smul j h).coeFn_toLp] with ω h1 h2 h3
    simp only [RingHom.id_apply]
    rw [h1, h2]
    simp only [Pi.smul_apply, h3]
    exact smul_comm _ _ _

/-- `noiseMulLin j h` is represented by the function `ω ↦ ω j • h`. -/
theorem coeFn_noiseMulLin (j : ι) (h : H) :
    ⇑(noiseMulLin j h) =ᵐ[stdGaussianSeq ι] fun ω : ι → ℝ => ω j • h :=
  (memLp_coord_smul j h).coeFn_toLp

/-- Orthogonality relation: `⟪ξⱼ h, ξₖ h'⟫_{L²} = δⱼₖ ⟪h, h'⟫`. -/
theorem inner_noiseMulLin [DecidableEq ι] (j k : ι) (h h' : H) :
    ⟪noiseMulLin j h, noiseMulLin k h'⟫ = (if j = k then 1 else 0) * ⟪h, h'⟫ := by
  rw [L2.inner_def, ← integral_coord_mul j k, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_noiseMulLin j h, coeFn_noiseMulLin k h'] with ω h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `h ↦ ξⱼ h` is a linear isometry `H → L²(P; H)`, since `E ξⱼ² = 1`. -/
noncomputable def noiseMul (j : ι) : H →ₗᵢ[ℝ] Lp H 2 (stdGaussianSeq ι) where
  toLinearMap := noiseMulLin j
  norm_map' h := by
    classical
    have h1 : ‖noiseMulLin j h‖ ^ 2 = ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_noiseMulLin]
      simp
    exact le_antisymm (le_of_sq_le_sq h1.le (norm_nonneg _)) (le_of_sq_le_sq h1.ge (norm_nonneg _))

/-- `noiseMul j h` is represented by the function `ω ↦ ω j • h`. -/
theorem coeFn_noiseMul (j : ι) (h : H) :
    ⇑(noiseMul j h) =ᵐ[stdGaussianSeq ι] fun ω : ι → ℝ => ω j • h :=
  coeFn_noiseMulLin j h

/-- The isometries `h ↦ ξⱼ h` have mutually orthogonal ranges. -/
theorem orthogonalFamily_noiseMul :
    OrthogonalFamily ℝ (fun _ : ι => H) (noiseMul (ι := ι) (H := H)) := by
  classical
  intro j k hjk h h'
  change ⟪noiseMulLin j h, noiseMulLin k h'⟫ = 0
  rw [inner_noiseMulLin, ite_eq_right_iff.2 fun h => absurd h hjk, zero_mul]

end Noise

section Summable

variable {ι : Type*} {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']

omit [NormedSpace ℝ H] in
/-- A family with summable squared norms is an element of `ℓ²(ι; H)`. -/
theorem memℓp_two_of_summable {v : ι → H} (hv : Summable fun j => ‖v j‖ ^ 2) : Memℓp v 2 :=
  memℓp_gen (by simpa using hv)

/-- A bounded linear map preserves the summability of the squared norms. -/
theorem summable_sq_comp {v : ι → H} (hv : Summable fun j => ‖v j‖ ^ 2) (T : H →L[ℝ] H') :
    Summable fun j => ‖T (v j)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) (hv.mul_left (‖T‖ ^ 2))
  calc ‖T (v j)‖ ^ 2 ≤ (‖T‖ * ‖v j‖) ^ 2 := by
        gcongr
        exact T.le_opNorm _
    _ = ‖T‖ ^ 2 * ‖v j‖ ^ 2 := by ring

end Summable

section Series

variable {ι : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

variable (ι H) in
/-- The isometry `ℓ²(ι; H) → L²(P; H)`, `(hⱼ) ↦ Σⱼ ξⱼ hⱼ`. -/
noncomputable def noiseSeries : lp (fun _ : ι => H) 2 →ₗᵢ[ℝ] Lp H 2 (stdGaussianSeq ι) :=
  orthogonalFamily_noiseMul.linearIsometry

/-- `noiseSeries a = Σⱼ ξⱼ aⱼ`, the sum converging in `L²(P; H)`. -/
theorem hasSum_noiseSeries (a : lp (fun _ : ι => H) 2) :
    HasSum (fun j => noiseMul j (a j)) (noiseSeries ι H a) :=
  orthogonalFamily_noiseMul.hasSum_linearIsometry a

/-- The **Gaussian series** `X = Σⱼ ξⱼ vⱼ` of a Hilbert–Schmidt family `v` (`Σⱼ ‖vⱼ‖² < ∞`), as an
element of `L²(P; H)`: the image of `(vⱼ) ∈ ℓ²(ι; H)` under `noiseSeries`. The summability
hypothesis is what puts `v` in `ℓ²(ι; H)`; nothing is chosen and nothing is junk. -/
noncomputable def seriesLp (v : ι → H) (hv : Summable fun j => ‖v j‖ ^ 2) :
    Lp H 2 (stdGaussianSeq ι) :=
  noiseSeries ι H ⟨v, memℓp_two_of_summable hv⟩

/-- The series converges in `L²(P; H)` (in mean square): `X = Σⱼ ξⱼ vⱼ`. -/
theorem hasSum_seriesLp (v : ι → H) (hv : Summable fun j => ‖v j‖ ^ 2) :
    HasSum (fun j => noiseMul j (v j)) (seriesLp v hv) :=
  hasSum_noiseSeries ⟨v, memℓp_two_of_summable hv⟩

/-- `E‖X‖² = Σⱼ ‖vⱼ‖²`. -/
theorem norm_sq_seriesLp (v : ι → H) (hv : Summable fun j => ‖v j‖ ^ 2) :
    ‖seriesLp v hv‖ ^ 2 = ∑' j, ‖v j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)
    (⟨v, memℓp_two_of_summable hv⟩ : lp (fun _ : ι => H) 2)
  simpa [seriesLp] using h

omit [CompleteSpace H] [CompleteSpace H'] in
/-- Continuous linear maps commute with `h ↦ ξⱼ h`. -/
theorem compLp_noiseMul (T : H →L[ℝ] H') (j : ι) (h : H) :
    T.compLp (noiseMul j h) = noiseMul j (T h) := by
  refine Lp.ext ?_
  filter_upwards [T.coeFn_compLp (noiseMul j h), coeFn_noiseMul j h,
    coeFn_noiseMul j (T h)] with ω h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- A continuous linear image of a Gaussian series is the Gaussian series of the image family. -/
theorem compLp_seriesLp (T : H →L[ℝ] H') {v : ι → H} (hv : Summable fun j => ‖v j‖ ^ 2) :
    T.compLp (seriesLp v hv) = seriesLp (fun j => T (v j)) (summable_sq_comp hv T) := by
  have h1 := (hasSum_seriesLp v hv).mapL (T.compLpL 2 (stdGaussianSeq ι))
  have h2 := hasSum_seriesLp (fun j => T (v j)) (summable_sq_comp hv T)
  have h3 : (fun j => T.compLpL 2 (stdGaussianSeq ι) (noiseMul j (v j))) =
      fun j => noiseMul j (T (v j)) := by
    ext1 j
    exact compLp_noiseMul T j (v j)
  rw [h3] at h1
  exact h1.unique h2

/-- In dimension one the Gaussian series is the white-noise map. -/
theorem seriesLp_real {a : ι → ℝ} (ha : Summable fun j => ‖a j‖ ^ 2) :
    seriesLp a ha = whiteNoise ι ⟨a, memℓp_two_of_summable ha⟩ := by
  have h1 := hasSum_seriesLp a ha
  have h2 := hasSum_whiteNoise (ι := ι) ⟨a, memℓp_two_of_summable ha⟩
  have h3 : (fun j => noiseMul j (a j)) = fun j => a j • coordLp j := by
    ext1 j
    refine Lp.ext ?_
    filter_upwards [coeFn_noiseMul j (a j), Lp.coeFn_smul (a j) (coordLp j),
      coeFn_coordLp j] with ω h1 h2 h3
    rw [h1, h2]
    simp [h3, mul_comm]
  rw [h3] at h1
  exact h1.unique h2

end Series

section Law

variable {ι : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [MeasurableSpace H'] [BorelSpace H']

/-- The **law of the Gaussian series** `X = Σⱼ ξⱼ vⱼ` of a Hilbert–Schmidt family: the pushforward
of `stdGaussianSeq ι` by a representative of the `L²(P; H)` class `seriesLp v hv`. It is a
probability measure on `H`, independent of the representative (`gaussianOfFamily_eq_map`), and is
characterized by `existsUnique_gaussian_covariance` (the unique centered Gaussian probability
measure with second-moment form `Σⱼ ⟪vⱼ, h⟫ ⟪vⱼ, h'⟫`). Consumers should use it through that
characterization. The Borel hypothesis makes the representative of `X` a.e. measurable, so
`Measure.map` never takes its non-measurable branch (an arbitrary Dirac mass). -/
noncomputable def gaussianOfFamily [BorelSpace H] (v : ι → H)
    (hv : Summable fun j => ‖v j‖ ^ 2) : Measure H :=
  (stdGaussianSeq ι).map (seriesLp v hv)

variable [BorelSpace H] (v : ι → H) (hv : Summable fun j => ‖v j‖ ^ 2)

/-- A representative of the series is a.e. measurable. -/
theorem aemeasurable_seriesLp : AEMeasurable (⇑(seriesLp v hv)) (stdGaussianSeq ι) :=
  (Lp.aestronglyMeasurable _).aemeasurable

/-- The law of the series is a probability measure. -/
instance : IsProbabilityMeasure (gaussianOfFamily v hv) := by
  unfold gaussianOfFamily
  infer_instance

omit [CompleteSpace H'] in
/-- The image of the law under a bounded linear map is the law of the `L²` class `T X`. -/
theorem map_gaussianOfFamily_clm (T : H →L[ℝ] H') :
    (gaussianOfFamily v hv).map T = (stdGaussianSeq ι).map ⇑(T.compLp (seriesLp v hv)) := by
  rw [gaussianOfFamily, AEMeasurable.map_map_of_aemeasurable T.measurable.aemeasurable
    (aemeasurable_seriesLp v hv)]
  exact Measure.map_congr (T.coeFn_compLp' _).symm

/-- The law of a continuous linear functional of the Gaussian series: `N(0, Σⱼ L(vⱼ)²)`. -/
theorem map_gaussianOfFamily_dual (L : StrongDual ℝ H) :
    (gaussianOfFamily v hv).map L = gaussianReal 0 (∑' j, (L (v j)) ^ 2).toNNReal := by
  have hL := summable_sq_comp hv L
  rw [map_gaussianOfFamily_clm, compLp_seriesLp, seriesLp_real hL, map_whiteNoise]
  congr 1
  ext
  have : ‖(⟨fun j => L (v j), memℓp_two_of_summable hL⟩ : lp (fun _ : ι => ℝ) 2)‖ ^ 2 =
      ∑' j, ‖L (v j)‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)
      (⟨fun j => L (v j), memℓp_two_of_summable hL⟩ : lp (fun _ : ι => ℝ) 2)
    simpa using h
  simp [this, Real.coe_toNNReal _ (tsum_nonneg fun _ => sq_nonneg _)]

theorem lintegral_enorm_sq_gaussianOfFamily_lt_top :
    ∫⁻ x, ‖x‖ₑ ^ 2 ∂(gaussianOfFamily v hv) < ⊤ := by
  have hm := aemeasurable_seriesLp v hv
  rw [gaussianOfFamily, lintegral_map' (by fun_prop) hm]
  have hi := (Lp.memLp (seriesLp v hv)).integrable_norm_pow (p := 2) (by norm_num)
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hi.lintegral_lt_top

end Law

open TopologicalSpace

/-- In a separable real Hilbert space every Hilbert basis has a countable index type (its
vectors are pairwise at distance `√2`, so the balls of radius `1/2` around them are disjoint). -/
private theorem countable_index_of_separableSpace {ι K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [SeparableSpace K] (b : HilbertBasis ι ℝ K) : Countable ι := by
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint fun i => Metric.ball (b i) (1 / 2) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) x + dist x (b j) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by
          gcongr
          · exact Metric.mem_ball'.1 hxi
          · exact Metric.mem_ball.1 hxj
        _ = 1 := by norm_num
    have h2 : ‖b i - b j‖ ^ 2 = 2 := by
      have hn : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hn,
        b.orthonormal.2 hij, real_inner_comm, b.orthonormal.2 hij]
      norm_num
    rw [dist_eq_norm] at h1
    nlinarith [norm_nonneg (b i - b j)]
  have := hdisj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun i _ => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  exact Set.countable_univ_iff.1 this

/-- Every separable real Hilbert space has a Hilbert basis indexed by a countable type. -/
theorem exists_countable_hilbertBasis (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [SeparableSpace K] :
    ∃ (w : Set K), w.Countable ∧ Nonempty (HilbertBasis w ℝ K) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ K
  have := countable_index_of_separableSpace b
  exact ⟨w, Set.countable_coe_iff.1 this, ⟨b⟩⟩

end Phi44.Proofs.GFF
