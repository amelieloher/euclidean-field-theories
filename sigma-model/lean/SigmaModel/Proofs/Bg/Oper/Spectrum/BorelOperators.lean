module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.ResolventMeasure
public import SigmaModel.Proofs.Bg.Oper.Spectrum.BoundedApproximation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded Borel operators of the unit resolvent

The extension for `SpectrumResolventPairing` and `SpectrumCalculus` (L217–L226)
acts on each vector through its scalar (L^2) isometry. Approximation in the sum
of the scalar measures supplies a common continuous sequence for finitely many vectors.
The construction of the Borel operators is adapted from the formalization of the four-dimensional model,
`archive/v1/Phi44/Spectral/Borel.lean`.

-/

public section

noncomputable section

namespace SigmaModel.Bg.Spectrum

open Filter MeasureTheory RCLike
open scoped InnerProductSpace ENNReal Topology

local notation "I" => ResolventInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bounded Borel symbol in the compact coordinate. -/
@[expose] def IsIntervalSymbol (m : I → ℂ) : Prop := Measurable m ∧ ∃ C : ℝ, ∀ x, ‖m x‖ ≤ C

theorem IsIntervalSymbol.continuousMap (a : C(I, ℂ)) : IsIntervalSymbol a :=
  ⟨a.continuous.measurable, ‖a‖, a.norm_coe_le_norm⟩

theorem IsIntervalSymbol.add {m n : I → ℂ} (hm : IsIntervalSymbol m) (hn : IsIntervalSymbol n) :
    IsIntervalSymbol (fun x => m x + n x) := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨D, hD⟩ := hn.2
  exact ⟨hm.1.add hn.1, C + D, fun x => (norm_add_le ..).trans (add_le_add (hC x) (hD x))⟩

theorem IsIntervalSymbol.smul {m : I → ℂ} (hm : IsIntervalSymbol m) (c : ℂ) :
    IsIntervalSymbol (fun x => c * m x) := by
  obtain ⟨C, hC⟩ := hm.2
  exact ⟨measurable_const.mul hm.1, ‖c‖ * C, fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩

theorem IsIntervalSymbol.sub {m n : I → ℂ} (hm : IsIntervalSymbol m) (hn : IsIntervalSymbol n) :
    IsIntervalSymbol (fun x => m x - n x) := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨D, hD⟩ := hn.2
  exact ⟨hm.1.sub hn.1, C + D, fun x => (norm_sub_le ..).trans (add_le_add (hC x) (hD x))⟩

theorem IsIntervalSymbol.mul {m n : I → ℂ} (hm : IsIntervalSymbol m) (hn : IsIntervalSymbol n) :
    IsIntervalSymbol (fun x => m x * n x) := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨D, hD⟩ := hn.2
  exact ⟨hm.1.mul hn.1, C * D, fun x => by
    rw [norm_mul]
    exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩

theorem IsIntervalSymbol.star {m : I → ℂ} (hm : IsIntervalSymbol m) :
    IsIntervalSymbol (fun x => star (m x)) := by
  obtain ⟨C, hC⟩ := hm.2
  exact ⟨continuous_star.measurable.comp hm.1, C, by simpa only [norm_star] using hC⟩

theorem IsIntervalSymbol.memLp {m : I → ℂ} (hm : IsIntervalSymbol m) (μ : Measure I)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp m p μ :=
  hm.2.elim fun C hC => MemLp.of_bound hm.1.aestronglyMeasurable C (ae_of_all _ hC)

private theorem integrable_norm_sq {m : I → ℂ} (hm : IsIntervalSymbol m) (μ : Measure I)
    [IsFiniteMeasure μ] : Integrable (fun x => ‖m x‖ ^ 2) μ := by
  obtain ⟨C, hC⟩ := hm.2
  refine (integrable_const (C ^ 2)).mono' (hm.1.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) _

/-- Convergence of continuous symbols in a scalar spectral (L^2) space. -/
@[expose] def IntervalApproximates (μ : Measure I) (a : ℕ → C(I, ℂ)) (m : I → ℂ) : Prop :=
  Tendsto (fun j => ∫ x, ‖a j x - m x‖ ^ 2 ∂μ) atTop (𝓝 0)

theorem IntervalApproximates.mono {μ ν : Measure I} [IsFiniteMeasure ν]
    {a : ℕ → C(I, ℂ)} {m : I → ℂ} (ha : IntervalApproximates ν a m) (hμ : μ ≤ ν)
    (hm : IsIntervalSymbol m) : IntervalApproximates μ a m := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun j => ?_
  exact integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_norm_sq ((IsIntervalSymbol.continuousMap (a j)).sub hm) ν)

theorem IntervalApproximates.star {μ : Measure I} {a : ℕ → C(I, ℂ)} {m : I → ℂ}
    (ha : IntervalApproximates μ a m) :
    IntervalApproximates μ (fun j => star (a j)) (fun x => star (m x)) := by
  unfold IntervalApproximates at *
  simpa only [ContinuousMap.star_apply, ← star_sub, norm_star] using ha

theorem IsIntervalSymbol.exists_approximants {m : I → ℂ} (hm : IsIntervalSymbol m)
    (μ : Measure I) [IsFiniteMeasure μ] :
    ∃ a : ℕ → C(I, ℂ), IntervalApproximates μ a m := by
  obtain ⟨C, hC⟩ := hm.2
  obtain ⟨a, _, ha⟩ := SpectrumBoundedApproximation.proof μ m C hm.1
    ((norm_nonneg _).trans (hC intervalZero)) hC
  exact ⟨a, ha⟩

private theorem approximants_tendsto_lp {μ : Measure I} [IsFiniteMeasure μ]
    {a : ℕ → C(I, ℂ)} {m : I → ℂ} (hm : IsIntervalSymbol m) (ha : IntervalApproximates μ a m) :
    Tendsto (fun j => ContinuousMap.toLp 2 μ ℂ (a j)) atTop (𝓝 ((hm.memLp μ 2).toLp m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (j : ℕ) : ‖ContinuousMap.toLp 2 μ ℂ (a j) - (hm.memLp μ 2).toLp m‖ ^ 2 =
      ∫ x, ‖a j x - m x‖ ^ 2 ∂μ := by
    apply lp_norm_sq
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (a j)) ((hm.memLp μ 2).toLp m),
      ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℂ) (a j), (hm.memLp μ 2).coeFn_toLp] with x hx hy hz
    rw [hx, Pi.sub_apply, hy, hz]
  have ht := (Real.continuous_sqrt.tendsto 0).comp ha
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht

namespace CompactSpectrum

variable (S : CompactSpectrum E)

/-- The Borel vector is the image of the multiplier in the scalar (L^2) space. -/
def borelVector (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m) : E :=
  S.vectorIsometry f ((hm.memLp (S.measure f) 2).toLp m)

theorem borelVector_limit (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m)
    {a : ℕ → C(I, ℂ)} (ha : IntervalApproximates (S.measure f) a m) :
    Tendsto (fun j => S.continuousCalc (a j) f) atTop (𝓝 (S.borelVector f hm)) := by
  simpa only [Function.comp_def, S.vectorIsometry_continuousCalc, borelVector] using
    ((S.vectorIsometry f).continuous.tendsto _).comp (approximants_tendsto_lp hm ha)

theorem norm_sq_borelVector (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m) :
    ‖S.borelVector f hm‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂S.measure f := by
  rw [borelVector, LinearIsometry.norm_map]
  exact lp_norm_sq _ (hm.memLp (S.measure f) 2).coeFn_toLp

private theorem norm_borelVector_le (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, ‖m x‖ ≤ C) : ‖S.borelVector f hm‖ ≤ C * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [S.norm_sq_borelVector, mul_pow]
  calc
    _ ≤ ∫ _ : I, C ^ 2 ∂S.measure f :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) _)
    _ = _ := by
      rw [integral_const, measureReal_def, S.mass, ENNReal.toReal_ofReal (sq_nonneg _),
        smul_eq_mul, mul_comm]

private def borelLinear {m : I → ℂ} (hm : IsIntervalSymbol m) : E →ₗ[ℂ] E where
  toFun f := S.borelVector f hm
  map_add' f g := by
    let μ := S.measure (f + g) + S.measure f + S.measure g
    obtain ⟨a, ha⟩ := hm.exists_approximants μ
    have ht := S.borelVector_limit (f + g) hm
      (ha.mono ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)) hm)
    have hf := S.borelVector_limit f hm
      (ha.mono ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)) hm)
    have hg := S.borelVector_limit g hm (ha.mono (Measure.le_add_left le_rfl) hm)
    exact tendsto_nhds_unique ht (by simpa only [map_add] using hf.add hg)
  map_smul' c f := by
    let μ := S.measure (c • f) + S.measure f
    obtain ⟨a, ha⟩ := hm.exists_approximants μ
    have hc := S.borelVector_limit (c • f) hm (ha.mono (Measure.le_add_right le_rfl) hm)
    have hf := S.borelVector_limit f hm (ha.mono (Measure.le_add_left le_rfl) hm)
    exact tendsto_nhds_unique hc (by simpa only [map_smul, RingHom.id_apply] using hf.const_smul c)

/-- The bounded operator extending a bounded Borel multiplier. -/
def borelOperator {m : I → ℂ} (hm : IsIntervalSymbol m) : E →L[ℂ] E :=
  (S.borelLinear hm).mkContinuous (Classical.choose hm.2)
    (fun f => S.norm_borelVector_le f hm
      ((norm_nonneg _).trans (Classical.choose_spec hm.2 intervalZero))
      (Classical.choose_spec hm.2))

theorem borelOperator_apply {m : I → ℂ} (hm : IsIntervalSymbol m) (f : E) :
    S.borelOperator hm f = S.borelVector f hm := by
  rfl

theorem borelOperator_norm_le {m : I → ℂ} (hm : IsIntervalSymbol m) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖m x‖ ≤ C) : ‖S.borelOperator hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f => S.norm_borelVector_le f hm hC hb

theorem borelOperator_continuousCalc (g : C(I, ℂ)) :
    S.borelOperator (IsIntervalSymbol.continuousMap g) = S.continuousCalc g := by
  ext f
  have he : ((IsIntervalSymbol.continuousMap g).memLp (S.measure f) 2).toLp g =
      ContinuousMap.toLp 2 (S.measure f) ℂ g :=
    Lp.ext (((IsIntervalSymbol.continuousMap g).memLp (S.measure f) 2).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp _ (𝕜 := ℂ) g).symm)
  rw [borelOperator_apply, borelVector, he, S.vectorIsometry_continuousCalc]

theorem borelOperator_diagonal (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m) :
    ⟪f, S.borelOperator hm f⟫_ℂ = ∫ x, m x ∂S.measure f := by
  let u := ContinuousMap.toLp 2 (S.measure f) ℂ (1 : C(I, ℂ))
  let v := (hm.memLp (S.measure f) 2).toLp m
  have hu : S.vectorIsometry f u = f := by
    change S.vectorIsometry f (ContinuousMap.toLp 2 (S.measure f) ℂ 1) = f
    rw [S.vectorIsometry_continuousCalc, map_one, one_apply_eq_self]
  have hv : S.vectorIsometry f v = S.borelOperator hm f := rfl
  calc
    _ = ⟪S.vectorIsometry f u, S.vectorIsometry f v⟫_ℂ := by rw [hu, hv]
    _ = _ := by
      rw [LinearIsometry.inner_map_map, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (S.measure f) (p := 2) (𝕜 := ℂ)
        (1 : C(I, ℂ)), (hm.memLp (S.measure f) 2).coeFn_toLp] with x hx hy
      change u x = _ at hx
      change v x = _ at hy
      rw [hx, hy]
      simp [RCLike.inner_apply]

theorem borelOperator_congr_ae {m n : I → ℂ} (hm : IsIntervalSymbol m)
    (hn : IsIntervalSymbol n) (he : ∀ f, m =ᵐ[S.measure f] n) :
    S.borelOperator hm = S.borelOperator hn := by
  ext f
  change S.borelVector f hm = S.borelVector f hn
  rw [borelVector, borelVector, MemLp.toLp_congr _ _ (he f)]

theorem borelOperator_add {m n : I → ℂ} (hm : IsIntervalSymbol m) (hn : IsIntervalSymbol n) :
    S.borelOperator (hm.add hn) = S.borelOperator hm + S.borelOperator hn := by
  ext f
  change S.borelVector f (hm.add hn) = S.borelVector f hm + S.borelVector f hn
  rw [borelVector, borelVector, borelVector, ← map_add, ← MemLp.toLp_add]
  rfl

theorem borelOperator_smul {m : I → ℂ} (hm : IsIntervalSymbol m) (c : ℂ) :
    S.borelOperator (hm.smul c) = c • S.borelOperator hm := by
  ext f
  change S.borelVector f (hm.smul c) = c • S.borelVector f hm
  rw [borelVector, borelVector, ← map_smul, ← MemLp.toLp_const_smul]
  rfl

theorem borelOperator_star {m : I → ℂ} (hm : IsIntervalSymbol m) :
    S.borelOperator hm.star = (S.borelOperator hm).adjoint := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  let μ := S.measure g + S.measure f
  obtain ⟨a, ha⟩ := hm.exists_approximants μ
  have hg := S.borelVector_limit g hm.star (ha.star.mono (Measure.le_add_right le_rfl) hm.star)
  have hf := S.borelVector_limit f hm (ha.mono (Measure.le_add_left le_rfl) hm)
  apply tendsto_nhds_unique (tendsto_const_nhds.inner hg)
  refine (hf.inner tendsto_const_nhds).congr fun j => ?_
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem borelOperator_positive {m : I → ℂ} (hm : IsIntervalSymbol m)
    (h : ∀ x, 0 ≤ (m x).re ∧ (m x).im = 0) : (S.borelOperator hm).IsPositive := by
  have he : (fun x => star (m x)) = m := by
    funext x
    apply Complex.ext
    · simp
    · simp [(h x).2]
  have hs := S.borelOperator_star hm
  have he' (f : E) : m =ᵐ[S.measure f] fun x => star (m x) :=
    ae_of_all _ (congrFun he.symm)
  have hs' : S.borelOperator hm = (S.borelOperator hm).adjoint :=
    (S.borelOperator_congr_ae hm hm.star he').trans hs
  refine ⟨(show IsSelfAdjoint (S.borelOperator hm) from hs'.symm).isSymmetric, fun f => ?_⟩
  change 0 ≤ re ⟪S.borelOperator hm f, f⟫_ℂ
  rw [inner_re_symm, S.borelOperator_diagonal]
  have hi : Integrable m (S.measure f) := by
    obtain ⟨C, hC⟩ := hm.2
    exact (integrable_const C).mono' hm.1.aestronglyMeasurable (ae_of_all _ hC)
  change 0 ≤ Complex.reCLM (∫ x, m x ∂S.measure f)
  rw [← Complex.reCLM.integral_comp_comm hi]
  exact integral_nonneg fun x => (h x).1

private theorem mul_continuous_toLp (μ : Measure I) [IsFiniteMeasure μ] (a b : C(I, ℂ)) :
    lpMultiply (ContinuousMap.toLp ∞ μ ℂ a) (ContinuousMap.toLp 2 μ ℂ b) =
      ContinuousMap.toLp 2 μ ℂ (a * b) := by
  apply Lp.ext
  filter_upwards [lpMultiply_ae (ContinuousMap.toLp ∞ μ ℂ a) (ContinuousMap.toLp 2 μ ℂ b),
    ContinuousMap.coeFn_toLp μ (p := ∞) (𝕜 := ℂ) a, ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℂ) b,
    ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℂ) (a * b)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

private theorem mul_toLp_comm (μ : Measure I) [IsFiniteMeasure μ] {m : I → ℂ}
    (hm : IsIntervalSymbol m) (b : C(I, ℂ)) :
    lpMultiply (ContinuousMap.toLp ∞ μ ℂ b) ((hm.memLp μ 2).toLp m) =
      lpMultiply ((hm.memLp μ ∞).toLp m) (ContinuousMap.toLp 2 μ ℂ b) := by
  apply Lp.ext
  filter_upwards [lpMultiply_ae (ContinuousMap.toLp ∞ μ ℂ b) ((hm.memLp μ 2).toLp m),
    lpMultiply_ae ((hm.memLp μ ∞).toLp m) (ContinuousMap.toLp 2 μ ℂ b),
    ContinuousMap.coeFn_toLp μ (p := ∞) (𝕜 := ℂ) b, ContinuousMap.coeFn_toLp μ (p := 2) (𝕜 := ℂ) b,
    (hm.memLp μ 2).coeFn_toLp, (hm.memLp μ ∞).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_comm]

private theorem borelOperator_intertwines (f : E) {m : I → ℂ} (hm : IsIntervalSymbol m)
    (u : Lp ℂ 2 (S.measure f)) :
    S.borelOperator hm (S.vectorIsometry f u) =
      S.vectorIsometry f (lpMultiply ((hm.memLp (S.measure f) ∞).toLp m) u) := by
  refine (ContinuousMap.toLp_denseRange ℂ (S.measure f) ℂ (p := 2) (by simp)).induction
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨b, rfl⟩
  rw [S.vectorIsometry_continuousCalc, ← mul_toLp_comm _ hm b]
  let μ := S.measure f + S.measure (S.continuousCalc b f)
  obtain ⟨a, ha⟩ := hm.exists_approximants μ
  have hb := S.borelVector_limit (S.continuousCalc b f) hm (ha.mono (Measure.le_add_left le_rfl) hm)
  have hf := approximants_tendsto_lp hm (ha.mono (Measure.le_add_right le_rfl) hm)
  let T := (S.vectorIsometry f).toContinuousLinearMap.comp
    (lpMultiply (ContinuousMap.toLp ∞ (S.measure f) ℂ b))
  have ht := (T.continuous.tendsto _).comp hf
  apply tendsto_nhds_unique hb
  refine ht.congr fun j => ?_
  change S.vectorIsometry f (lpMultiply (ContinuousMap.toLp ∞ (S.measure f) ℂ b)
      (ContinuousMap.toLp 2 (S.measure f) ℂ (a j))) = S.continuousCalc (a j) (S.continuousCalc b f)
  rw [mul_continuous_toLp, S.vectorIsometry_continuousCalc, mul_comm b, map_mul,
    mul_apply_eq_comp]

theorem borelOperator_mul {m n : I → ℂ} (hm : IsIntervalSymbol m) (hn : IsIntervalSymbol n) :
    S.borelOperator (hm.mul hn) = S.borelOperator hm * S.borelOperator hn := by
  ext f
  change S.borelVector f (hm.mul hn) = S.borelOperator hm (S.borelVector f hn)
  rw [borelVector, borelVector, S.borelOperator_intertwines]
  congr 1
  apply Lp.ext
  let μ := S.measure f
  filter_upwards [lpMultiply_ae ((hm.memLp μ ∞).toLp m) ((hn.memLp μ 2).toLp n),
    (hm.memLp μ ∞).coeFn_toLp, (hn.memLp μ 2).coeFn_toLp,
    ((hm.mul hn).memLp μ 2).coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

theorem borelOperator_strong_limit {m : ℕ → I → ℂ} {a : I → ℂ} (C : ℝ)
    (hm : ∀ j, IsIntervalSymbol (m j)) (ha : IsIntervalSymbol a)
    (hb : ∀ j x, ‖m j x‖ ≤ C) (ht : ∀ x, Tendsto (fun j => m j x) atTop (𝓝 (a x))) (f : E) :
    Tendsto (fun j => S.borelOperator (hm j) f) atTop (𝓝 (S.borelOperator ha f)) := by
  have hba (x : I) : ‖a x‖ ≤ C :=
    le_of_tendsto ((ht x).norm) (Eventually.of_forall fun j => hb j x)
  have hsq : Tendsto (fun j => ∫ x, ‖m j x - a x‖ ^ 2 ∂S.measure f) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := S.measure f) (F := fun j x => ‖m j x - a x‖ ^ 2) (f := fun _ => 0)
      (fun _ => (C + C) ^ 2)
      (fun j => (((hm j).1.sub ha.1).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun j => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le ..).trans (add_le_add (hb j x) (hba x))) _)
      (ae_of_all _ fun x => by
        simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((ht x).sub (tendsto_const_nhds (x := a x))).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (j : ℕ) : ‖S.borelOperator (hm j) f - S.borelOperator ha f‖ ^ 2 =
      ∫ x, ‖m j x - a x‖ ^ 2 ∂S.measure f := by
    simp only [borelOperator_apply, borelVector, ← map_sub, LinearIsometry.norm_map]
    exact lp_norm_sq _ (by
      rw [← MemLp.toLp_sub]
      exact ((hm j).sub ha |>.memLp (S.measure f) 2).coeFn_toLp)
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end CompactSpectrum
end SigmaModel.Bg.Spectrum


