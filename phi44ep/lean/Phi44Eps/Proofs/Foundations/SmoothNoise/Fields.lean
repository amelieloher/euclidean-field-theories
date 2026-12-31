module

public import Phi44Eps.Proofs.Foundations.SmoothNoise.Lift
import Phi44Eps.Proofs.Foundations.SmoothNoise.Modification
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UnitInterval

/-!
# Continuous versions of the derivatives of the noise

The variables `ξ_α(r,z)` of `Lift` have versions `G_α(r,z)` that are continuous in `(r,z)` for every sample, with
`G_α(r,z+he_i) - G_α(r,z) = ∫₀ʰ G_{iα}(r,z+θe_i) dθ` for all `r ∈ [a,b]`, `z`, `h` and every sample.
The parameters `(r,z)` are points of `Fin 4 → ℝ`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Phi44Eps.Proofs.SmoothNoise

/-- The point `(r,z)` of `ℝ⁴`. -/
@[expose] public def glue (r : ℝ) (z : Space) : Fin 4 → ℝ := Fin.cons r fun i => z i

/-- The space part of a point of `ℝ⁴`. -/
@[expose] public def spacePart (v : Fin 4 → ℝ) : Space := WithLp.toLp 2 fun i : Fin 3 => v i.succ

public theorem spacePart_glue (r : ℝ) (z : Space) : spacePart (glue r z) = z := rfl

public theorem glue_zero (r : ℝ) (z : Space) : glue r z 0 = r := rfl

public theorem continuous_glue : Continuous fun x : ℝ × Space => glue x.1 x.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases continuous_fst (fun i => ?_) i
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd

private theorem norm_spacePart_sub_le (v v' : Fin 4 → ℝ) : ‖spacePart v - spacePart v'‖ ≤ 2 * dist v v' := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h (i : Fin 3) : ‖(spacePart v - spacePart v') i‖ ^ 2 ≤ dist v v' ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (dist_le_pi_dist v v' i.succ) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (dist v v')]

/-- The bound for `E|G_α|²`, for words `α` of the length `n`. -/
@[expose] public noncomputable def size (K : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ := max L 0 * max (K (2 * n)) 0

/-- The constant in `E|G_α(v) - G_α(v')|² ≤ C|v - v'|` for `|v - v'| ≤ D`. -/
@[expose] public noncomputable def modulus (K : ℕ → ℝ) (L : ℝ) (n : ℕ) (D : ℝ) : ℝ :=
  2 * max (K (2 * n)) 0 + 8 * D * size K L (n + 1)

private theorem size_nonneg (K : ℕ → ℝ) (L : ℝ) (n : ℕ) : 0 ≤ size K L n := by
  unfold size; positivity

private theorem modulus_nonneg (K : ℕ → ℝ) (L : ℝ) (n : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ modulus K L n D := by
  have := size_nonneg K L (n + 1)
  unfold modulus; positivity

/-- Continuous fields which are the derivatives of the noise. -/
public structure IsNoiseField {Ω : Type*} [MeasurableSpace Ω] (K : ℕ → ℝ) (L a b : ℝ) (P : Measure Ω)
    (G : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ) : Prop where
  measurable : ∀ α v, Measurable (G α v)
  continuous : ∀ α ω, Continuous fun v => G α v ω
  increment : ∀ ω, ∀ r ∈ Icc a b, ∀ α i (z : Space) (h : ℝ),
    G α (glue r (z + h • unitVec i)) ω - G α (glue r z) ω = ∫ θ in (0 : ℝ)..h, G (i :: α) (glue r (z + θ • unitVec i)) ω
  moment : ∀ α v n, ∫⁻ ω, ‖G α v ω‖ₑ ^ (2 * n) ∂P ≤ ENNReal.ofReal (size K L α.length) ^ n * gaussianMoment (2 * n)
  moment_sub : ∀ α v v' n D, dist v v' ≤ D → ∫⁻ ω, ‖G α v ω - G α v' ω‖ₑ ^ (2 * n) ∂P ≤
    ENNReal.ofReal (modulus K L α.length D * dist v v') ^ n * gaussianMoment (2 * n)

variable {K : ℕ → ℝ} {a b L : ℝ} {ν : Measure Space} [SigmaFinite ν] {w : ℝ → Space → ℝ}

private theorem ofReal_pow_two_mul_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (n : ℕ) :
    ENNReal.ofReal x ^ (2 * n) ≤ ENNReal.ofReal y ^ n := by
  rw [pow_mul, ← ENNReal.ofReal_pow hx]
  gcongr

private theorem kernel_size (hw : IsDensity K a b ν w) (hL : b - a ≤ L) (α : List (Fin 3)) {r : ℝ}
    (hr : r ∈ Icc a b) (z : Space) : ‖kernel hw α r z‖ ^ 2 ≤ size K L α.length := by
  refine (norm_kernel_sq_le hw α hr z).trans ?_
  unfold size
  gcongr
  exact hL.trans (le_max_left _ _)

private theorem kernel_modulus (hw : IsDensity K a b ν w) (hab : a ≤ b) (hL : b - a ≤ L) (α : List (Fin 3))
    {v v' : Fin 4 → ℝ} {D : ℝ} (hD : dist v v' ≤ D) :
    ‖kernel hw α (projIcc a b hab (v 0)) (spacePart v) - kernel hw α (projIcc a b hab (v' 0)) (spacePart v')‖ ^ 2 ≤
      modulus K L α.length D * dist v v' := by
  set r := projIcc a b hab (v 0)
  set s := projIcc a b hab (v' 0)
  set d := dist v v'
  have hd : 0 ≤ d := dist_nonneg
  have h1 := norm_kernel_sub_time_le hw α r.2 s.2 (spacePart v)
  have h2 := norm_kernel_sub_space_le hw α s.2 (spacePart v) (spacePart v')
  have hrs : |(r : ℝ) - s| ≤ d := (abs_projIcc_sub_projIcc hab).trans (dist_le_pi_dist v v' 0)
  have hz : ‖spacePart v - spacePart v'‖ ^ 2 ≤ 4 * D * d := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_spacePart_sub_le v v') 2
    nlinarith
  have hS : (b - a) * max (K (2 * (α.length + 1))) 0 ≤ size K L (α.length + 1) := by
    unfold size
    gcongr
    exact hL.trans (le_max_left _ _)
  have hS0 : 0 ≤ (b - a) * max (K (2 * (α.length + 1))) 0 := mul_nonneg (by linarith) (le_max_right _ _)
  have h1' : ‖kernel hw α r (spacePart v) - kernel hw α s (spacePart v)‖ ^ 2 ≤ d * max (K (2 * α.length)) 0 :=
    h1.trans (by gcongr)
  have h2' : ‖kernel hw α s (spacePart v) - kernel hw α s (spacePart v')‖ ^ 2 ≤ 4 * D * d * size K L (α.length + 1) :=
    h2.trans (mul_le_mul hz hS hS0 ((sq_nonneg _).trans hz))
  have ht := norm_sub_le_norm_sub_add_norm_sub (kernel hw α r (spacePart v)) (kernel hw α s (spacePart v))
    (kernel hw α s (spacePart v'))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  refine h3.trans ((add_sq_le (a := ‖_‖) (b := ‖_‖)).trans ?_)
  unfold modulus
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Versions that are continuous in `(r,z)`, before the exceptional null set is removed. -/
private theorem exists_version (hw : IsDensity K a b ν w) (hab : a ≤ b) (hL : b - a ≤ L)
    {ξ : List (Fin 3) → ℝ → Space → Lp ℝ 2 P} (hξ : IsLift hw P ξ) (α : List (Fin 3)) :
    ∃ Y : (Fin 4 → ℝ) → Ω → ℝ, (∀ v, Measurable (Y v)) ∧ (∀ ω, Continuous fun v => Y v ω) ∧
      ∀ v, Y v =ᵐ[P] ξ α (projIcc a b hab (v 0)) (spacePart v) := by
  have : LocallyCompactSpace (univ : Set (Fin 4 → ℝ)) := isOpen_univ.locallyCompactSpace
  let X (v : (univ : Set (Fin 4 → ℝ))) (ω : Ω) : ℝ := ξ α (projIcc a b hab (v.1 0)) (spacePart v.1) ω
  let c := (ENNReal.ofReal (modulus K L α.length 2) ^ 10 * gaussianMoment 20).toReal
  have hfin : ENNReal.ofReal (modulus K L α.length 2) ^ 10 * gaussianMoment 20 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (gaussianMoment_ne_top _)
  obtain ⟨Y, hYm, hY⟩ := exists_continuous_version_of_isOpen 4 univ isOpen_univ ℝ Ω P X
    (fun v => (Lp.stronglyMeasurable _).measurable) fun v₀ => by
      refine ⟨1, 20, 6, c, one_pos, by norm_num, by norm_num, ENNReal.toReal_nonneg, fun v v' hv hv' => ?_⟩
      have hd : dist v.1 v'.1 ≤ 2 := by
        have := dist_triangle_right v.1 v'.1 v₀.1
        linarith
      have e : ∫⁻ ω, edist (X v ω) (X v' ω) ^ (20 : ℝ) ∂P = ∫⁻ ω, ‖X v ω - X v' ω‖ₑ ^ 20 ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [edist_eq_enorm_sub]
        exact_mod_cast ENNReal.rpow_natCast _ 20
      rw [e, hξ.moment_sub α _ (projIcc a b hab _).2 _ (projIcc a b hab _).2]
      have h1 := ofReal_pow_two_mul_le (norm_nonneg _) (kernel_modulus hw hab hL α hd) 10
      calc
        _ ≤ ENNReal.ofReal (modulus K L α.length 2 * dist v.1 v'.1) ^ 10 * gaussianMoment 20 := by gcongr
        _ = ENNReal.ofReal c * ENNReal.ofReal (dist v.1 v'.1) ^ 10 := by
          rw [ENNReal.ofReal_mul (modulus_nonneg K L _ (by norm_num)), ENNReal.ofReal_toReal hfin, mul_pow]
          ring
        _ = _ := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow dist_nonneg]
          congr 2
          rw [show ((4 : ℕ) : ℝ) + 6 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨fun v ω => Y ω ⟨v, mem_univ v⟩, fun v => ContinuousMap.measurable_iff_eval.1 hYm _,
    fun ω => (Y ω).continuous.comp (Continuous.subtype_mk continuous_id _), fun v => hY ⟨v, mem_univ v⟩⟩

private theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

/-- The increment identity for one choice of the parameters. -/
private theorem increment_ae (hw : IsDensity K a b ν w) (hL : b - a ≤ L)
    {ξ : List (Fin 3) → ℝ → Space → Lp ℝ 2 P} (hξ : IsLift hw P ξ) {Y : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ}
    (hm : ∀ α v, Measurable (Y α v)) (hc : ∀ α ω, Continuous fun v => Y α v ω)
    (hY : ∀ α, ∀ r ∈ Icc a b, ∀ z, Y α (glue r z) =ᵐ[P] ξ α r z) (α : List (Fin 3)) (i : Fin 3)
    {r : ℝ} (hr : r ∈ Icc a b) (z : Space) (h : ℝ) :
    ∀ᵐ ω ∂P, Y α (glue r (z + h • unitVec i)) ω - Y α (glue r z) ω =
      ∫ θ in (0 : ℝ)..h, Y (i :: α) (glue r (z + θ • unitVec i)) ω := by
  let f (θ : ℝ) (ω : Ω) := Y (i :: α) (glue r (z + θ • unitVec i)) ω
  have hfc (ω : Ω) : Continuous fun θ => f θ ω :=
    (hc (i :: α) ω).comp (continuous_glue.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))))
  have hfm : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable hfc fun θ => hm _ _
  have hint (β : List (Fin 3)) (z : Space) : Integrable (Y β (glue r z)) P :=
    ((Lp.memLp (ξ β r z)).integrable one_le_two).congr (hY β r hr z).symm
  have hsq (θ : ℝ) : ∫ ω, |f θ ω| ∂P ≤ 1 + size K L (i :: α).length := by
    have hae := hY (i :: α) r hr (z + θ • unitVec i)
    have hs : Integrable (fun ω => ξ (i :: α) r (z + θ • unitVec i) ω ^ 2) P := (Lp.memLp _).integrable_sq
    calc
      _ ≤ ∫ ω, (1 + ξ (i :: α) r (z + θ • unitVec i) ω ^ 2) ∂P := by
        refine integral_mono_ae (hint _ _).abs ((integrable_const 1).add hs) (hae.mono fun ω hω => ?_)
        change |f θ ω| ≤ _
        rw [show f θ ω = _ from hω]
        exact abs_le_one_add_sq _
      _ = 1 + ‖ξ (i :: α) r (z + θ • unitVec i)‖ ^ 2 := by
        rw [integral_add (integrable_const 1) hs, ← real_inner_self_eq_norm_sq, L2.inner_def]
        simp [pow_two]
      _ ≤ _ := by
        rw [hξ.norm _ r hr]
        gcongr
        exact kernel_size hw hL _ hr _
  have : IsFiniteMeasure (volume.restrict (uIoc 0 h)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  have hprod : Integrable (Function.uncurry f) ((volume.restrict (uIoc 0 h)).prod P) := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun θ => hint (i :: α) (z + θ • unitVec i), ?_⟩
    refine (integrable_const (1 + size K L (i :: α).length)).mono'
      (hfm.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hsq θ
  have hI : Integrable (fun ω => ∫ θ in (0 : ℝ)..h, f θ ω) P := by
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hprod.integral_prod_right.smul (if 0 ≤ h then (1 : ℝ) else -1)
  have hdiff : Integrable (fun ω => Y α (glue r (z + h • unitVec i)) ω - Y α (glue r z) ω) P := (hint α _).sub (hint α _)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hdiff hI fun s hs _ => ?_
  let T : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℝ))
  have hT (β : List (Fin 3)) (z : Space) : T (ξ β r z) = ∫ ω in s, Y β (glue r z) ω ∂P := by
    change ⟪indicatorConstLp 2 hs (measure_ne_top P s) (1 : ℝ), ξ β r z⟫_ℝ = _
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (hY β r hr z).symm)
  have hder (θ : ℝ) (_ : θ ∈ uIcc 0 h) : HasDerivAt (fun θ : ℝ => T (ξ α r (z + θ • unitVec i)))
      (T (ξ (i :: α) r (z + θ • unitVec i))) θ := T.hasFDerivAt.comp_hasDerivAt θ (hξ.hasDerivAt α i r hr z θ)
  have hcont : Continuous fun θ : ℝ => T (ξ (i :: α) r (z + θ • unitVec i)) :=
    T.continuous.comp (continuous_iff_continuousAt.2 fun θ => (hξ.hasDerivAt (i :: α) i r hr z θ).continuousAt)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 h)
  simp only [hT, zero_smul, add_zero] at hF
  rw [integral_sub (hint α _).integrableOn (hint α _).integrableOn, ← hF]
  refine intervalIntegral_integral_swap (f := f) (μ := P.restrict s) ?_
  exact hprod.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

omit [IsProbabilityMeasure P] in
/-- The increment identity for all parameters, outside one null set. -/
private theorem increment_ae_all {Y : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ}
    (hc : ∀ α ω, Continuous fun v => Y α v ω)
    (hI : ∀ α i, ∀ r ∈ Icc a b, ∀ (z : Space) (h : ℝ), ∀ᵐ ω ∂P, Y α (glue r (z + h • unitVec i)) ω - Y α (glue r z) ω =
      ∫ θ in (0 : ℝ)..h, Y (i :: α) (glue r (z + θ • unitVec i)) ω) :
    ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, ∀ α i (z : Space) (h : ℝ), Y α (glue r (z + h • unitVec i)) ω - Y α (glue r z) ω =
      ∫ θ in (0 : ℝ)..h, Y (i :: α) (glue r (z + θ • unitVec i)) ω := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc a b × Space × ℝ)
  have : Countable S := hSc.to_subtype
  have he : ∀ᵐ ω ∂P, ∀ α i, ∀ u : S, Y α (glue u.1.1 (u.1.2.1 + u.1.2.2 • unitVec i)) ω - Y α (glue u.1.1 u.1.2.1) ω =
      ∫ θ in (0 : ℝ)..u.1.2.2, Y (i :: α) (glue u.1.1 (u.1.2.1 + θ • unitVec i)) ω :=
    ae_all_iff.2 fun α => ae_all_iff.2 fun i => ae_all_iff.2 fun u => hI α i _ u.1.1.2 _ _
  filter_upwards [he] with ω hω r hr α i z h
  have hr' : Continuous fun u : Icc a b × Space × ℝ => (u.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hl : Continuous fun u : Icc a b × Space × ℝ =>
      Y α (glue u.1 (u.2.1 + u.2.2 • unitVec i)) ω - Y α (glue u.1 u.2.1) ω :=
    ((hc α ω).comp (continuous_glue.comp (hr'.prodMk (continuous_snd.fst.add (continuous_snd.snd.smul continuous_const))))).sub
      ((hc α ω).comp (continuous_glue.comp (hr'.prodMk continuous_snd.fst)))
  have hR : Continuous fun u : Icc a b × Space × ℝ =>
      ∫ θ in (0 : ℝ)..u.2.2, Y (i :: α) (glue u.1 (u.2.1 + θ • unitVec i)) ω := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd.snd
    exact (hc (i :: α) ω).comp (continuous_glue.comp ((hr'.comp continuous_fst).prodMk
      (continuous_fst.snd.fst.add (continuous_snd.smul continuous_const))))
  exact closure_minimal (fun u hu => hω α i ⟨u, hu⟩) (isClosed_eq hl hR) (hSd (⟨r, hr⟩, z, h))

/-- **The continuous derivatives of a given Gaussian process.** -/
public theorem exists_noiseField (hw : IsDensity K a b ν w) (hab : a ≤ b) (hL : b - a ≤ L) {M₀ : Ω → ℝ → Space → ℝ}
    (hG : IsGaussianProcess (fun (i : Icc a b × Space) ω => M₀ ω i.1 i.2) P)
    (h0 : ∀ r ∈ Icc a b, ∀ z, ∫ ω, M₀ ω r z ∂P = 0)
    (hcov : ∀ i j : ℝ × Space, i.1 ∈ Icc a b → j.1 ∈ Icc a b →
      ∫ ω, M₀ ω i.1 i.2 * M₀ ω j.1 j.2 ∂P = spectralNoiseCov ν w b i j) :
    ∃ G : List (Fin 3) → (Fin 4 → ℝ) → Ω → ℝ, IsNoiseField K L a b P G ∧
      ∀ r ∈ Icc a b, ∀ z, ∀ᵐ ω ∂P, G [] (glue r z) ω = M₀ ω r z := by
  obtain ⟨ξ, hξ, hξ0⟩ := exists_lift hw hG h0 hcov
  choose Y hYm hYc hY using exists_version hw hab hL hξ
  have hYr (α : List (Fin 3)) (r : ℝ) (hr : r ∈ Icc a b) (z : Space) : Y α (glue r z) =ᵐ[P] ξ α r z := by
    have h := hY α (glue r z)
    rwa [glue_zero, projIcc_of_mem hab hr, spacePart_glue] at h
  have hall := increment_ae_all hYc fun α i r hr z h => increment_ae hw hL hξ hYm hYc hYr α i hr z h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  have hGY (α : List (Fin 3)) (v : Fin 4 → ℝ) : Nᶜ.indicator (Y α v) =ᵐ[P] Y α v :=
    hae.mono fun ω hω => indicator_of_mem hω _
  have hGξ (α : List (Fin 3)) (v : Fin 4 → ℝ) := (hGY α v).trans (hY α v)
  refine ⟨fun α v => Nᶜ.indicator (Y α v), ⟨fun α v => (hYm α v).indicator hNm.compl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α ω
    by_cases hω : ω ∈ Nᶜ
    · simpa only [indicator_of_mem hω] using hYc α ω
    · simpa only [indicator_of_notMem hω] using continuous_const
  · intro ω r hr α i z h
    by_cases hω : ω ∈ Nᶜ
    · simp only [indicator_of_mem hω]
      exact not_not.1 (fun h' => hω (hN h')) r hr α i z h
    · simp only [indicator_of_notMem hω, sub_zero, intervalIntegral.integral_zero]
  · intro α v n
    refine (lintegral_congr_ae ((hGξ α v).fun_comp fun x => ‖x‖ₑ ^ (2 * n))).trans_le ?_
    refine (hξ.moment α _ (projIcc a b hab (v 0)).2 _ (2 * n)).trans_le ?_
    exact mul_le_mul_left (ofReal_pow_two_mul_le (norm_nonneg _) (kernel_size hw hL α (projIcc a b hab (v 0)).2 _) n) _
  · intro α v v' n D hD
    refine (lintegral_congr_ae (((hGξ α v).sub (hGξ α v')).fun_comp fun x => ‖x‖ₑ ^ (2 * n))).trans_le ?_
    refine (hξ.moment_sub α _ (projIcc a b hab (v 0)).2 _ (projIcc a b hab (v' 0)).2 _ _ (2 * n)).trans_le ?_
    exact mul_le_mul_left (ofReal_pow_two_mul_le (norm_nonneg _) (kernel_modulus hw hab hL α hD) n) _
  · intro r hr z
    exact (hGY [] _).trans ((hYr [] r hr z).trans (hξ0 r hr z))

end Phi44Eps.Proofs.SmoothNoise
