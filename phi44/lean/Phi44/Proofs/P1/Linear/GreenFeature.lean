module

public import Phi44.Statements.Foundations.P1b.Dynamics
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian factorisation of the four-dimensional Green kernel

The Green kernel in paper line 155 and the covariance in line 206 admit
a real Gaussian feature representation using a scale and a spatial centre.
-/

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Linear

/-- The spatial profile at scale `u` and centre `z`. -/
@[expose] public noncomputable def greenProfile (u : ℝ) (z x : Space) : ℝ :=
  Real.exp (-(2 * u) * ‖x - z‖ ^ 2)

private theorem norm_sq_complete (x y z : Space) :
    ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 =
      2 * ‖(1 / 2 : ℝ) • (x + y) - z‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
  let m := (1 / 2 : ℝ) • (x + y) - z
  let d := (1 / 2 : ℝ) • (x - y)
  have hx : x - z = m + d := by dsimp [m, d]; module
  have hy : y - z = m - d := by dsimp [m, d]; module
  rw [hx, hy, norm_add_sq_real, norm_sub_sq_real m d]
  change ‖m‖ ^ 2 + 2 * ⟪m, d⟫_ℝ + ‖d‖ ^ 2 + (‖m‖ ^ 2 - 2 * ⟪m, d⟫_ℝ + ‖d‖ ^ 2) =
    2 * ‖m‖ ^ 2 + ‖x - y‖ ^ 2 / 2
  rw [show ‖d‖ = (1 / 2 : ℝ) * ‖x - y‖ by simp [d, norm_smul]]
  ring

/-- The integral over the centre of the product of two Gaussian profiles. -/
public theorem greenProfile_pair_integral {u : ℝ} (hu : 0 < u) (x y : Space) :
    Integrable (fun z : Space => greenProfile u z x * greenProfile u z y) ∧
    (∫ z, greenProfile u z x * greenProfile u z y) =
      (π / (4 * u)) ^ 2 * Real.exp (-u * ‖x - y‖ ^ 2) := by
  let m := (1 / 2 : ℝ) • (x + y)
  let f (z : Space) := Real.exp (-(4 * u) * ‖z‖ ^ 2)
  have hG : Integrable f := by
    have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := ((4 * u : ℝ) : ℂ)) (by simp; positivity) 0 (0 : Space)
    have hnorm : (fun z : Space => ‖Complex.exp
        (-((4 * u : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : Space), z⟫_ℝ : ℂ))‖) = f := by
      funext z
      simp only [f, zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← hnorm]
    exact hh.norm
  have hp : MeasurePreserving (fun z : Space => z - m) volume volume :=
    measurePreserving_add_right volume (-m)
  have he : MeasurableEmbedding (fun z : Space => z - m) :=
    (MeasurableEquiv.subRight m).measurableEmbedding
  have hnorm : ∀ z : Space, greenProfile u z x * greenProfile u z y =
      Real.exp (-u * ‖x - y‖ ^ 2) * f (z - m) := by
    intro z
    rw [greenProfile, greenProfile, ← Real.exp_add]
    dsimp only [f]
    rw [← Real.exp_add, norm_sub_rev z m]
    congr 1
    rw [← mul_add, norm_sq_complete]
    ring
  simp_rw [hnorm]
  refine ⟨((hp.integrable_comp_emb he).mpr hG).const_mul _, ?_⟩
  rw [integral_const_mul, hp.integral_comp he f, mul_comm]
  change (∫ z : Space, Real.exp (-(4 * u) * ‖z‖ ^ 2)) * Real.exp (-u * ‖x - y‖ ^ 2) = _
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin]
  norm_num

/-- Integration of the remaining Gaussian over positive scales gives the inverse square. -/
public theorem greenProfile_scale_integral {x : Space} (hx : x ≠ 0) :
    IntegrableOn (fun u : ℝ => Real.exp (-u * ‖x‖ ^ 2)) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), Real.exp (-u * ‖x‖ ^ 2)) = (‖x‖ ^ 2)⁻¹ := by
  let a := ‖x‖ ^ 2
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr hx) _
  let F (u : ℝ) := -a⁻¹ * Real.exp (-u * a)
  have hd (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (Real.exp (-u * a)) u := by
    have h := ((((hasDerivAt_id u).neg).mul_const a).exp).const_mul (-a⁻¹)
    have hval : -a⁻¹ * (Real.exp (-u * a) * (-1 * a)) = Real.exp (-u * a) := by
      field_simp [ha.ne']
    rw [← hval]
    simpa only [F, Pi.neg_apply, id_eq] using h
  have hl : Tendsto F atTop (𝓝 0) := by
    have h₀ : Tendsto (fun u : ℝ => -u * a) atTop atBot :=
      Tendsto.atBot_mul_const ha tendsto_neg_atTop_atBot
    have h := Real.tendsto_exp_atBot.comp h₀
    simpa only [F, Function.comp_def, mul_zero] using h.const_mul (-a⁻¹)
  have hc : Continuous F := by fun_prop
  have hp (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) : 0 ≤ Real.exp (-u * a) := (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc.continuousWithinAt hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt hd hp hl]
  simp [F, a]

/-- The measure on positive Gaussian scales and their spatial centres. -/
@[expose] public noncomputable def greenFeatureMeasure : Measure (ℝ × Space) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

public noncomputable def greenAtom (ν : ℝ) (x : Space) (p : ℝ × Space) : ℝ :=
  (2 * p.1 / (π ^ 2 * √ν)) * greenProfile p.1 p.2 x

public theorem measurable_greenAtom (ν : ℝ) :
    Measurable (fun p : Space × (ℝ × Space) => greenAtom ν p.1 p.2) := by
  unfold greenAtom greenProfile
  fun_prop

private theorem greenAtom_pair_mass {ν : ℝ} (hν : 0 < ν) {x y : Space} (hxy : x ≠ y) :
    Integrable (fun p => greenAtom ν x p * greenAtom ν y p) greenFeatureMeasure ∧
    (∫ p, greenAtom ν x p * greenAtom ν y p ∂greenFeatureMeasure) =
      (4 * π ^ 2 * ν * ‖x - y‖ ^ 2)⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let c : ℝ := (4 * π ^ 2 * ν)⁻¹
  let F (u : ℝ) (z : Space) := greenAtom ν x (u, z) * greenAtom ν y (u, z)
  have hm : Measurable (uncurry F) := by
    unfold F greenAtom greenProfile uncurry
    fun_prop
  have ha : ∀ᵐ u ∂μ, 0 < u := ae_restrict_mem measurableSet_Ioi
  have hh (u : ℝ) : F u = fun z => (2 * u / (π ^ 2 * √ν)) ^ 2 *
        (greenProfile u z x * greenProfile u z y) := by
    funext z
    unfold F greenAtom
    ring
  have hI (u : ℝ) (hu : 0 < u) : Integrable (F u) := by
    rw [hh]
    exact (greenProfile_pair_integral hu x y).1.const_mul _
  have he (u : ℝ) (hu : 0 < u) :
      (∫ z, F u z) = c * Real.exp (-u * ‖x - y‖ ^ 2) := by
    rw [hh u, integral_const_mul, (greenProfile_pair_integral hu x y).2]
    have hn : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
    unfold c
    field_simp [hu.ne', hν.ne', Real.pi_ne_zero, hn]
    rw [Real.sq_sqrt hν.le]
    ring
  have hc := greenProfile_scale_integral (sub_ne_zero.mpr hxy)
  have hf : Integrable (uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ha.mono hI, (hc.1.const_mul c).congr ?_⟩
    filter_upwards [ha] with u hu
    have h₀ (z : Space) : 0 ≤ F u z := by unfold F greenAtom greenProfile; positivity
    change c * Real.exp (-u * ‖x - y‖ ^ 2) = ∫ z : Space, ‖F u z‖
    simp_rw [Real.norm_of_nonneg (h₀ _)]
    exact (he u hu).symm
  refine ⟨hf, ?_⟩
  change (∫ p, uncurry F p ∂μ.prod volume) = _
  rw [integral_prod _ hf]
  have hEq : (fun u => ∫ z, F u z) =ᵐ[μ] fun u => c * Real.exp (-u * ‖x - y‖ ^ 2) := ha.mono he
  change (∫ u, ∫ z, F u z ∂volume ∂μ) = _
  rw [integral_congr_ae hEq, integral_const_mul, hc.2]
  unfold c
  rw [← mul_inv]

private noncomputable def localInverseSquare : Space → ℝ :=
  (Metric.ball 0 1).indicator (fun z => (‖z‖ ^ 2)⁻¹)

private theorem localInverseSquare_integrable : Integrable localInverseSquare := by
  apply (integrable_indicator_iff measurableSet_ball).2
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
    (by rw [finrank_euclideanSpace_fin]; norm_num) ?_ (by fun_prop)
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg z),
      Real.rpow_two, one_mul]

/-- The spatial Green pairing is absolutely integrable for integrable tests with bounded second test. -/
public theorem green_product_integrable_of_bounds (ν : ℝ) {f h : Space → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hfI : Integrable f) (hhI : Integrable h)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y, ‖h y‖ ≤ M) :
    Integrable (fun p : Space × Space => f p.1 * h p.2 * (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹)
      ((volume : Measure Space).prod volume) := by
  let c := (4 * π ^ 2 * ν)⁻¹
  let G (x y : Space) := |f x| * (M * localInverseSquare (y - x) + |h y|)
  have hloc : Measurable localInverseSquare :=
    (by fun_prop : Measurable (fun z : Space => (‖z‖ ^ 2)⁻¹)).indicator measurableSet_ball
  have hm : Measurable (uncurry G) := by
    unfold G uncurry
    fun_prop
  have hI (x : Space) : Integrable (fun y => localInverseSquare (y - x)) :=
    ((measurePreserving_add_right (volume : Measure Space) (-x)).integrable_comp_emb
      (MeasurableEquiv.subRight x).measurableEmbedding).mpr localInverseSquare_integrable
  have hG : Integrable (uncurry G) ((volume : Measure Space).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => ?_), ?_⟩
    · change Integrable (fun y : Space => |f x| * (M * localInverseSquare (y - x) + |h y|))
      exact (((hI x).const_mul M).add hhI.abs).const_mul _
    have hg (x y : Space) : 0 ≤ G x y := by
      unfold G
      refine mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg hM ?_) (abs_nonneg _))
      exact indicator_nonneg (fun _ _ => by positivity) (y - x)
    change Integrable (fun x : Space => ∫ y : Space, ‖G x y‖)
    simp_rw [Real.norm_of_nonneg (hg _ _)]
    have he (x : Space) : (∫ y, G x y) =
        |f x| * (M * (∫ y, localInverseSquare y) + ∫ y, |h y|) := by
      unfold G
      rw [integral_const_mul, integral_add ((hI x).const_mul M) hhI.abs, integral_const_mul]
      have ht := (measurePreserving_add_right (volume : Measure Space) (-x)).integral_comp
        (MeasurableEquiv.subRight x).measurableEmbedding localInverseSquare
      rw [show (∫ y : Space, localInverseSquare (y - x)) = _ by
        simpa only [sub_eq_add_neg] using ht]
    simp_rw [he]
    exact hfI.abs.mul_const _
  refine (hG.const_mul |c|).mono' (by fun_prop) ?_
  apply ae_of_all
  rintro ⟨x, y⟩
  have hb : |h y| * (‖y - x‖ ^ 2)⁻¹ ≤ M * localInverseSquare (y - x) + |h y| := by
    by_cases hy : y - x ∈ Metric.ball (0 : Space) 1
    · rw [localInverseSquare, indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_right (hbound y) (by positivity)).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · rw [localInverseSquare, indicator_of_notMem hy, mul_zero, zero_add]
      have hdist : 1 ≤ ‖y - x‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hy
      exact mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hdist))
  rw [show (4 * π ^ 2 * ν * ‖x - y‖ ^ 2)⁻¹ = c * (‖y - x‖ ^ 2)⁻¹ by
    dsimp only [c]
    rw [← mul_inv, norm_sub_rev]]
  simp only [uncurry, G, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ (‖y - x‖ ^ 2)⁻¹ by positivity)]
  calc
    |f x| * |h y| * (|c| * (‖y - x‖ ^ 2)⁻¹) = |c| * (|f x| * (|h y| * (‖y - x‖ ^ 2)⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (abs_nonneg _)

/-- Pair the Green kernel features with a test. -/
@[expose] public noncomputable def greenFeature (ν : ℝ) (f : Space → ℝ) (p : ℝ × Space) : ℝ :=
  ∫ x, f x * greenAtom ν x p

public theorem greenFeature_measurable (ν : ℝ) {f : Space → ℝ} (hf : Measurable f) :
    Measurable (greenFeature ν f) := by
  have h : Measurable (fun p : Space × (ℝ × Space) => f p.1 * greenAtom ν p.1 p.2) :=
    (hf.comp measurable_fst).mul (measurable_greenAtom ν)
  exact h.stronglyMeasurable.integral_prod_left'.measurable

private theorem ae_off_diagonal : ∀ᵐ p ∂(volume : Measure Space).prod volume, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun p : Space × Space => p.1 ≠ p.2)
    ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
  apply ae_of_all
  intro x
  rw [ae_iff]
  exact measure_mono_null (fun y hy => (not_not.mp hy).symm) (measure_singleton x)

/-- Fubini's theorem identifies the product of two features with the Green pairing. -/
public theorem greenFeature_pair {ν : ℝ} (hν : 0 < ν) {f h : Space → ℝ}
    (hf : Measurable f) (hh : Measurable h)
    (hi : Integrable (fun p : Space × Space => f p.1 * h p.2 * (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹)
      ((volume : Measure Space).prod volume)) :
    Integrable (fun p => greenFeature ν f p * greenFeature ν h p) greenFeatureMeasure ∧
    (∫ p, greenFeature ν f p * greenFeature ν h p ∂greenFeatureMeasure) =
      ∫ p : Space × Space, f p.1 * h p.2 * (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹
        ∂(volume : Measure Space).prod volume := by
  let _ : SigmaFinite greenFeatureMeasure := by unfold greenFeatureMeasure; infer_instance
  let A (p : Space × Space) (q : ℝ × Space) :=
    (f p.1 * greenAtom ν p.1 q) * (h p.2 * greenAtom ν p.2 q)
  have he (p : Space × Space) (q : ℝ × Space) :
      A p q = (f p.1 * h p.2) * (greenAtom ν p.1 q * greenAtom ν p.2 q) := by unfold A; ring
  have hm : Measurable (uncurry A) := by
    unfold A greenAtom greenProfile uncurry
    fun_prop
  have hintegral :
      (fun p => ∫ q, ‖A p q‖ ∂greenFeatureMeasure) =ᵐ[(volume : Measure Space).prod volume]
        (fun p : Space × Space => ‖f p.1 * h p.2 * (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹‖) := by
    filter_upwards [ae_off_diagonal] with p hp
    have hpos (q : ℝ × Space) : 0 ≤ greenAtom ν p.1 q * greenAtom ν p.2 q := by
      unfold greenAtom greenProfile
      rw [mul_mul_mul_comm, ← sq]
      positivity
    simp only [he, norm_mul]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹)]
    simp_rw [← norm_mul (greenAtom ν p.1 _) (greenAtom ν p.2 _), Real.norm_of_nonneg (hpos _)]
    rw [integral_const_mul, (greenAtom_pair_mass hν hp).2]
  have hprod : Integrable (uncurry A) (volume.prod volume |>.prod greenFeatureMeasure) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_off_diagonal.mono (fun p hp => ?_), hi.norm.congr hintegral.symm⟩
    change Integrable (A p) greenFeatureMeasure
    rw [show A p = (fun q => (f p.1 * h p.2) * (greenAtom ν p.1 q * greenAtom ν p.2 q)) from funext (he p)]
    exact (greenAtom_pair_mass hν hp).1.const_mul _
  have he' (q : ℝ × Space) :
      (∫ p, A p q ∂(volume : Measure Space).prod volume) =
        greenFeature ν f q * greenFeature ν h q :=
    integral_prod_mul (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
      (fun x => f x * greenAtom ν x q) (fun y => h y * greenAtom ν y q)
  refine ⟨hprod.integral_prod_right.congr (ae_of_all _ he'), ?_⟩
  simp_rw [← he']
  rw [← integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards [ae_off_diagonal] with p hp
  simp_rw [he, integral_const_mul, (greenAtom_pair_mass hν hp).2]

/-- Each feature is genuinely square integrable when the Green product is integrable. -/
public theorem greenFeature_memLp_of_product {ν : ℝ} (hν : 0 < ν) {f : Space → ℝ}
    (hf : Measurable f)
    (hi : Integrable (fun p : Space × Space => f p.1 * f p.2 * (4 * π ^ 2 * ν * ‖p.1 - p.2‖ ^ 2)⁻¹)
      ((volume : Measure Space).prod volume)) :
    MemLp (greenFeature ν f) 2 greenFeatureMeasure :=
  (memLp_two_iff_integrable_sq (greenFeature_measurable ν hf).aestronglyMeasurable).mpr
    (by simpa only [pow_two] using (greenFeature_pair hν hf hf hi).1)

/-- The covariance at paper line 206 is the inner product of Gaussian features. -/
public theorem greenFeature_covariance {ν : ℝ} (hν : 0 < ν) (f h : SchwartzTestFn) :
    Integrable (fun p => greenFeature ν f p * greenFeature ν h p) greenFeatureMeasure ∧
    (∫ p, greenFeature ν f p * greenFeature ν h p ∂greenFeatureMeasure) =
      freeFieldCovariance ν f h := by
  have hi := green_product_integrable_of_bounds ν f.continuous.measurable h.continuous.measurable
    f.integrable h.integrable (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) h)
    (h.norm_le_seminorm ℝ)
  obtain ⟨hI, he⟩ := greenFeature_pair hν f.continuous.measurable h.continuous.measurable hi
  refine ⟨hI, ?_⟩
  rw [he, integral_prod _ hi, freeFieldCovariance]
  have hf (x y : Space) :
      f x * h y * (4 * π ^ 2 * ν * ‖x - y‖ ^ 2)⁻¹ =
        ν⁻¹ * (f x * h y / (4 * π ^ 2 * ‖x - y‖ ^ 2)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  change (∫ x : Space, ∫ y : Space, f x * h y * (4 * π ^ 2 * ν * ‖x - y‖ ^ 2)⁻¹) = _
  simp_rw [hf, integral_const_mul]

public theorem greenAtom_nonneg {ν : ℝ} {p : ℝ × Space} (hp : 0 ≤ p.1) (x : Space) :
    0 ≤ greenAtom ν x p := by
  unfold greenAtom greenProfile
  positivity

public theorem greenAtom_le {ν : ℝ} {p : ℝ × Space} (hp : 0 ≤ p.1) (x : Space) :
    greenAtom ν x p ≤ 2 * p.1 / (π ^ 2 * √ν) := by
  unfold greenAtom greenProfile
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))

public theorem greenAtom_mul_integrable {ν : ℝ} {p : ℝ × Space} (hp : 0 ≤ p.1)
    {f : Space → ℝ} (hf : Integrable f) : Integrable (fun x => f x * greenAtom ν x p) := by
  refine hf.mul_bdd (c := 2 * p.1 / (π ^ 2 * √ν)) ((measurable_greenAtom ν).comp (measurable_id.prodMk
    (measurable_const (a := p)))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (greenAtom_nonneg hp x)]
  exact greenAtom_le hp x

end Phi44.Proofs.Linear
