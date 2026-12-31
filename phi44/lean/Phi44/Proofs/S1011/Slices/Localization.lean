module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Localization by trigonometric tests

Squared trigonometric polynomials test positivity of an integrable symbol
on the dual torus. This uses uniform density of trigonometric polynomials
on the torus (paper, line 3163).
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Phi44.Proofs.Poisson

/-- Angular coordinates, read modulo `2π` in each direction. -/
def angularPoint {d : ℕ} (p : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => ((p i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem measurable_angularPoint {d : ℕ} : Measurable (@angularPoint d) := by
  apply Measurable.of_eval
  intro i
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)

/-- The forward Fourier monomial at an angular wave `p` is `exp(-i p · n)`. -/
theorem mFourier_neg_angularPoint {d : ℕ} (n : (Fin d → ℤ)) (p : Fin d → ℝ) :
    UnitAddTorus.mFourier (-n) (angularPoint p) =
      Complex.exp (-((∑ i, p i * (n i : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Complex.ofReal_sum, ← Finset.sum_neg_distrib,
    Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [angularPoint, fourier_coe_apply]
  simp only [Pi.neg_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The half-open box `[-π, π)^d`. -/
@[expose] public def fourierBox (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ico (-Real.pi) Real.pi

/-- The trigonometric polynomial `∑_y a_y e^{-i u·y}` in dimension `d`. -/
@[expose] public def trigPoly {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ) (u : Fin d → ℝ) : ℂ :=
  a.sum fun y c => c * Complex.exp (-((∑ i, u i * (y i : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The representative in the box of a point of the dual torus. -/
def angularRep {d : ℕ} (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => 2 * Real.pi * ((AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2 : ℝ)) (z i) : ℝ))

public theorem measurableSet_fourierBox (d : ℕ) : MeasurableSet (fourierBox d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem measurable_angularRep (d : ℕ) : Measurable (angularRep (d := d)) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ)
    (-(1 / 2 : ℝ))).measurable.comp (measurable_pi_apply i))).const_mul _

theorem angularRep_angularPoint {d : ℕ} {u : Fin d → ℝ} (hu : u ∈ fourierBox d) :
    angularRep (angularPoint u) = u := by
  funext i
  have hπ : 0 < Real.pi := Real.pi_pos
  have hui := hu i (Set.mem_univ i)
  have hx : u i / (2 * Real.pi) ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [hui.1]
    · rw [div_lt_iff₀ (by positivity)]
      linarith [hui.2]
  simp only [angularRep, angularPoint]
  change 2 * Real.pi * ((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ))
    ((u i / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) : ℝ)) = u i
  rw [AddCircle.equivIco_coe_eq hx]
  field_simp

public theorem continuous_trigPoly {d : ℕ} (a : (Fin d → ℤ) →₀ ℂ) : Continuous (trigPoly a) := by
  unfold trigPoly Finsupp.sum
  fun_prop

/-- The monomials at angular points are the trigonometric characters. -/
theorem span_angularPoint {d : ℕ} (c : (Fin d → ℤ) →₀ ℂ) (u : Fin d → ℝ) :
    (c.sum fun n b => b • UnitAddTorus.mFourier n) (angularPoint u) =
      trigPoly (Finsupp.mapDomain (fun n => -n) c) u := by
  rw [trigPoly, Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ _ _; ring)]
  unfold Finsupp.sum
  rw [ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ContinuousMap.smul_apply, smul_eq_mul]
  congr 1
  have h := mFourier_neg_angularPoint (-n) u
  rw [neg_neg] at h
  rw [h]

section Core

variable {d : ℕ} {f : (Fin d → ℝ) → ℝ}

/-- Step A: continuous nonnegative tests on the dual torus. -/
theorem continuous_test_nonneg (hf : Integrable f (volume.restrict (fourierBox d)))
    (hpos : ∀ a : (Fin d → ℤ) →₀ ℂ,
      0 ≤ ∫ u, ‖trigPoly a u‖ ^ 2 * f u ∂(volume.restrict (fourierBox d)))
    (ψ : C(UnitAddTorus (Fin d), ℝ)) (hψ : ∀ z, 0 ≤ ψ z) :
    0 ≤ ∫ u, ψ (angularPoint u) * f u ∂(volume.restrict (fourierBox d)) := by
  set μ := volume.restrict (fourierBox d)
  set B := ‖ψ‖
  have hψB (z) : ψ z ≤ B := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm z)
  let r : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun z => ((Real.sqrt (ψ z) : ℝ) : ℂ), by fun_prop⟩
  have hr (z) : ‖r z‖ = Real.sqrt (ψ z) := by
    simp only [r, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr2 (z) : ‖r z‖ ^ 2 = ψ z := by rw [hr, Real.sq_sqrt (hψ z)]
  have hrB (z) : ‖r z‖ ≤ Real.sqrt B := by rw [hr]; exact Real.sqrt_le_sqrt (hψB z)
  have hmeas : Measurable (fun u : Fin d → ℝ => angularPoint u) := measurable_angularPoint
  have hint (G : C(UnitAddTorus (Fin d), ℝ)) :
      Integrable (fun u => G (angularPoint u) * f u) μ :=
    hf.bdd_mul (G.continuous.measurable.comp hmeas).aestronglyMeasurable
      (Eventually.of_forall fun u => G.norm_coe_le_norm _)
  set L := ∫ u, |f u| ∂μ
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K := 2 * Real.sqrt B + 1
  have hK : 0 < K := by positivity
  set ε := min 1 (δ / (K * (L + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * K * L ≤ δ := by
    have h1 : ε ≤ δ / (K * (L + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hmem : r ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; exact Submodule.mem_top
  have hmem' : r ∈ closure ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d))) : Set C(UnitAddTorus (Fin d), ℂ))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  obtain ⟨P, hP, hdist⟩ := Metric.mem_closure_iff.1 hmem' ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (SetLike.mem_coe.1 hP)
  set a := Finsupp.mapDomain (fun n => -n) c
  set P := c.sum fun n b => b • UnitAddTorus.mFourier n
  have hPz (z) : ‖P z - r z‖ ≤ ε := by
    have h1 := ContinuousMap.dist_apply_le_dist (f := P) (g := r) z
    rw [dist_eq_norm] at h1
    rw [dist_comm] at hdist
    linarith
  have hdiff (z) : |‖P z‖ ^ 2 - ψ z| ≤ ε * K := by
    rw [← hr2 z]
    have h1 : |‖P z‖ - ‖r z‖| ≤ ε := (abs_norm_sub_norm_le _ _).trans (hPz z)
    have h2 : ‖P z‖ + ‖r z‖ ≤ K := by
      have : ‖P z‖ ≤ ‖r z‖ + ε := by
        have := norm_le_norm_add_norm_sub' (P z) (r z)
        linarith [hPz z]
      linarith [hrB z]
    rw [show ‖P z‖ ^ 2 - ‖r z‖ ^ 2 = (‖P z‖ - ‖r z‖) * (‖P z‖ + ‖r z‖) by ring, abs_mul]
    have h3 : 0 ≤ ‖P z‖ + ‖r z‖ := by positivity
    rw [abs_of_nonneg h3]
    exact mul_le_mul h1 h2 h3 hε.le
  let Q : C(UnitAddTorus (Fin d), ℝ) := ⟨fun z => ‖P z‖ ^ 2, by fun_prop⟩
  have hQ : ∀ u, ‖trigPoly a u‖ ^ 2 = Q (angularPoint u) := fun u => by
    simp only [Q, ContinuousMap.coe_mk, P, span_angularPoint, a]
  have h0 := hpos a
  simp_rw [hQ] at h0
  have hsub : (∫ u, Q (angularPoint u) * f u ∂μ) - ∫ u, ψ (angularPoint u) * f u ∂μ ≤
      ε * K * L := by
    rw [← integral_sub (hint Q) (hint ψ)]
    have : ∫ u, (Q (angularPoint u) * f u - ψ (angularPoint u) * f u) ∂μ ≤
        ∫ u, ε * K * |f u| ∂μ := by
      refine integral_mono ((hint Q).sub (hint ψ)) (hf.abs.const_mul _) fun u => ?_
      have h1 := hdiff (angularPoint u)
      have h2 : Q (angularPoint u) * f u - ψ (angularPoint u) * f u =
          (‖P (angularPoint u)‖ ^ 2 - ψ (angularPoint u)) * f u := by
        simp only [Q, ContinuousMap.coe_mk]; ring
      rw [h2]
      calc (‖P (angularPoint u)‖ ^ 2 - ψ (angularPoint u)) * f u
          ≤ |(‖P (angularPoint u)‖ ^ 2 - ψ (angularPoint u)) * f u| := le_abs_self _
        _ = |‖P (angularPoint u)‖ ^ 2 - ψ (angularPoint u)| * |f u| := abs_mul _ _
        _ ≤ ε * K * |f u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    rwa [integral_const_mul] at this
  linarith

/-- The clamp of a real number to `[0, 1]` is closer to any point of `[0, 1]`. -/
private theorem abs_clamp_sub_le {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y - max 0 (min x 1)| ≤ |y - x| := by
  rcases le_total x 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 x with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · rw [min_eq_right h1, max_eq_right zero_le_one, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

/-- Step B: sets. -/
theorem setIntegral_nonneg_of_trig (hfm : Measurable f)
    (hf : Integrable f (volume.restrict (fourierBox d)))
    (hpos : ∀ a : (Fin d → ℤ) →₀ ℂ,
      0 ≤ ∫ u, ‖trigPoly a u‖ ^ 2 * f u ∂(volume.restrict (fourierBox d)))
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    0 ≤ ∫ u in s, f u ∂(volume.restrict (fourierBox d)) := by
  set μ := volume.restrict (fourierBox d)
  have hmeas : Measurable (fun u : Fin d → ℝ => angularPoint u) := measurable_angularPoint
  set w : (Fin d → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal |f u|
  have hw : Measurable w := (continuous_abs.measurable.comp hfm).ennreal_ofReal
  set ν : Measure (UnitAddTorus (Fin d)) := (μ.withDensity w).map angularPoint
  have hfin : IsFiniteMeasure (μ.withDensity w) := by
    refine isFiniteMeasure_withDensity ?_
    have := hf.abs.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)] at this
    exact this.ne
  have hνfin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  -- the integral against `ν`
  have hν (G : UnitAddTorus (Fin d) → ℝ) (hG : Measurable G) :
      ∫ z, G z ∂ν = ∫ u, |f u| * G (angularPoint u) ∂μ := by
    rw [integral_map hmeas.aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [w, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  set ST := (angularRep (d := d)) ⁻¹' s
  have hST : MeasurableSet ST := measurable_angularRep d hs
  set ind : UnitAddTorus (Fin d) → ℝ := ST.indicator 1
  have hind_meas : Measurable ind := measurable_one.indicator hST
  have hind01 (z) : 0 ≤ ind z ∧ ind z ≤ 1 := by
    by_cases hz : z ∈ ST <;> simp [ind, hz]
  have hind_int : Integrable ind ν :=
    (integrable_const (1 : ℝ)).mono' hind_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hind01 z).1]; exact (hind01 z).2)
  have hind_ang : ∀ᵐ u ∂μ, ind (angularPoint u) = s.indicator 1 u := by
    filter_upwards [ae_restrict_mem (measurableSet_fourierBox d)] with u hu
    by_cases h : u ∈ s <;> simp [ind, ST, Set.indicator, angularRep_angularPoint hu, h]
  have hset : ∫ u in s, f u ∂μ = ∫ u, ind (angularPoint u) * f u ∂μ := by
    rw [← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hind_ang] with u hu
    rw [hu]
    by_cases h : u ∈ s <;> simp [h]
  rw [hset]
  have hint (G : UnitAddTorus (Fin d) → ℝ) (hG : Measurable G) (hb : ∀ z, |G z| ≤ 1) :
      Integrable (fun u => G (angularPoint u) * f u) μ :=
    hf.bdd_mul (hG.comp hmeas).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ψ₀, hψ₀, -⟩ := hind_int.exists_boundedContinuous_integral_sub_le hε
  let ψ : C(UnitAddTorus (Fin d), ℝ) := ⟨fun z => max 0 (min (ψ₀ z) 1), by fun_prop⟩
  have hψ01 (z) : 0 ≤ ψ z ∧ ψ z ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hA := continuous_test_nonneg hf hpos ψ fun z => (hψ01 z).1
  have hψint := hint ψ ψ.continuous.measurable fun z => by
    rw [abs_of_nonneg (hψ01 z).1]; exact (hψ01 z).2
  have hindint := hint ind hind_meas fun z => by
    rw [abs_of_nonneg (hind01 z).1]; exact (hind01 z).2
  have hcl (z) : |ind z - ψ z| ≤ ‖ind z - ψ₀ z‖ := by
    rw [Real.norm_eq_abs]; exact abs_clamp_sub_le (hind01 z).1 (hind01 z).2
  have hmeasD : Measurable (fun z => |ind z - ψ z|) :=
    continuous_abs.measurable.comp (hind_meas.sub ψ.continuous.measurable)
  have hD : ∫ u, |f u| * |ind (angularPoint u) - ψ (angularPoint u)| ∂μ ≤ ε := by
    rw [← hν _ hmeasD]
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ?_ (Eventually.of_forall hcl)) hψ₀
    exact (hind_int.sub ((integrable_const ‖ψ₀‖).mono'
      ψ₀.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => ψ₀.norm_coe_le_norm z))).norm
  have hsub : (∫ u, ψ (angularPoint u) * f u ∂μ) - ∫ u, ind (angularPoint u) * f u ∂μ ≤ ε := by
    rw [← integral_sub hψint hindint]
    refine le_trans (integral_mono (hψint.sub hindint) ?_ fun u => ?_) hD
    · exact (hf.abs.bdd_mul (c := 1) (hmeasD.comp hmeas).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs]
          have h1 := hind01 (angularPoint u)
          have h2 := hψ01 (angularPoint u)
          rw [abs_le]; constructor <;> linarith)).congr
        (Eventually.of_forall fun u => mul_comm _ _)
    · change ψ (angularPoint u) * f u - ind (angularPoint u) * f u ≤
        |f u| * |ind (angularPoint u) - ψ (angularPoint u)|
      rw [← abs_mul]
      calc ψ (angularPoint u) * f u - ind (angularPoint u) * f u
          = -((ind (angularPoint u) - ψ (angularPoint u)) * f u) := by ring
        _ ≤ |(ind (angularPoint u) - ψ (angularPoint u)) * f u| := neg_le_abs _
        _ = _ := by rw [mul_comm]
  linarith

end Core

/-- **Localization.** An integrable real function on the box with `∫ |q̂|² f ≥ 0` for every
trigonometric polynomial `q̂` is nonnegative almost everywhere. -/
public theorem ae_nonneg_of_trig {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f (volume.restrict (fourierBox d)))
    (hpos : ∀ a : (Fin d → ℤ) →₀ ℂ,
      0 ≤ ∫ u, ‖trigPoly a u‖ ^ 2 * f u ∂(volume.restrict (fourierBox d))) :
    ∀ᵐ u ∂(volume.restrict (fourierBox d)), 0 ≤ f u := by
  set μ := volume.restrict (fourierBox d)
  set f' := hf.1.mk f
  have hff' : f =ᵐ[μ] f' := hf.1.ae_eq_mk
  have hf' : Integrable f' μ := hf.congr hff'
  have hpos' : ∀ a : (Fin d → ℤ) →₀ ℂ, 0 ≤ ∫ u, ‖trigPoly a u‖ ^ 2 * f' u ∂μ := fun a => by
    have he : (fun u => ‖trigPoly a u‖ ^ 2 * f' u) =ᵐ[μ] fun u => ‖trigPoly a u‖ ^ 2 * f u :=
      hff'.mono fun u hu => by simp only [hu]
    rw [integral_congr_ae he]
    exact hpos a
  have hm : Measurable f' := hf.1.stronglyMeasurable_mk.measurable
  have h := ae_nonneg_of_forall_setIntegral_nonneg hf' fun s hs _ =>
    setIntegral_nonneg_of_trig hm hf' hpos' hs
  filter_upwards [h, hff'] with u hu hu'
  rw [hu']
  exact hu

/-- **Localization, complex form.** If `∫ |q̂|² Φ` is a nonnegative real number for every
trigonometric polynomial `q̂`, then `Φ` is real and nonnegative almost everywhere. -/
public theorem ae_real_nonneg_of_trig {d : ℕ} {Φ : (Fin d → ℝ) → ℂ}
    (hΦ : Integrable Φ (volume.restrict (fourierBox d)))
    (hpos : ∀ a : (Fin d → ℤ) →₀ ℂ,
      (∫ u, (‖trigPoly a u‖ ^ 2 : ℂ) * Φ u ∂(volume.restrict (fourierBox d))).im = 0 ∧
      0 ≤ (∫ u, (‖trigPoly a u‖ ^ 2 : ℂ) * Φ u ∂(volume.restrict (fourierBox d))).re) :
    ∀ᵐ u ∂(volume.restrict (fourierBox d)), (Φ u).im = 0 ∧ 0 ≤ (Φ u).re := by
  set μ := volume.restrict (fourierBox d)
  have hT (a : (Fin d → ℤ) →₀ ℂ) : Integrable (fun u => (‖trigPoly a u‖ ^ 2 : ℂ) * Φ u) μ := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ u, ‖trigPoly a u‖ ≤ C := by
      refine ⟨a.sum fun _ c => ‖c‖, fun u => ?_⟩
      unfold trigPoly Finsupp.sum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, Complex.norm_exp]
      simp
    refine hΦ.bdd_mul (c := C ^ 2) (((Complex.continuous_ofReal.comp
      (continuous_trigPoly a).norm).pow 2).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u) 2
  have hre (a) : (∫ u, (‖trigPoly a u‖ ^ 2 : ℂ) * Φ u ∂μ).re =
      ∫ u, ‖trigPoly a u‖ ^ 2 * (Φ u).re ∂μ := by
    refine (integral_re (hT a)).symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    change ((‖trigPoly a u‖ ^ 2 : ℂ) * Φ u).re = _
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have him (a) : (∫ u, (‖trigPoly a u‖ ^ 2 : ℂ) * Φ u ∂μ).im =
      ∫ u, ‖trigPoly a u‖ ^ 2 * (Φ u).im ∂μ := by
    refine (integral_im (hT a)).symm.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    change ((‖trigPoly a u‖ ^ 2 : ℂ) * Φ u).im = _
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have h1 := ae_nonneg_of_trig (f := fun u => (Φ u).re) hΦ.re fun a => by
    rw [← hre]; exact (hpos a).2
  have h2 := ae_nonneg_of_trig (f := fun u => (Φ u).im) hΦ.im fun a => by
    rw [← him]; exact (hpos a).1.ge
  have h3 := ae_nonneg_of_trig (f := fun u => -(Φ u).im) hΦ.im.neg fun a => by
    have h := (hpos a).1
    rw [him] at h
    have e : ∫ u, ‖trigPoly a u‖ ^ 2 * -(Φ u).im ∂μ =
        -∫ u, ‖trigPoly a u‖ ^ 2 * (Φ u).im ∂μ := by
      rw [← integral_neg]; simp only [mul_neg]
    rw [e, h, neg_zero]
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
  exact ⟨le_antisymm (by simpa using hu3) hu2, hu1⟩


end Phi44.Proofs.Poisson
