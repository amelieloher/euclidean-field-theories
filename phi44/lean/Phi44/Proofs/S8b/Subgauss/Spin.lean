module

public import Phi44.Proofs.S8b.Subgauss.Curvature
public import Phi44.Proofs.S8b.Subgauss.Marginal
public import Phi44.Proofs.S8b.Subgauss.NormStep
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Calculus.MeanValue

/-! Fluctuations and the conditional mean of a single spin (paper line 2502). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Subgauss

private noncomputable def spinV (mass g u : ℝ) (s : ℝ) :=
  32 * (s - u) ^ 2 + mass / 2 * s ^ 2 + g / 4 * s ^ 4

private theorem spin_site_map (mass g u : ℝ) :
    (gibbsLaw (fun z : Unit → ℝ => spinV mass g u (z ()))).map (fun z => z ()) =
      singleSiteFirstPosterior mass g u := by
  let e := MeasurableEquiv.piUnique (fun _ : Unit => ℝ)
  have he := volume_preserving_piUnique (fun _ : Unit => ℝ)
  let f (s : ℝ) := -spinV mass g u s
  change ((volume : Measure (Unit → ℝ)).tilted (f ∘ e)).map e = _
  have hfe : Measurable f := by unfold f spinV; fun_prop
  have hnorm := he.integral_comp e.measurableEmbedding (fun s => Real.exp (f s))
  have heq : f = fun s => -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 := by
    funext s
    unfold f spinV
    ring
  rw [singleSiteFirstPosterior, ← heq]
  ext S hS
  rw [Measure.map_apply e.measurable hS, tilted_apply' _ _ (e.measurable hS), tilted_apply' _ _ hS]
  rw [show (∫ z, Real.exp ((f ∘ e) z)) = ∫ s, Real.exp (f s) from hnorm]
  rw [← he.map_eq]
  exact (setLIntegral_map hS ((hfe.exp.div_const _).ennreal_ofReal) e.measurable).symm

private theorem tilted_add_constant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : X → ℝ) (c : ℝ) :
    μ.tilted (fun x => V x + c) = μ.tilted V := by
  unfold Measure.tilted
  congr 1
  funext x
  simp_rw [Real.exp_add, integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos c).ne']

private theorem spin_hessian {mass g : ℝ} (hm : -1 ≤ mass) (hg : 0 ≤ g) (u : ℝ) :
    HessianGE 63 (fun z : Unit → ℝ => spinV mass g u (z ())) := by
  let L : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let W (z : Unit → ℝ) := spinV mass g u (z ())
  let A (s : ℝ) := 64 * (s - u) + mass * s + g * s ^ 3
  have h₁ (s : ℝ) : HasDerivAt (spinV mass g u) (A s) s := by
    unfold spinV A
    convert ((((hasDerivAt_id s).sub_const u).pow 2).const_mul 32).add
      (((hasDerivAt_id s).pow 2).const_mul (mass / 2)) |>.add
      (((hasDerivAt_id s).pow 4).const_mul (g / 4)) using 1
    · rfl
    · simp [id]; ring
  have h₂ (s : ℝ) : HasDerivAt A (64 + mass + 3 * g * s ^ 2) s := by
    unfold A
    convert (((hasDerivAt_id s).sub_const u).const_mul 64).add
      ((hasDerivAt_id s).const_mul mass) |>.add (((hasDerivAt_id s).pow 3).const_mul g)
      using 1
    · rfl
    · simp [id]; ring
  have hpart : sitePartial () W = fun z => A (z ()) := by
    funext z
    have H := (h₁ (z ())).comp_hasFDerivAt z L.hasFDerivAt
    change (fderiv ℝ (spinV mass g u ∘ ⇑L) z) (Pi.single () 1) = _
    rw [H.fderiv]
    simp [L]
  have hpart₂ (z : Unit → ℝ) :
      sitePartial () (sitePartial () W) z = 64 + mass + 3 * g * (z ()) ^ 2 := by
    rw [hpart]
    have H := (h₂ (z ())).comp_hasFDerivAt z L.hasFDerivAt
    change (fderiv ℝ (A ∘ ⇑L) z) (Pi.single () 1) = _
    rw [H.fderiv]
    simp [L]
  intro z v
  change _ ≤ ∑ i, ∑ j, v i * sitePartial i (sitePartial j W) z * v j
  simp only [Fintype.sum_unique, show (default : Unit) = () from rfl, hpart₂]
  nlinarith only [mul_nonneg (show 0 ≤ 64 + mass + 3 * g * (z ()) ^ 2 - 63 by nlinarith only [hm, mul_nonneg hg (sq_nonneg (z ())) ])
    (sq_nonneg (v ()))]

private theorem spin_screen {W : (Unit → ℝ) → ℝ} (hh : HessianGE 63 W)
    (z v : Unit → ℝ) :
    √(∑ y, v y ^ 4) ≤ (63 : ℝ)⁻¹ * ∑ i, v i * ∑ j, sitePartial i (sitePartial j W) z * v j := by
  have h := hh z v
  simp only [Fintype.sum_unique, show (default : Unit) = () from rfl] at h ⊢
  rw [show v () ^ 4 = (v () ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  linarith only [h, show (63 : ℝ)⁻¹ = 1 / 63 by norm_num]

private theorem spin_point (hBL : BrascampLieb.Stmt) (hSG : SubGaussian.ofTiltedVariance.Stmt)
    {mass g : ℝ} (hm : -1 ≤ mass) (hg : 0 ≤ g) (u : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    eLpNorm' id s (singleSiteFirstPosterior mass g u) ≤ ‖2 * Real.sqrt s + 2 * |u|‖ₑ := by
  let W (u : ℝ) (z : Unit → ℝ) := spinV mass g u (z ())
  let F (z : Unit → ℝ) := z ()
  let ν (u : ℝ) := gibbsLaw (W u)
  have hW (u : ℝ) : ContDiff ℝ 2 (W u) := by unfold W spinV; fun_prop
  have hh (u : ℝ) : HessianGE 63 (W u) := spin_hessian hm hg u
  have hd (u : ℝ) := gibbsLawExpMoments Unit (W u) 63 (by norm_num) (hW u) (hh u)
  let : IsProbabilityMeasure (ν u) := (hd u).2.1
  let mean (u : ℝ) := ∫ z, F z ∂ν u
  have hf : Measurable F := measurable_pi_apply ()
  have hExp (t : ℝ) : Integrable (fun z => Real.exp (t * F z)) (ν 0) := by
    have he (z : Unit → ℝ) : t * F z ≤ |t| * ‖z‖ := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (z ()) ▸ norm_le_pi_norm z ()) (abs_nonneg _))
    apply ((hd 0).2.2 |t|).mono' ((hf.const_mul t).exp.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (he z)
  have hall (t : ℝ) : t ∈ interior (integrableExpSet F (ν 0)) := by
    have he : integrableExpSet F (ν 0) = Set.univ := Set.eq_univ_of_forall hExp
    rw [he, interior_univ]
    trivial
  have htilt (t : ℝ) : (ν 0).tilted (fun z => t * F z) = ν (t / 64) := by
    unfold ν gibbsLaw
    rw [tilted_tilted (hd 0).1.1]
    have he : (fun z => -W 0 z) + (fun z => t * F z) =
        fun z => -W (t / 64) z + 32 * (t / 64) ^ 2 := by
      funext z
      unfold W spinV F
      simp only [Pi.add_apply]
      ring
    rw [he, tilted_add_constant]
  have hder (t : ℝ) : deriv (cgf F (ν 0)) t = mean (t / 64) := by
    rw [← integral_tilted_mul_self (hall t), htilt]
  have hvar (t : ℝ) : deriv (deriv (cgf F (ν 0))) t ≤ (63 : ℝ)⁻¹ := by
    rw [← iteratedDeriv_one (f := cgf F (ν 0)), ← iteratedDeriv_succ,
      ← variance_tilted_mul (hall t), htilt]
    simpa only [sub_zero] using (cond_coordinate_variance hBL (by norm_num : (0 : ℝ) < 63)
      (by norm_num : (0 : ℝ) < (63 : ℝ)⁻¹) (hW _) (hh _) (spin_screen (hh _)) () 0).2
  have hvar₀ (t : ℝ) : 0 ≤ deriv (deriv (cgf F (ν 0))) t := by
    rw [← iteratedDeriv_one (f := cgf F (ν 0)), ← iteratedDeriv_succ, ← variance_tilted_mul (hall t)]
    exact variance_nonneg _ _
  have hm₀ : mean 0 = 0 := by
    let G (z : Unit → ℝ) :=
      (Real.exp (-W 0 z) / ∫ w, Real.exp (-W 0 w)) • F z
    have hEven (z : Unit → ℝ) : W 0 (-z) = W 0 z := by
      unfold W spinV
      simp only [Pi.neg_apply, sub_zero, neg_sq, show ∀ a : ℝ, (-a)^4 = a^4 by intro a; ring]
    have hodd (z : Unit → ℝ) : G (-z) = -G z := by
      simp only [G, hEven, F, Pi.neg_apply, smul_neg]
    have hG := integral_neg_eq_self G (volume : Measure (Unit → ℝ))
    change (∫ z, G (-z)) = ∫ z, G z at hG
    simp_rw [hodd, integral_neg] at hG
    unfold mean ν gibbsLaw
    rw [integral_tilted]
    change (∫ z, G z) = 0
    linarith only [hG]
  have hdd (t : ℝ) : DifferentiableAt ℝ (deriv (cgf F (ν 0))) t :=
    (analyticAt_cgf (hall t)).deriv.differentiableAt
  have hm' : |mean u| ≤ 2 * |u| := by
    have hl := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv (cgf F (ν 0))) (x := 0) (y := 64 * u)
      (fun t _ => hdd t) (fun t _ => by rw [Real.norm_of_nonneg (hvar₀ t)]; exact hvar t)
      (convex_univ (𝕜 := ℝ)) (Set.mem_univ _) (Set.mem_univ _)
    rw [hder, hder, zero_div, hm₀, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64),
      show 64 * u / 64 = u by ring] at hl
    nlinarith only [hl, abs_nonneg u]
  have he := cond_coordinate_exp hBL hSG (by norm_num : (0 : ℝ) < 63)
    (by norm_num : (0 : ℝ) < (63 : ℝ)⁻¹) (hW u) (hh u) (hd u).1 (hd u).2.2 (spin_screen (hh u)) ()
  have hMom := moment_of_exp (μ := ν u) (X := fun z => F z - mean u) (hf.sub measurable_const)
    (ε := 1) zero_lt_one hs (fun t => (he t).1) (fun t => (he t).2.trans (by
      have hh' : Real.exp ((63 : ℝ)⁻¹ * t ^ 2 / 2) ≤ Real.exp (1 * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg t])
      linarith only [hh', Real.exp_nonneg (1 * t ^ 2)]))
  rw [one_mul] at hMom
  unfold eLpNorm'
  rw [← spin_site_map mass g u, lintegral_map (by fun_prop) hf]
  exact norm_uncenter hf (by linarith) (by positivity) hm' hMom

/-- Spin moments follow from the centered one-site estimate and the level-zero bound. -/
public theorem spin_bound (hBL : BrascampLieb.Stmt) (hSG : SubGaussian.ofTiltedVariance.Stmt)
    (hSite : FirstObservationPosterior.site.Stmt) {N : ℕ} [NeZero N]
    {mass g s B : ℝ} (hm : -1 ≤ mass) (hg : 0 < g) (hs : 2 ≤ s) (hB : 0 ≤ B)
    (x : TorusSite N)
    (h : eLpNorm' (fun y : TorusField N => y x) s (firstObservationLaw N mass g) ≤ ENNReal.ofReal B) :
    eLpNorm' (fun z : TorusField N => z x) s (torusGibbs N mass g) ≤
      ENNReal.ofReal (2 * Real.sqrt s + 2 * B) := by
  let ν := firstObservationLaw N mass g
  let κ := firstPosterior N mass g
  let : IsProbabilityMeasure (torusGibbs N mass g) :=
    isProbabilityMeasure_tilted (Phi44.Proofs.firstObservationPosterior N mass g hg).1
  let : IsProbabilityMeasure (noiseLaw N) := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure ν := by unfold ν firstObservationLaw; infer_instance
  have hp (y : TorusField N) :
      eLpNorm' (fun z => z x) s (κ y) ≤ ‖2 * Real.sqrt s + 2 * |y x|‖ₑ := by
    have hh := spin_point hBL hSG hm hg.le (y x) hs
    unfold eLpNorm' at *
    rw [← (hSite.1 N mass g hg y x).2, lintegral_map (by fun_prop) (measurable_pi_apply x)] at hh
    exact hh
  rw [← first_posterior_bind hg]
  have hl := norm_bind (ν := ν) (first_posterior_measurable mass g) (measurable_pi_apply x)
    (show 0 < s by linarith) hp
  refine hl.trans ?_
  simpa only [Fintype.sum_unique, show (default : Unit) = () from rfl] using
    norm_weighted (ν := ν) (F := fun _ : Unit => fun y : TorusField N => y x)
      (fun _ => measurable_pi_apply x) (w := fun _ => 2) (fun _ => by norm_num)
      (by linarith) (D := 2 * Real.sqrt s) (by positivity) hB (fun _ => h)

end Phi44.Proofs.Subgauss
