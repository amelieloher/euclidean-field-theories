module

public import Phi44.Proofs.S8b.Shoot.SiteParameter
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44.Proofs.S8b.Shoot.SiteCoupling
import Phi44.Proofs.S8b.Shoot.SiteMarked
import Phi44.Proofs.S8b.Shoot.SiteTaylor
import Phi44.Proofs.S8b.Shoot.GaussianMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Bare-mass derivatives of the site potential in the shooting range.
The quadratic insertion gives the mixed derivatives in lines 2287–2288. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ContDiff

private theorem shooting_quadratic_density_bound {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g)
    (u s : ℝ) :
    -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 ≤ 32 * u ^ 2 - s ^ 2 := by
  have hh := mul_nonneg (show 0 ≤ 1 + mass by linarith only [hmass]) (sq_nonneg s)
  nlinarith only [hh, sq_nonneg (s - 2 * u), sq_nonneg s,
    mul_nonneg hg (show 0 ≤ s ^ 4 by positivity)]

/-- The bare-mass derivative is an actual derivative of the logarithm of
the positive finite site normalizer. -/
public theorem shooting_site_mass_deriv {mass g : ℝ} (hmass : mass ∈ Ioo (-1 : ℝ) 1) (hg : 0 ≤ g)
    (u : ℝ) :
    HasDerivAt (fun m => singleSitePotential m g u)
      (∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior mass g u) mass := by
  let V (m s : ℝ) := -32 * (s - u) ^ 2 - m / 2 * s ^ 2 - g / 4 * s ^ 4
  let F (m s : ℝ) := Real.exp (V m s)
  let W (s : ℝ) := (1 / 2) * s ^ 2
  let F' (m s : ℝ) := (-W s) * F m s
  have hD (m s : ℝ) : HasDerivAt (fun m => F m s) (F' m s) m := by
    have hh := (((hasDerivAt_id m).const_mul (-W s)).const_add
      (-32 * (s - u) ^ 2 - g / 4 * s ^ 4)).exp
    convert hh using 1
    · funext t
      unfold F V W
      simp only [id_eq]
      congr 1
      ring
    · unfold F' F V W
      simp only [id_eq, mul_one]
      rw [mul_comm]
      congr 1
      ring_nf
  have hB (m : ℝ) (hm : -1 ≤ m) (s : ℝ) :
      F m s ≤ Real.exp (32 * u ^ 2) * Real.exp (-(s ^ 2)) := by
    rw [← Real.exp_add, show F m s = Real.exp (V m s) from rfl, Real.exp_le_exp]
    exact shooting_quadratic_density_bound hm hg u s
  have hF : Integrable (F mass) :=
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      (Real.exp (32 * u ^ 2))).mono' (by dsimp [F, V]; fun_prop)
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (show 0 < F mass s from Real.exp_pos _)]
        simpa only [neg_one_mul] using hB mass hmass.1.le s)
  have hneigh : Ioo (-1 : ℝ) 1 ∈ 𝓝 mass := Ioo_mem_nhds hmass.1 hmass.2
  have hmajor : Integrable (fun s : ℝ => (1 / 2 * Real.exp (32 * u ^ 2)) *
      (s ^ 2 * Real.exp (-(s ^ 2)))) := by
    have hh := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 2)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at hh
    simpa only [Real.rpow_natCast, neg_one_mul] using hh.const_mul (1 / 2 * Real.exp (32 * u ^ 2))
  have hme (m : ℝ) : AEStronglyMeasurable (F m) volume := by dsimp [F, V]; fun_prop
  have hme' : AEStronglyMeasurable (F' mass) volume := by dsimp [F', W, F, V]; fun_prop
  have hnorm (s m : ℝ) (hm : m ∈ Ioo (-1 : ℝ) 1) :
      ‖F' m s‖ ≤ (1 / 2 * Real.exp (32 * u ^ 2)) * (s ^ 2 * Real.exp (-(s ^ 2))) := by
    have hi : 0 ≤ W s := by dsimp [W]; positivity
    rw [Real.norm_eq_abs, show F' m s = (-W s) * F m s from rfl, abs_mul, abs_neg,
      abs_of_nonneg hi, abs_of_pos (show 0 < F m s from Real.exp_pos _)]
    calc
      _ ≤ W s * (Real.exp (32 * u ^ 2) * Real.exp (-(s ^ 2))) :=
        mul_le_mul_of_nonneg_left (hB m hm.1.le s) hi
      _ = _ := by dsimp [W]; ring
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hneigh (Eventually.of_forall hme) hF hme' (Eventually.of_forall hnorm)
    hmajor (Eventually.of_forall fun s m _ => hD m s)).2
  have hpos : 0 < ∫ s, F mass s := integral_exp_pos hF
  have hv := (hder.log hpos.ne').neg
  have he : (∫ s, W s ∂singleSiteFirstPosterior mass g u) =
      -(∫ s, F' mass s) / (∫ s, F mass s) := by
    unfold singleSiteFirstPosterior
    rw [integral_tilted, ← integral_neg, ← integral_div]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    change (F mass s / (∫ z, F mass z)) * W s = -(F' mass s) / (∫ z, F mass z)
    dsimp [F']
    ring
  rw [he, neg_div]
  change HasDerivAt (-(fun m => Real.log (∫ s, F m s))) _ _
  exact hv

private theorem shooting_quadratic_cumulant_variation
    (hs : FirstObservationPosterior.site.Stmt) (hc : JointCumulant.hasDerivWithinAt_family.Stmt)
    (k : ℕ) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ}, -1 ≤ mass → 0 < g → g ≤ 1 →
      let P (t : ℝ) := singleSiteFirstPosterior mass t u
      let F := Fin.snoc (fun _ : Fin k => id) (fun s : ℝ => (1 / 2) * s ^ 2)
      |jointCumulant (P g) F - jointCumulant (P 0) F| ≤ C * g * (1 + |u|) ^ 6 := by
  let c : Fin (k + 1) → ℝ := Fin.snoc (fun _ : Fin k => 1) (1 / 2)
  let d : Fin (k + 1) → ℕ := Fin.snoc (fun _ : Fin k => 1) 2
  let c' : Fin (k + 2) → ℝ := Fin.cons (1 / 4) c
  let d' : Fin (k + 2) → ℕ := Fin.cons 4 d
  obtain ⟨C, hC, hbound⟩ :=
    shooting_site_cumulant_monomial_bound (k + 2) (by omega) c' d'
  refine ⟨C, hC, ?_⟩
  intro mass g u hm hg hg₁ P F
  have he : (fun i (s : ℝ) => c i * s ^ d i) = F := by
    funext i s
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [c, d, F, Fin.snoc_last]
    · simp only [c, d, F, Fin.snoc_castSucc, one_mul, pow_one, id_eq]
  let F' : Fin (k + 2) → ℝ → ℝ := Fin.cons (fun s : ℝ => s ^ 4 / 4) F
  have he' : (fun i (s : ℝ) => c' i * s ^ d' i) = F' := by
    funext i s
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c', d', F', Fin.cons_zero]; ring
    · exact congrFun (congrFun he j) s
  have hD (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => jointCumulant (P s) F) (-jointCumulant (P t) F') (Ici 0) t := by
    have hh := (shooting_site_coupling_deriv hc hm ht (l := k + 1) (by omega) c d (u := u)).2
    rw [he] at hh
    exact hh
  have hcont : ContinuousOn (fun s => jointCumulant (P s) F) (Icc 0 g) :=
    fun t ht => (hD t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨t, ht, hSlope⟩ := exists_hasDerivAt_eq_slope (fun s => jointCumulant (P s) F)
    (fun s => -jointCumulant (P s) F') hg hcont fun t ht =>
      (hD t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  rw [sub_zero, eq_div_iff hg.ne'] at hSlope
  have hI := ((hs.1 1 mass t ht.1 (fun _ => u) 0).1)
  have : IsProbabilityMeasure (P t) := isProbabilityMeasure_tilted hI
  have hpow : (∑ i, if d' i = 1 then 0 else d' i) = 6 := by
    rw [Fin.sum_univ_succ]
    simp only [d', Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_castSucc]
    simp [d, Fin.snoc_castSucc, Fin.snoc_last]
  have hb : |jointCumulant (P t) F'| ≤ C * (1 + |u|) ^ 6 := by
    simpa only [he', hpow] using hbound ht.1 (ht.2.le.trans hg₁) hm (u := u)
  rw [← hSlope, abs_mul, abs_neg, abs_of_pos hg]
  exact (mul_le_mul_of_nonneg_right hb hg.le).trans_eq (by ring)

private theorem shooting_site_quadratic_gaussian_mean (hs : FirstObservationPosterior.site.Stmt)
    {mass : ℝ} (hmass : -1 ≤ mass) :
    let θ := (1 + mass / 64)⁻¹
    (fun u => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior mass 0 u) =
      fun u => θ / 128 + (θ ^ 2 / 2 * u ^ 2) := by
  intro θ
  funext u
  have hD : 0 < 64 + mass := by linarith only [hmass]
  have hθ : 0 < 1 + mass / 64 := by linarith only [hmass]
  have hes : 64 * u / (64 + mass) = θ * u := by
    dsimp [θ]
    field_simp [hD.ne', hθ.ne']
  have hev : (64 + mass)⁻¹ = θ / 64 := by
    dsimp [θ]
    field_simp [hD.ne', hθ.ne']
  rw [(hs.2 mass u (by linarith only [hmass])).2, hes, hev, integral_const_mul,
    (shooting_gaussian_moments (θ * u) (Real.toNNReal (θ / 64))).1,
    Real.coe_toNNReal _ (by dsimp [θ]; positivity)]
  ring

/-- The second and third field derivatives of the bare-mass derivative
of the site potential. Their errors are uniform in the observed field. -/
public theorem shooting_site_mass_expansions (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) :
    ∃ C ≥ 0, ∀ {mass g u : ℝ}, mass ∈ Ioo (-1 : ℝ) 1 → 0 < g → g ≤ 1 →
      let θ := (1 + mass / 64)⁻¹
      let f (t : ℝ) := deriv (fun l => singleSitePotential l g t) mass
      |iteratedDeriv 2 f u - θ ^ 2| ≤ C * g * (1 + u ^ 8) ∧
        |iteratedDeriv 3 f u| ≤ C * g * (1 + u ^ 8) := by
  obtain ⟨C₂, hC₂, h₂⟩ := shooting_quadratic_cumulant_variation hs hc 2
  obtain ⟨C₃, hC₃, h₃⟩ := shooting_quadratic_cumulant_variation hs hc 3
  let C := ((64 : ℝ) ^ 2 * C₂ + 64 ^ 3 * C₃)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * 2 ^ 6, by positivity, ?_⟩
  intro mass g u hm hg hg₁ θ f
  let M (t : ℝ) := θ / 128 + (θ ^ 2 / 2 * t ^ 2)
  have hf : f = fun t => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior mass g t :=
    funext fun t => (shooting_site_mass_deriv hm hg.le t).deriv
  have hzero := shooting_site_quadratic_gaussian_mean hs hm.1.le
  have he₂ : iteratedDeriv 2 M u = θ ^ 2 := by
    dsimp only [M]
    rw [iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have he₃ : iteratedDeriv 3 M u = 0 := by
    dsimp only [M]
    rw [iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  have herror (k : ℕ) (D : ℝ)
      (hk : |jointCumulant (singleSiteFirstPosterior mass g u)
          (Fin.snoc (fun _ : Fin k => id) (fun s : ℝ => 1 / 2 * s ^ 2)) -
        jointCumulant (singleSiteFirstPosterior mass 0 u)
          (Fin.snoc (fun _ : Fin k => id) (fun s : ℝ => 1 / 2 * s ^ 2))| ≤ D * g * (1 + |u|) ^ 6)
      (hD : 64 ^ k * D ≤ C) :
      |iteratedDeriv k f u - iteratedDeriv k M u| ≤ C * 2 ^ 6 * g * (1 + u ^ 8) := by
    rw [hf, ← show (fun t => ∫ s, (1 / 2) * s ^ 2 ∂singleSiteFirstPosterior mass 0 t) = M from hzero,
      shooting_site_marked_deriv hc hm.1.le hg.le,
      shooting_site_marked_deriv hc hm.1.le (le_refl 0),
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (64 : ℝ) ^ k)]
    have hweight : (1 + |u|) ^ 6 ≤ 2 ^ 6 * (1 + u ^ 8) := by
      by_cases hu : |u| ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (show 1 + |u| ≤ 2 by linarith only [hu]) 6).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · have hv : 1 ≤ |u| := (lt_of_not_ge hu).le
        calc
          _ ≤ (2 * |u|) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith only [hv]) _
          _ = 2 ^ 6 * |u| ^ 6 := mul_pow ..
          _ ≤ 2 ^ 6 * |u| ^ 8 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by decide)) (by positivity)
          _ ≤ _ := by
            rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ u ^ 8)]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    calc
      _ ≤ 64 ^ k * (D * g * (1 + |u|) ^ 6) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (64 ^ k * D) * g * (1 + |u|) ^ 6 := by ring
      _ ≤ C * g * (1 + |u|) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hg.le) (by positivity)
      _ ≤ C * g * (2 ^ 6 * (1 + u ^ 8)) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hh₂ := herror 2 C₂ (h₂ hm.1.le hg hg₁) (le_add_of_nonneg_right (by positivity))
  have hh₃ := herror 3 C₃ (h₃ hm.1.le hg hg₁) (le_add_of_nonneg_left (by positivity))
  rw [he₂] at hh₂
  rw [he₃, sub_zero] at hh₃
  exact ⟨hh₂, hh₃⟩

end Phi44.Proofs
