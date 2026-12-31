module

public import KPZ.Defs.Plane
public import KPZ.Proofs.Sec08.MomentKernels.Energy
import KPZ.Proofs.Sec08.Resolvent.ParticleHeat
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Free heat evolution of the particles

The product Gaussian is the free semigroup density in Steps 2 and 3 of the proof of Lemma 8.4.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- Coordinate vectors of the particle space, with the normalization in the form bound. -/
@[expose] public noncomputable def moments_particleDirection {n : ℕ} (a : Fin n × Fin 2) :
    Fin n → Plane := Pi.single a.1 (EuclideanSpace.single a.2 (1 : ℝ))

private noncomputable def moments_particleSq {n : ℕ} (z : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j : Fin 2, (z i j) ^ 2

/-- The product Gaussian heat density. -/
@[expose] public noncomputable def moments_freeHeatDensity {n : ℕ} (s : ℝ) (z : Fin n → Plane) : ℝ :=
  ∏ i, heatKernel s (z i)

private theorem moments_freeHeatDensity_eq {n : ℕ} (s : ℝ) (z : Fin n → Plane) :
    moments_freeHeatDensity s z = ((2 * Real.pi * s)⁻¹) ^ n *
      Real.exp (-(moments_particleSq z) / (2 * s)) := by
  simp only [moments_freeHeatDensity, heatKernel, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, ← Finset.sum_neg_distrib, moments_particleSq,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private theorem moments_direction_eval {n : ℕ} (a : Fin n × Fin 2) (i : Fin n) (j : Fin 2) :
    moments_particleDirection a i j = if (i, j) = a then 1 else 0 := by
  classical
  by_cases hi : i = a.1
  · subst i
    simp [moments_particleDirection, Prod.ext_iff, eq_comm]
  · simp [moments_particleDirection, hi, Pi.single_eq_of_ne, Prod.ext_iff]

private theorem moments_hasLineDerivAt_sq {n : ℕ} (a : Fin n × Fin 2) (z : Fin n → Plane) :
    HasLineDerivAt ℝ moments_particleSq (2 * z a.1 a.2) z (moments_particleDirection a) := by
  classical
  have hc (i : Fin n) (j : Fin 2) :
      HasDerivAt (fun t : ℝ => (z + t • moments_particleDirection a) i j ^ 2)
        (2 * z i j * moments_particleDirection a i j) 0 := by
    have hs := ((hasDerivAt_id (0 : ℝ)).mul_const (moments_particleDirection a i j)).const_add (z i j)
    change HasDerivAt (fun t : ℝ => (z i j + t * moments_particleDirection a i j) ^ 2)
      (2 * z i j * moments_particleDirection a i j) 0
    simpa only [id_eq, zero_mul, add_zero, show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat, one_mul] using hs.fun_pow 2
  change HasDerivAt (fun t : ℝ => moments_particleSq (z + t • moments_particleDirection a))
    (2 * z a.1 a.2) 0
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hc i j
  simpa [moments_particleSq, moments_direction_eval, Prod.ext_iff, ite_and] using h

public theorem moments_heat_contDiff {n : ℕ} (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (moments_freeHeatDensity (n := n) s) := by
  have hc (i : Fin n) (j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → Plane => z i j) :=
    ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (Fin n → Plane) →L[ℝ] Plane)).contDiff
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (moments_particleSq (n := n)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hc i j).pow 2
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => moments_freeHeatDensity s z)
  simp_rw [moments_freeHeatDensity_eq]
  exact contDiff_const.mul (hQ.neg.div_const _).exp

private theorem moments_heat_directional {n : ℕ} (s : ℝ) (a : Fin n × Fin 2)
    (z : Fin n → Plane) :
    fderiv ℝ (moments_freeHeatDensity s) z (moments_particleDirection a) =
      -(z a.1 a.2 / s) * moments_freeHeatDensity s z := by
  rw [← ((moments_heat_contDiff (n := n) s).differentiable (by simp) z).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  have hQ : HasDerivAt (fun t : ℝ => moments_particleSq (z + t • moments_particleDirection a))
      (2 * z a.1 a.2) 0 := moments_hasLineDerivAt_sq a z
  have h := ((hQ.neg.div_const (2 * s)).exp).const_mul
    (((2 * Real.pi * s)⁻¹) ^ n)
  change HasDerivAt (fun t : ℝ => moments_freeHeatDensity s
    (z + t • moments_particleDirection a)) _ 0
  simp_rw [moments_freeHeatDensity_eq]
  simp only [Pi.neg_apply, zero_smul, add_zero] at h
  convert h using 1
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

private theorem moments_heat_second_directional {n : ℕ} (s : ℝ) (a : Fin n × Fin 2)
    (z : Fin n → Plane) :
    fderiv ℝ (fun y => fderiv ℝ (moments_freeHeatDensity s) y (moments_particleDirection a))
      z (moments_particleDirection a) =
      ((z a.1 a.2 / s) ^ 2 - 1 / s) * moments_freeHeatDensity s z := by
  let L : (Fin n → Plane) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a.2 : Plane →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a.1 : (Fin n → Plane) →L[ℝ] Plane)
  have hL : L (moments_particleDirection a) = 1 := by
    change moments_particleDirection a a.1 a.2 = 1
    simp [moments_direction_eval]
  have hL' : ∀ y, L y = y a.1 a.2 := fun _ => rfl
  have hc : HasDerivAt (fun t : ℝ => -(L (z + t • moments_particleDirection a) / s))
      (-(1 / s)) 0 := by
    have h := (L.hasFDerivAt (x := z)).hasLineDerivAt (v := moments_particleDirection a)
    rw [hL] at h
    exact h.div_const s |>.neg
  have hp := ((moments_heat_contDiff (n := n) s).differentiable (by simp) z).hasFDerivAt
  have hp' := hp.hasLineDerivAt (v := moments_particleDirection a)
  rw [moments_heat_directional] at hp'
  have hg := hc.fun_mul hp'
  have hG : DifferentiableAt ℝ
      (fun y => -(y a.1 a.2 / s) * moments_freeHeatDensity s y) z := by
    change DifferentiableAt ℝ (fun y => -(L y / s) * moments_freeHeatDensity s y) z
    have hLD : DifferentiableAt ℝ (fun y => L y) z := L.differentiableAt
    have hPD := hp.differentiableAt
    fun_prop
  simp_rw [moments_heat_directional]
  rw [← hG.lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  change HasDerivAt (fun t : ℝ => -(L (z + t • moments_particleDirection a) / s) *
    moments_freeHeatDensity s (z + t • moments_particleDirection a)) _ 0
  simp only [zero_smul, add_zero, hL'] at hg
  convert hg using 1
  · rfl
  · ring

private theorem moments_heat_laplacian {n : ℕ} (s : ℝ) (z : Fin n → Plane) :
    moments_coordinateLaplacian moments_particleDirection (moments_freeHeatDensity s) z =
      (moments_particleSq z / s ^ 2 - 2 * n / s) * moments_freeHeatDensity s z := by
  simp_rw [moments_coordinateLaplacian, moments_heat_second_directional, ← Finset.sum_mul,
    Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_pow, ← Finset.sum_div, moments_particleSq]
  push_cast
  ring

public theorem moments_freeHeat_hasDerivAt {n : ℕ} {s : ℝ} (hs : 0 < s) (z : Fin n → Plane) :
    HasDerivAt (fun t => moments_freeHeatDensity t z)
      (moments_coordinateLaplacian moments_particleDirection (moments_freeHeatDensity s) z / 2) s := by
  have hik := (hasDerivAt_id s).inv hs.ne'
  have hp := (hik.fun_pow n).const_mul (((2 * Real.pi)⁻¹) ^ n)
  have hq := (hik.const_mul (-(moments_particleSq z) / 2)).exp
  have he (t : ℝ) : moments_freeHeatDensity t z =
      ((2 * Real.pi)⁻¹) ^ n * t⁻¹ ^ n * Real.exp (-(moments_particleSq z) / 2 * t⁻¹) := by
    rw [moments_freeHeatDensity_eq, mul_inv, mul_pow]
    congr 2
    ring
  simp_rw [he, moments_heat_laplacian]
  convert hp.fun_mul hq using 1
  · rfl
  · rw [he]
    change _ = (2 * Real.pi)⁻¹ ^ n * (↑n * s⁻¹ ^ (n - 1) * (-1 / s ^ 2)) *
      Real.exp (-(moments_particleSq z) / 2 * s⁻¹) +
      (2 * Real.pi)⁻¹ ^ n * s⁻¹ ^ n *
        (Real.exp (-(moments_particleSq z) / 2 * s⁻¹) *
          (-(moments_particleSq z) / 2 * (-1 / s ^ 2)))
    rcases n with _ | n
    · simp
      ring
    · rw [Nat.succ_sub_one, pow_succ (s⁻¹)]
      push_cast
      field_simp
      ring

/-- Free heat flow, with the density translated to the starting point. -/
@[expose] public noncomputable def moments_freeHeatFlow {n : ℕ} (f : (Fin n → Plane) → ℝ)
    (s : ℝ) (x : Fin n → Plane) : ℝ :=
  ∫ y, moments_freeHeatDensity s (y - x) * f y

private theorem moments_shifted_laplacian {n : ℕ} (s : ℝ) (x y : Fin n → Plane) :
    moments_coordinateLaplacian moments_particleDirection
      (fun z => moments_freeHeatDensity s (z - x)) y =
    moments_coordinateLaplacian moments_particleDirection (moments_freeHeatDensity s) (y - x) := by
  have H (g : (Fin n → Plane) → ℝ) (hg : Differentiable ℝ g) (z : Fin n → Plane)
      (v : Fin n → Plane) : fderiv ℝ (fun w => g (w - x)) z v = fderiv ℝ g (z - x) v := by
    exact congrArg (fun L : (Fin n → Plane) →L[ℝ] ℝ => L v) <|
      (((hg (z - x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).fderiv.trans
        (ContinuousLinearMap.comp_id _))
  have hd := (moments_heat_contDiff (n := n) s).differentiable (by simp)
  have he (v : Fin n → Plane) : Differentiable ℝ (fun z => fderiv ℝ (moments_freeHeatDensity s) z v) :=
    (((moments_heat_contDiff (n := n) s).contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable (by simp)
  unfold moments_coordinateLaplacian
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [H _ hd, H _ (he (moments_particleDirection a))]

private theorem moments_shifted_energy_transfer {n : ℕ} (s : ℝ) (x : Fin n → Plane)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    (∫ y, moments_coordinateLaplacian moments_particleDirection (moments_freeHeatDensity s)
      (y - x) * f y) =
      ∫ y, moments_freeHeatDensity s (y - x) *
        moments_coordinateLaplacian moments_particleDirection f y := by
  let p (y : Fin n → Plane) := moments_freeHeatDensity s (y - x)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p :=
    (moments_heat_contDiff s).comp (contDiff_id.sub contDiff_const)
  let D (g : (Fin n → Plane) → ℝ) (v : Fin n → Plane) (y : Fin n → Plane) := fderiv ℝ g y v
  have hD (g : (Fin n → Plane) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : Fin n → Plane) :
      ContDiff ℝ (⊤ : ℕ∞) (D g v) :=
    (hg.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := v)))
  simp_rw [← moments_shifted_laplacian s x]
  change (∫ y, moments_coordinateLaplacian moments_particleDirection p y * f y) =
    ∫ y, p y * moments_coordinateLaplacian moments_particleDirection f y
  simp_rw [moments_coordinateLaplacian, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    let v := moments_particleDirection a
    have h₁ := moments_integral_directional_mul (μ := volume) hf hfc (hD p hp v) v
    have h₂ := moments_integral_directional_mul (μ := volume) (hD f hf v)
      (hfc.fderiv_apply ℝ v) hp v
    change (∫ y, D (D p v) v y * f y) = ∫ y, p y * D (D f v) v y
    simp_rw [mul_comm (D (D p v) v _), mul_comm (p _)]
    change (∫ y, f y * D (D p v) v y) = ∫ y, D (D f v) v y * p y
    have he : (∫ y, D f v y * D p v y) = -(∫ y, f y * D (D p v) v y) := h₁
    rw [h₂]
    linarith only [he]
  · intro a _
    exact (hp.continuous.mul (hD _ (hD f hf _) _).continuous).integrable_of_hasCompactSupport
      ((hfc.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_left
  · intro a _
    exact ((hD _ (hD p hp _) _).continuous.mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left

public theorem moments_freeHeatFlow_hasDerivAt {n : ℕ} {s : ℝ} (hs : 0 < s) (x : Fin n → Plane)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    HasDerivAt (fun t => moments_freeHeatFlow f t x)
      (moments_freeHeatFlow (moments_coordinateLaplacian moments_particleDirection f) s x / 2) s := by
  let F (t : ℝ) (y : Fin n → Plane) := moments_freeHeatDensity t (y - x) * f y
  let D (t : ℝ) (y : Fin n → Plane) := moments_coordinateLaplacian moments_particleDirection
    (moments_freeHeatDensity t) (y - x) / 2 * f y
  have hdiff (t : ℝ) (ht : 0 < t) (y : Fin n → Plane) :
      HasDerivAt (fun t => F t y) (D t y) t :=
    (moments_freeHeat_hasDerivAt ht (y - x)).mul_const (f y)
  have hF (t : ℝ) : Continuous (F t) :=
    ((moments_heat_contDiff t).continuous.comp (continuous_id.sub continuous_const)).mul
      hf.continuous
  have hQ : Continuous (moments_particleSq (n := n)) := by
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
    exact (((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).continuous.comp
      (continuous_apply i)).pow 2)
  have hD : ContinuousOn (fun p : ℝ × (Fin n → Plane) => D p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
    simp_rw [D, moments_heat_laplacian, moments_freeHeatDensity_eq]
    have hpos (p : ℝ × (Fin n → Plane)) (hp : p ∈ Ioi (0 : ℝ) ×ˢ univ) : p.1 ≠ 0 :=
      hp.1.ne'
    have hff : Continuous (fun p : ℝ × (Fin n → Plane) => f p.2) :=
      hf.continuous.comp continuous_snd
    have hQs : Continuous (fun p : ℝ × (Fin n → Plane) => moments_particleSq (p.2 - x)) :=
      hQ.comp (continuous_snd.sub continuous_const)
    have hh := continuous_fst.continuousOn (s := Ioi (0 : ℝ) ×ˢ (univ : Set (Fin n → Plane)))
    have hh' : ContinuousOn (fun p : ℝ × (Fin n → Plane) => 2 * Real.pi * p.1)
        (Ioi 0 ×ˢ univ) := continuousOn_const.mul hh
    have hne (p : ℝ × (Fin n → Plane)) (hp : p ∈ Ioi (0 : ℝ) ×ˢ univ) :
        2 * Real.pi * p.1 ≠ 0 := mul_ne_zero (by positivity) (hpos p hp)
    have hconst : ContinuousOn (fun _ : ℝ × (Fin n → Plane) => (2 : ℝ) * n)
        (Ioi 0 ×ˢ univ) := continuousOn_const
    have htwo : ContinuousOn (fun _ : ℝ × (Fin n → Plane) => (2 : ℝ))
        (Ioi 0 ×ˢ univ) := continuousOn_const
    have hfirst := (hQs.continuousOn.div₀ (hh.pow 2) (fun p hp => pow_ne_zero _ (hpos p hp))).sub
      (hconst.div₀ hh hpos)
    have hExp := Real.continuous_exp.comp_continuousOn
      (hQs.continuousOn.neg.div₀ (htwo.mul hh)
        (fun p hp => mul_ne_zero two_ne_zero (hpos p hp)))
    exact ((hfirst.mul (((hh'.inv₀ hne).pow n).mul hExp)).div_const 2).mul hff.continuousOn

  have hK : IsCompact (Icc (s / 2) (2 * s) ×ˢ tsupport f) := isCompact_Icc.prod hfc
  have hsub : Icc (s / 2) (2 * s) ×ˢ tsupport f ⊆ Ioi (0 : ℝ) ×ˢ univ := by
    intro p hp
    have hp' : s / 2 ≤ p.1 := hp.1.1
    exact ⟨show 0 < p.1 by linarith only [hs, hp'], trivial⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hD.mono hsub)
  have hbound : ∀ t ∈ Ioo (s / 2) (2 * s), ∀ y, ‖D t y‖ ≤ (tsupport f).indicator (fun _ => C) y := by
    intro t ht y
    by_cases hy : y ∈ tsupport f
    · rw [indicator_of_mem hy]
      exact hC (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
    · have hzero : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [D, hzero, mul_zero, norm_zero, indicator_of_notMem hy]
      exact le_rfl
  have hDc : Continuous (D s) := by
    simp_rw [D, moments_heat_laplacian]
    have hp : Continuous (fun y : Fin n → Plane => moments_freeHeatDensity s (y - x)) :=
      (moments_heat_contDiff s).continuous.comp (continuous_id.sub continuous_const)
    have hfc' := hf.continuous
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume)
    (Ioo_mem_nhds (by linarith : s / 2 < s) (by linarith : s < 2 * s))
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF s).integrable_of_hasCompactSupport hfc.mul_left) hDc.aestronglyMeasurable
    (ae_of_all _ (fun y t ht => hbound t ht y))
    ((integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (integrableOn_const (C := C) hfc.measure_lt_top.ne))
    (ae_of_all _ (fun y t ht => hdiff t (by linarith [ht.1]) y))
  have hI : (∫ y, D s y) =
      moments_freeHeatFlow (moments_coordinateLaplacian moments_particleDirection f) s x / 2 := by
    simp_rw [D, div_mul_eq_mul_div, integral_div, moments_shifted_energy_transfer s x hf hfc]
    rfl
  have h := hd.2
  rw [hI] at h
  exact h

public theorem moments_freeHeatDensity_nonneg {n : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin n → Plane) :
    0 ≤ moments_freeHeatDensity s y := by
  rw [moments_freeHeatDensity_eq]
  positivity

public theorem moments_freeHeatDensity_lintegral {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    (∫⁻ y : Fin n → Plane, ENNReal.ofReal (moments_freeHeatDensity s (y - x))) = 1 := by
  have he (y : Fin n → Plane) : ENNReal.ofReal (moments_freeHeatDensity s (y - x)) =
      ∏ i, ENNReal.ofReal (heatKernel s (y i - x i)) := by
    unfold moments_freeHeatDensity
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => by
      unfold heatKernel
      positivity
  simp_rw [he]
  exact resolvent_lintegral_particle_heat hs x

public theorem moments_freeHeatDensity_integrable {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    Integrable (fun y : Fin n → Plane => moments_freeHeatDensity s (y - x)) := by
  refine ⟨((moments_heat_contDiff s).continuous.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable, ?_⟩
  simp_rw [HasFiniteIntegral, Real.enorm_of_nonneg (moments_freeHeatDensity_nonneg hs _),
    moments_freeHeatDensity_lintegral hs]
  norm_num

private theorem moments_freeHeatDensity_integral {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    (∫ y : Fin n → Plane, moments_freeHeatDensity s (y - x)) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => moments_freeHeatDensity_nonneg hs (y - x)))
    (moments_freeHeatDensity_integrable hs x).aestronglyMeasurable,
    moments_freeHeatDensity_lintegral hs, ENNReal.toReal_one]

private theorem moments_particle_dim (n : ℕ) :
    Module.finrank ℝ (Fin n → Plane) = 2 * n := by
  simp [Module.finrank_pi_fintype, mul_comm]

private theorem moments_freeHeatDensity_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    (y : Fin n → Plane) :
    moments_freeHeatDensity s (Real.sqrt s • y) = (s ^ n)⁻¹ * moments_freeHeatDensity 1 y := by
  have hQ : moments_particleSq (Real.sqrt s • y) = s * moments_particleSq y := by
    simp_rw [moments_particleSq, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt hs.le, Finset.mul_sum]
  have hE : -(s * moments_particleSq y) / (2 * s) = -moments_particleSq y / (2 * 1) := by
    field_simp
  rw [moments_freeHeatDensity_eq, moments_freeHeatDensity_eq, hQ, hE, mul_inv, mul_pow,
    ← inv_pow, mul_one]
  ring

private theorem moments_freeHeatFlow_scale {n : ℕ} {s : ℝ} (hs : 0 < s)
    (f : (Fin n → Plane) → ℝ) (x : Fin n → Plane) :
    moments_freeHeatFlow f s x =
      ∫ y, moments_freeHeatDensity 1 y * f (x + Real.sqrt s • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → Plane)))
    (fun z => moments_freeHeatDensity s z * f (x + z)) (Real.sqrt s) (hR := Real.sqrt_nonneg s)
  rw [moments_particle_dim, pow_mul, Real.sq_sqrt hs.le] at h
  simp_rw [moments_freeHeatDensity_scale hs, mul_assoc, integral_const_mul, smul_eq_mul] at h
  refine Eq.trans ?_ ((mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hs.ne'))) h).symm
  unfold moments_freeHeatFlow
  rw [← integral_add_left_eq_self _ x]
  simp only [add_sub_cancel_left]

public theorem moments_freeHeatFlow_bound {n : ℕ} {f : (Fin n → Plane) → ℝ}
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) {s : ℝ} (hs : 0 < s)
    (x : Fin n → Plane) :
    ‖moments_freeHeatFlow f s x‖ ≤ C := by
  have hcomp (y : Fin n → Plane) :
      ‖moments_freeHeatDensity s (y - x) * f y‖ ≤ moments_freeHeatDensity s (y - x) * C := by
    rw [norm_mul, Real.norm_of_nonneg (moments_freeHeatDensity_nonneg hs _)]
    exact mul_le_mul_of_nonneg_left (hC y) (moments_freeHeatDensity_nonneg hs _)
  unfold moments_freeHeatFlow
  apply (norm_integral_le_of_norm_le ((moments_freeHeatDensity_integrable hs x).mul_const C)
    (ae_of_all _ hcomp)).trans_eq
  rw [integral_mul_const, moments_freeHeatDensity_integral hs, one_mul]

private theorem moments_freeHeatFlow_tendsto_zero {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : Fin n → Plane) :
    Tendsto (fun s => moments_freeHeatFlow f s x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  let F (s : ℝ) (y : Fin n → Plane) := moments_freeHeatDensity 1 y * f (x + Real.sqrt s • y)
  have hP : Continuous (moments_freeHeatDensity (n := n) 1) := (moments_heat_contDiff 1).continuous
  have hI : Integrable (moments_freeHeatDensity (n := n) 1) := by
    simpa only [sub_zero] using moments_freeHeatDensity_integrable (by norm_num : (0 : ℝ) < 1)
      (0 : Fin n → Plane)
  have hcomp (t : ℝ) (y : Fin n → Plane) : ‖F t y‖ ≤ moments_freeHeatDensity 1 y * C := by
    change ‖moments_freeHeatDensity 1 y * f (x + Real.sqrt t • y)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (moments_freeHeatDensity_nonneg (by norm_num) _)]
    exact mul_le_mul_of_nonneg_left (hC _) (moments_freeHeatDensity_nonneg (by norm_num) _)
  have hcont (y : Fin n → Plane) : Continuous (fun t => F t y) :=
    continuous_const.mul (hf.comp (continuous_const.add (Real.continuous_sqrt.smul continuous_const)))
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] 0) (F := F)
    (f := F 0) (fun y => moments_freeHeatDensity 1 y * C)
    (Eventually.of_forall fun t => by
      have hFt : Continuous (F t) := hP.mul (hf.comp
        (continuous_const.add ((continuous_const (y := Real.sqrt t)).smul continuous_id)))
      exact hFt.aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (hcomp t))
    (hI.mul_const C)
    (ae_of_all _ (fun y => (hcont y).continuousAt.continuousWithinAt))
  have hi : (∫ y, F 0 y) = f x := by
    simp only [F, Real.sqrt_zero, zero_smul, add_zero, integral_mul_const]
    have := moments_freeHeatDensity_integral (by norm_num : (0 : ℝ) < 1) (0 : Fin n → Plane)
    simp only [sub_zero] at this
    rw [this, one_mul]
  rw [hi] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun s hs => (moments_freeHeatFlow_scale hs f x).symm)

/-- The free differential operator with the shift used in the Laplace transform. -/
@[expose] public noncomputable def moments_freeShift {n : ℕ} (lam : ℝ)
    (f : (Fin n → Plane) → ℝ) (y : Fin n → Plane) : ℝ :=
  lam * f y - moments_coordinateLaplacian moments_particleDirection f y / 2

private theorem moments_particleLaplacian_smooth {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (moments_coordinateLaplacian moments_particleDirection f) := by
  have H (F : (Fin n → Plane) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
      (v : Fin n → Plane) : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ F y v) :=
    (hF.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := v)))
  exact ContDiff.sum fun a _ => H _ (H f hf _) _

private theorem moments_particleLaplacian_support {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hfc : HasCompactSupport f) :
    HasCompactSupport (moments_coordinateLaplacian moments_particleDirection f) := by
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro y hy
  by_contra! h
  apply hy
  unfold moments_coordinateLaplacian
  refine Finset.sum_eq_zero fun a _ => ?_
  have hsub := tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := f) (moments_particleDirection a)
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hm => h (hsub hm)), zero_apply]

public theorem moments_freeShift_smooth {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (moments_freeShift lam f) :=
  (contDiff_const.mul hf).sub ((moments_particleLaplacian_smooth hf).div_const _)

public theorem moments_freeShift_support {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hfc : HasCompactSupport f) (lam : ℝ) : HasCompactSupport (moments_freeShift lam f) := by
  let L := moments_coordinateLaplacian moments_particleDirection f
  have hLc : HasCompactSupport L := moments_particleLaplacian_support hfc
  apply HasCompactSupport.of_support_subset_isCompact (hfc.union hLc)
  intro y hy
  by_contra! h
  have h1 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (Or.inl hm))
  have h2 : L y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (Or.inr hm))
  apply hy
  change lam * f y - L y / 2 = 0
  simp only [h1, h2, mul_zero, zero_div, sub_self]

private theorem moments_freeHeatFlow_shift {n : ℕ} {s : ℝ} (lam : ℝ) (x : Fin n → Plane)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    moments_freeHeatFlow (moments_freeShift lam f) s x =
      lam * moments_freeHeatFlow f s x -
        moments_freeHeatFlow (moments_coordinateLaplacian moments_particleDirection f) s x / 2 := by
  let L := moments_coordinateLaplacian moments_particleDirection f
  have hP : Continuous (fun y => moments_freeHeatDensity s (y - x)) :=
    (moments_heat_contDiff s).continuous.comp (continuous_id.sub continuous_const)
  have hfI : Integrable (fun y => moments_freeHeatDensity s (y - x) * f y) :=
    (hP.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hLI : Integrable (fun y => moments_freeHeatDensity s (y - x) * L y) :=
    (hP.mul (moments_particleLaplacian_smooth hf).continuous).integrable_of_hasCompactSupport
      (moments_particleLaplacian_support hfc).mul_left
  change (∫ y, moments_freeHeatDensity s (y - x) * (lam * f y - L y / 2)) = _
  have he (y : Fin n → Plane) : moments_freeHeatDensity s (y - x) * (lam * f y - L y / 2) =
      lam * (moments_freeHeatDensity s (y - x) * f y) -
      (moments_freeHeatDensity s (y - x) * L y) / 2 := by ring
  simp_rw [he]
  rw [integral_sub (hfI.const_mul lam) (hLI.div_const _), integral_const_mul, integral_div]
  rfl

/-- The resolvent applied to the free differential operator recovers the test function. -/
public theorem moments_freeHeatFlow_resolves {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (x : Fin n → Plane) :
    (∫ s in Ioi 0, Real.exp (-lam * s) * moments_freeHeatFlow (moments_freeShift lam f) s x) =
      f x := by
  let g := moments_freeShift lam f
  have hg := moments_freeShift_smooth hf lam
  have hgc := moments_freeShift_support hfc lam
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  let H (s : ℝ) := if s = 0 then f x else Real.exp (-lam * s) * moments_freeHeatFlow f s x
  let G (s : ℝ) := -(Real.exp (-lam * s) * moments_freeHeatFlow g s x)
  have hderiv (s : ℝ) (hs : 0 < s) : HasDerivAt H (G s) s := by
    have he : H =ᶠ[𝓝 s] (fun u => Real.exp (-lam * u) * moments_freeHeatFlow f u x) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact ite_eq_right hu.ne'
    apply HasDerivAt.congr_of_eventuallyEq _ he
    have hflow := moments_freeHeatFlow_shift (s := s) lam x hf hfc
    have h := (((hasDerivAt_id s).const_mul (-lam)).exp).fun_mul
      (moments_freeHeatFlow_hasDerivAt hs x hf hfc)
    change HasDerivAt (fun u => Real.exp (-lam * u) * moments_freeHeatFlow f u x) (G s) s
    convert h using 1
    · rfl
    · simp only [G, g, hflow, id_eq, mul_one]
      ring
  have hcont : ContinuousWithinAt H (Ici 0) 0 := by
    have h : Tendsto (fun u => Real.exp (-lam * u) * moments_freeHeatFlow f u x)
        (𝓝[>] 0) (𝓝 (f x)) := by
      have hex : Continuous (fun u : ℝ => Real.exp (-lam * u)) := by fun_prop
      have hex' : Tendsto (fun u : ℝ => Real.exp (-lam * u)) (𝓝[>] 0) (𝓝 1) := by
        have h0 : ContinuousWithinAt (fun u : ℝ => Real.exp (-lam * u)) (Ioi 0) 0 :=
          hex.continuousAt.continuousWithinAt
        change Tendsto _ _ (𝓝 (Real.exp (-lam * 0))) at h0
        simpa only [mul_zero, Real.exp_zero] using h0
      simpa only [one_mul] using hex'.mul (moments_freeHeatFlow_tendsto_zero hf.continuous hfc x)
    have h' : ContinuousWithinAt H (Ioi 0) 0 := by
      change Tendsto H _ (𝓝 (H 0))
      simp only [H, ↓reduceIte]
      exact h.congr' (eventually_mem_nhdsWithin.mono fun u hu => (ite_eq_right hu.ne').symm)
    have he : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext y
      simp only [mem_Ici, mem_insert_iff, mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
    rw [he]
    exact h'.insert
  have hInt : IntegrableOn G (Ioi 0) := by
    have hCont : ContinuousOn G (Ioi 0) := by
      have hFlow : ContinuousOn (fun s => moments_freeHeatFlow g s x) (Ioi 0) :=
        fun s hs => (moments_freeHeatFlow_hasDerivAt hs x hg hgc).continuousAt.continuousWithinAt
      have hExp : Continuous (fun s : ℝ => Real.exp (-lam * s)) := by fun_prop
      exact (hExp.continuousOn.mul hFlow).neg
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) (0 : ℝ)).mul_const B).mono'
      (hCont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [G, norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (moments_freeHeatFlow_bound hB hs x) (Real.exp_pos _).le
  have htend : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s => Real.exp (-lam * s) * C)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
      simp only [H, ite_eq_right hs.ne', norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (moments_freeHeatFlow_bound hC hs x) (Real.exp_pos _).le
    · simpa only [zero_mul, Function.comp_apply, id_eq] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam))).mul_const C
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hInt htend
  simp only [G, integral_neg, zero_sub, H, ↓reduceIte, neg_inj] at h
  exact h

end KPZ
