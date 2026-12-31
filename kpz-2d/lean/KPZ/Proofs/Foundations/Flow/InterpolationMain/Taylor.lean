module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Taylor estimates on the positive orthant

Growth on a segment is bounded in terms of its two endpoints and their
coordinatewise reciprocals. The estimates are uniform as the endpoints vary.
-/

open Set
open scoped Topology

namespace KPZ.Foundations.InterpolationMain

/-- The domain of the mass functional. -/
@[expose] public def positiveOrthant (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ a, 0 < x a}

/-- An envelope for polynomial growth along a segment of positive masses. -/
@[expose] public noncomputable def massEnvelope {k : ℕ} (x y : Fin k → ℝ) : ℝ :=
  1 + ∑ a, (x a + (x a)⁻¹ + y a + (y a)⁻¹)

public theorem isOpen_positiveOrthant (k : ℕ) : IsOpen (positiveOrthant k) := by
  rw [show positiveOrthant k = Set.univ.pi (fun _ : Fin k => Set.Ioi (0 : ℝ)) by
    ext x
    simp [positiveOrthant]]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi

private theorem segment_envelope {k : ℕ} {x y : Fin k → ℝ}
    (hx : x ∈ positiveOrthant k) (hy : y ∈ positiveOrthant k)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let z := x + r • (y - x)
    z ∈ positiveOrthant k ∧ 1 + ∑ a, (z a + (z a)⁻¹) ≤ massEnvelope x y := by
  intro z
  have hb (a : Fin k) : min (x a) (y a) ≤ z a ∧ z a ≤ max (x a) (y a) := by
    change min (x a) (y a) ≤ x a + r * (y a - x a) ∧
      x a + r * (y a - x a) ≤ max (x a) (y a)
    have h₀ := hr.1
    have h₁ := hr.2
    rcases le_total (x a) (y a) with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor <;> nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left h]
      constructor <;> nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
  have hp (a : Fin k) : 0 < z a := (lt_min (hx a) (hy a)).trans_le (hb a).1
  refine ⟨hp, add_le_add_right (Finset.sum_le_sum fun a _ => ?_) 1⟩
  have hzi := inv_anti₀ (lt_min (hx a) (hy a)) (hb a).1
  rcases le_total (x a) (y a) with h | h
  · rw [min_eq_left h] at hzi
    have hza := (hb a).2
    rw [max_eq_right h] at hza
    linarith only [hza, hzi, hx a, inv_pos.mpr (hy a)]
  · rw [min_eq_right h] at hzi
    have hza := (hb a).2
    rw [max_eq_left h] at hza
    linarith only [hza, hzi, hy a, inv_pos.mpr (hx a)]

private theorem affine_iteratedDeriv {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    {x w : Fin k → ℝ} {r : ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ j f (x + r • w)) :
    iteratedDeriv j (fun s : ℝ => f (x + s • w)) r =
      iteratedFDeriv ℝ j f (x + r • w) (fun _ => w) := by
  let L : ℝ →L[ℝ] (Fin k → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have h : ContDiffAt ℝ j (fun y => f (x + y)) (L r) :=
    hf.comp (L r) (show ContDiffAt ℝ j (fun y : Fin k → ℝ => x + y) (L r) by fun_prop)
  obtain ⟨U, hU, hreg⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVU, hV, hrV⟩ := mem_nhds_iff.mp hU
  have hpre : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  change iteratedDeriv j ((fun y => f (x + y)) ∘ L) r = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← iteratedFDerivWithin_of_isOpen j hpre hrV,
    L.iteratedFDerivWithin_comp_right (hreg.mono hVU) hV.uniqueDiffOn hpre.uniqueDiffOn hrV le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen j hV hrV, iteratedFDeriv_comp_add_left]
  simp [L]

/-- The cubic error for the Taylor expansion of a positive mass functional. -/
public theorem mass_taylor {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 f (positiveOrthant k)) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ 3 f z‖ ≤ C * (1 + ∑ a, (z a + (z a)⁻¹)) ^ N)
    {x y : Fin k → ℝ} (hx : x ∈ positiveOrthant k) (hy : y ∈ positiveOrthant k) :
    ‖f y - (f x + fderiv ℝ f x (y - x) +
      (iteratedFDeriv ℝ 2 f x (fun _ => y - x)) / 2)‖ ≤
      C * massEnvelope x y ^ N * ‖y - x‖ ^ 3 := by
  let w := y - x
  let g (r : ℝ) := f (x + r • w)
  let I := Set.Icc (0 : ℝ) 1
  have hreg (r : ℝ) (hr : r ∈ I) : ContDiffAt ℝ 3 f (x + r • w) :=
    hf.contDiffAt ((isOpen_positiveOrthant k).mem_nhds (segment_envelope hx hy hr).1)
  have hgd : ContDiffOn ℝ 3 g I := by
    intro r hr
    exact ((hreg r hr).comp r (show ContDiffAt ℝ 3 (fun s : ℝ => x + s • w) r by
      fun_prop)).contDiffWithinAt
  have hder (j : ℕ) (hj : j ≤ 3) (r : ℝ) (hr : r ∈ I) :
      iteratedDerivWithin j g I r =
        iteratedFDeriv ℝ j f (x + r • w) (fun _ => w) := by
    have hg' : ContDiffAt ℝ j g r := ((hreg r hr).of_le (by exact_mod_cast hj)).comp r
      (by fun_prop)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg' hr]
    exact affine_iteratedDeriv f ((hreg r hr).of_le (by exact_mod_cast hj))
  have hbound (r : ℝ) (hr : r ∈ I) :
      ‖iteratedDerivWithin 3 g I r‖ ≤ C * massEnvelope x y ^ N * ‖w‖ ^ 3 := by
    rw [hder 3 le_rfl r hr]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hb := segment_envelope hx hy hr
    have hnonneg : 0 ≤ 1 + ∑ a, ((x + r • w) a + ((x + r • w) a)⁻¹) := by
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun a _ =>
        add_nonneg (hb.1 a).le (inv_nonneg.mpr (hb.1 a).le))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact (hg _ hb.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hb.2 _) hC)
  have h := taylor_mean_remainder_bound (n := 2) zero_le_one hgd
    (right_mem_Icc.mpr zero_le_one) hbound
  have hzero : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  rw [show taylorWithinEval g 2 I 0 1 =
      f x + fderiv ℝ f x w + (iteratedFDeriv ℝ 2 f x (fun _ => w)) / 2 by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      hder 1 (by decide) 0 hzero, hder 2 (by decide) 0 hzero]
    simp only [g, zero_smul, add_zero, iteratedFDeriv_one_apply]
    norm_num [smul_eq_mul]
    ring] at h
  have hgy : g 1 = f y := by simp [g, w]
  rw [hgy] at h
  refine h.trans ?_
  have hen : 0 ≤ massEnvelope x y := by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun a _ => by
      have hx' := hx a
      have hy' := hy a
      positivity)
  norm_num at ⊢
  exact div_le_self (by positivity) (by norm_num)

/-- A derivative of order at most two has a linear increment bound with the same envelope. -/
public theorem mass_derivative_increment {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 f (positiveOrthant k)) {j : ℕ} (hj : j < 3)
    {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ C * (1 + ∑ a, (z a + (z a)⁻¹)) ^ N)
    {x y : Fin k → ℝ} (hx : x ∈ positiveOrthant k) (hy : y ∈ positiveOrthant k) :
    ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x‖ ≤
      C * massEnvelope x y ^ N * ‖y - x‖ := by
  have hb (z : Fin k → ℝ) (hz : z ∈ segment ℝ x y) :
      z ∈ positiveOrthant k ∧ 1 + ∑ a, (z a + (z a)⁻¹) ≤ massEnvelope x y := by
    rw [segment_eq_image'] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact segment_envelope hx hy hr
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _
    (convex_segment (𝕜 := ℝ) x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · intro z hz
    have h := hf.contDiffAt ((isOpen_positiveOrthant k).mem_nhds (hb z hz).1)
    exact h.differentiableAt_iteratedFDeriv (by exact_mod_cast hj)
  · intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    refine (hg z (hb z hz).1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ?_ (hb z hz).2 _) hC)
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun a _ =>
      add_nonneg ((hb z hz).1 a).le (inv_nonneg.mpr ((hb z hz).1 a).le))

/-- A measurable version of each Taylor coefficient is obtained by extending it by zero. -/
public theorem measurable_mass_derivative {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 f (positiveOrthant k)) {j : ℕ} (hj : j ≤ 3)
    (w : Fin j → Fin k → ℝ) :
    ∃ g : (Fin k → ℝ) → ℝ, Measurable g ∧
      ∀ x ∈ positiveOrthant k, g x = iteratedFDeriv ℝ j f x w := by
  classical
  have ho := isOpen_positiveOrthant k
  let G (x : Fin k → ℝ) := iteratedFDeriv ℝ j f x w
  have hc : ContinuousOn G (positiveOrthant k) := by
    intro x hx
    have h := (hf.contDiffAt (ho.mem_nhds hx)).continuousAt_iteratedFDeriv
      (k := j) (by exact_mod_cast hj)
    exact ((continuous_eval_const w).continuousAt.comp h).continuousWithinAt
  exact ⟨(positiveOrthant k).piecewise G (fun _ => 0),
    hc.measurable_piecewise continuousOn_const ho.measurableSet,
    fun x hx => piecewise_eq_of_mem _ _ _ hx⟩

/-- Expanding a multilinear evaluation in the coordinate basis. -/
public theorem multilinear_coordinates {j k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin k → ℝ) ℝ)
    (w : Fin k → ℝ) :
    L (fun _ => w) = ∑ a : Fin j → Fin k,
      L (fun i => Pi.single (a i) 1) * ∏ i, w (a i) := by
  classical
  have hw : w = ∑ a : Fin k, w a • Pi.single a (1 : ℝ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    _ = L (fun _ => ∑ a : Fin k, w a • Pi.single a (1 : ℝ)) :=
      congrArg L (funext fun _ => hw)
    _ = ∑ a : Fin j → Fin k, L (fun i => w (a i) • Pi.single (a i) (1 : ℝ)) :=
      L.map_sum (fun _ a => w a • Pi.single a 1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [L.map_smul_univ]
      exact mul_comm _ _

end KPZ.Foundations.InterpolationMain
