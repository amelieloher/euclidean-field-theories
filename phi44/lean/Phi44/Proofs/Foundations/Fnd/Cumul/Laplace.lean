module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Log-Laplace derivatives for the cumulant identities at paper lines 919 and 1421. -/

open Finset MeasureTheory
open scoped ContDiff Topology

namespace Phi44.Proofs

section Weight

variable {Ω J : Type*} [Fintype J] (Y : J → Ω → ℝ)

private def totalAbs (x : Ω) : ℝ := ∑ j, |Y j x|

private noncomputable def observable (x : Ω) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, Y j x • ContinuousLinearMap.proj j

private theorem observable_apply (x : Ω) (θ : J → ℝ) :
    observable Y x θ = ∑ j, θ j * Y j x := by
  simp only [observable, _root_.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private theorem totalAbs_nonneg (x : Ω) : 0 ≤ totalAbs Y x := sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_le_totalAbs (x : Ω) (j : J) : |Y j x| ≤ totalAbs Y x :=
  single_le_sum (f := fun i => |Y i x|) (fun _ _ => abs_nonneg _) (mem_univ j)

private theorem norm_observable_le (x : Ω) : ‖observable Y x‖ ≤ totalAbs Y x := by
  apply ContinuousLinearMap.opNorm_le_bound _ (totalAbs_nonneg Y x)
  intro θ
  rw [observable_apply, Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |θ j * Y j x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖θ‖ * |Y j x| := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm θ j) (abs_nonneg _)
    _ = _ := by rw [← mul_sum, mul_comm]; rfl

private theorem weight_bound (θ : J → ℝ) (x : Ω) :
    Real.exp (observable Y x θ) ≤ Real.exp (‖θ‖ * totalAbs Y x) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖observable Y x θ‖ := le_abs_self _
    _ ≤ ‖observable Y x‖ * ‖θ‖ := (observable Y x).le_opNorm θ
    _ ≤ totalAbs Y x * ‖θ‖ := mul_le_mul_of_nonneg_right (norm_observable_le Y x) (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem exp_times_pow_bound (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (b : ℝ) :
    Real.exp (b * u) * u ^ n ≤ (n.factorial : ℝ) * Real.exp ((b + 1) * u) := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp u hu n)
  rw [add_mul, one_mul, Real.exp_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rwa [mul_comm] at h) (Real.exp_pos _).le

private theorem pow_bound_integrable [MeasurableSpace Ω] {μ : Measure Ω}
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (θ : J → ℝ) {H : Ω → ℝ} (hH : Measurable H) (n : ℕ)
    (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) (hY : ∀ j, Measurable (Y j)) :
    Integrable (fun x => Real.exp (observable Y x θ) * H x) μ := by
  refine ((hexp (‖θ‖ + 1)).const_mul (n.factorial : ℝ)).mono'
    ((by
      simp only [observable_apply]
      fun_prop : Measurable (fun x => Real.exp (observable Y x θ) * H x))).aestronglyMeasurable ?_
  exact .of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (weight_bound Y θ x) (hB x) (norm_nonneg _)
      (Real.exp_pos _).le).trans (exp_times_pow_bound _ (totalAbs_nonneg Y x) n _)

private theorem norm_prod_bound {ι : Type*} (B : Finset ι) (j : ι → J) (x : Ω) :
    ‖∏ i ∈ B, Y (j i) x‖ ≤ totalAbs Y x ^ #B := by
  rw [norm_prod, ← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => abs_le_totalAbs Y x (j i))

end Weight

section Smooth

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (Y : J → Ω → ℝ)
  (μ : Measure Ω)

private noncomputable def moment (H : Ω → ℝ) (θ : J → ℝ) :=
  ∫ x, Real.exp (observable Y x θ) * H x ∂μ

private theorem moment_derivative
    (hY : ∀ j, Measurable (Y j))
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    {H : Ω → ℝ} (hH : Measurable H) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n)
    (θ : J → ℝ) :
    HasFDerivAt (moment Y μ H)
      (∑ j, moment Y μ (fun x => H x * Y j x) θ • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ)) θ := by
  let D (η : J → ℝ) (x : Ω) :=
    (Real.exp (observable Y x η) * H x) • observable Y x
  have hDm (η : J → ℝ) : AEStronglyMeasurable (D η) μ := by
    apply Measurable.aestronglyMeasurable
    simp only [D, observable]
    fun_prop
  have hdb (η : J → ℝ) (hη : η ∈ Metric.ball θ 1) (x : Ω) :
      ‖D η x‖ ≤ ((n + 1).factorial : ℝ) * Real.exp ((‖θ‖ + 1 + 1) * totalAbs Y x) := by
    have hηb : ‖η‖ ≤ ‖θ‖ + 1 := by
      have hh := Metric.mem_ball.mp hη
      rw [dist_eq_norm] at hh
      calc
        ‖η‖ = ‖(η - θ) + θ‖ := by rw [sub_add_cancel]
        _ ≤ ‖η - θ‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖θ‖ + 1 := by linarith
    have hb := (weight_bound Y η x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hηb (totalAbs_nonneg Y x)))
    rw [show D η x = _ from rfl, norm_smul, norm_mul, Real.norm_eq_abs (Real.exp _),
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp ((‖θ‖ + 1) * totalAbs Y x) * totalAbs Y x ^ n) * totalAbs Y x :=
        mul_le_mul (mul_le_mul hb (hB x) (norm_nonneg _) (Real.exp_pos _).le)
          (norm_observable_le Y x) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg (totalAbs_nonneg Y x) _))
      _ ≤ _ := by
        rw [mul_assoc, ← pow_succ]
        exact exp_times_pow_bound _ (totalAbs_nonneg Y x) (n + 1) _
  have hiD : Integrable (D θ) μ :=
    ((hexp (‖θ‖ + 1 + 1)).const_mul ((n + 1).factorial : ℝ)).mono' (hDm θ)
      (.of_forall fun x => hdb θ (Metric.mem_ball_self zero_lt_one) x)
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun η x => Real.exp (observable Y x η) * H x) (F' := D)
    (Metric.ball_mem_nhds θ zero_lt_one)
    (.of_forall fun η => (pow_bound_integrable Y hexp η hH n hB hY).aestronglyMeasurable)
    (pow_bound_integrable Y hexp θ hH n hB hY) (hDm θ)
    (.of_forall fun x η hη => hdb η hη x)
    ((hexp (‖θ‖ + 1 + 1)).const_mul ((n + 1).factorial : ℝ))
    (.of_forall fun x η _ => by
      have h := ((observable Y x).hasFDerivAt (x := η)).exp.mul_const (H x)
      convert h using 1
      simp [D, smul_smul, mul_comm])
  convert hd using 1
  · rfl
  ext d
  rw [ContinuousLinearMap.integral_apply hiD]
  simp only [_root_.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, moment, D, observable_apply, ← integral_mul_const]
  rw [← integral_finsetSum]
  · congr 1
    funext x
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · intro j _
    apply Integrable.mul_const
    simp_rw [← observable_apply Y]
    refine pow_bound_integrable Y hexp θ (hH.mul (hY j)) (n + 1) (fun x => ?_) hY
    rw [norm_mul, pow_succ]
    exact mul_le_mul (hB x) (abs_le_totalAbs Y x j) (norm_nonneg _) (pow_nonneg (totalAbs_nonneg Y x) _)

private theorem moment_contDiff
    (hY : ∀ j, Measurable (Y j))
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (H : Ω → ℝ) (hH : Measurable H) (n : ℕ) (hB : ∀ x, ‖H x‖ ≤ totalAbs Y x ^ n) :
    ContDiff ℝ ∞ (moment Y μ H) := by
  apply contDiff_infty.mpr
  intro N
  induction N generalizing H n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ =>
      (moment_derivative Y μ hY hexp hH n hB θ).continuousAt)
  | succ N ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun θ => (moment_derivative Y μ hY hexp hH n hB θ).differentiableAt, by simp, ?_⟩
    intro d
    have hf (θ : J → ℝ) :
        fderiv ℝ (moment Y μ H) θ d =
          ∑ j, moment Y μ (fun x => H x * Y j x) θ * d j := by
      rw [(moment_derivative Y μ hY hexp hH n hB θ).fderiv]
      simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    simp_rw [hf]
    apply ContDiff.sum
    intro j _
    have hb (x : Ω) : ‖H x * Y j x‖ ≤ totalAbs Y x ^ (n + 1) := by
      rw [norm_mul, pow_succ]
      exact mul_le_mul (hB x) (abs_le_totalAbs Y x j) (norm_nonneg _) (pow_nonneg (totalAbs_nonneg Y x) _)
    exact (ih _ (hH.mul (hY j)) _ hb).mul contDiff_const

end Smooth

private theorem observable_single {Ω J : Type*} [Fintype J] [DecidableEq J]
    (Y : J → Ω → ℝ) (x : Ω) (j : J) : observable Y x (Pi.single j 1) = Y j x := by
  rw [observable_apply]
  simp [Pi.single_apply, ite_mul]

public theorem logLaplaceCumulant : LogLaplace.cumulant.Stmt := by
  classical
  intro Ω J _ _ _ μ _ Y hμ hY hexp
  have hnz : NeZero μ := ⟨hμ⟩
  let Z := moment Y μ (fun _ => 1)
  let K := fun θ => Real.log (Z θ)
  let ν (θ : J → ℝ) := μ.tilted (observable Y · θ)
  have h1 (x : Ω) : ‖(1 : ℝ)‖ ≤ totalAbs Y x ^ 0 := by simp
  have hi (θ : J → ℝ) : Integrable (fun x => Real.exp (observable Y x θ)) μ := by
    simpa only [mul_one] using pow_bound_integrable Y hexp θ measurable_const 0 h1 hY
  have hp (θ : J → ℝ) : 0 < Z θ := by
    simpa only [Z, moment, mul_one] using integral_exp_pos (hi θ)
  have hK : ContDiff ℝ ∞ K :=
    (moment_contDiff Y μ hY hexp _ measurable_const 0 h1).log (fun θ => (hp θ).ne')
  have htilt (θ : J → ℝ) : μ.tilted (fun x => ∑ j, θ j * Y j x) = ν θ := by
    simp only [ν, observable_apply]
  have hval : (fun θ : J → ℝ => Real.log (∫ x, Real.exp (∑ j, θ j * Y j x) ∂μ)) = K := by
    simp only [K, Z, moment, observable_apply, mul_one]
  rw [hval]
  refine ⟨fun θ => ⟨by simpa only [observable_apply] using hi θ,
    by simpa only [Z, moment, mul_one, observable_apply] using hp θ⟩, hK, ?_⟩
  intro k θ js hk
  rw [htilt]
  refine ⟨?_, ?_⟩
  · intro B
    apply (integrable_tilted_iff (hi θ) _).2
    exact pow_bound_integrable Y hexp θ (Finset.measurable_prod _ (fun j _ => hY (js j)))
      #B (norm_prod_bound Y B js) hY
  have first (θ : J → ℝ) (j : J) :
      fderiv ℝ K θ (Pi.single j 1) = ∫ x, Y j x ∂(ν θ) := by
    have h := (moment_derivative Y μ hY hexp measurable_const 0 h1 θ).log (hp θ).ne'
    rw [h.fderiv, integral_tilted]
    simp only [smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [ν, Z, moment, one_mul, mul_one] at *
    simp_rw [div_eq_inv_mul, mul_assoc, integral_const_mul]
  have hstep (l : ℕ) (hl : 1 ≤ l) (θ : J → ℝ) (j : J) (js : Fin l → J) :
      HasDerivAt (fun t : ℝ => jointCumulant (ν (θ - t • Pi.single j 1)) (fun i => Y (js i)))
        (-jointCumulant (ν θ) (fun i => Y ((Fin.cons j js : Fin (l + 1) → J) i))) 0 := by
    let Φ (t : ℝ) (x : Ω) := -(observable Y x θ) + t * Y j x
    have hΦ (t : ℝ) : Measurable (Φ t) := by
      simp only [Φ, observable_apply]
      fun_prop
    have hΦd (x : Ω) (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) :
        HasDerivWithinAt (fun t => Φ t x) (Y j x) Set.univ s := by
      simpa only [Φ, id_eq, one_mul] using
        (((hasDerivAt_id s).mul_const (Y j x)).const_add (-(observable Y x θ))).hasDerivWithinAt
    have hmaj : ∃ ε > 0, ∀ B : Finset (Fin l), ∃ G : Ω → ℝ, Integrable G μ ∧
        ∀ s ∈ (Set.univ : Set ℝ), |s - 0| < ε → ∀ x,
          Real.exp (-Φ s x) * (1 + |Y j x|) * ∏ i ∈ B, |Y (js i) x| ≤ G x := by
      refine ⟨1, zero_lt_one, fun B => ?_⟩
      let b := ‖θ‖ + 1
      refine ⟨fun x => ((#B).factorial : ℝ) * Real.exp ((b + 1) * totalAbs Y x) +
        ((#B + 1).factorial : ℝ) * Real.exp ((b + 1) * totalAbs Y x),
        ((hexp (b + 1)).const_mul _).add ((hexp (b + 1)).const_mul _), ?_⟩
      intro s _ hs x
      let u := totalAbs Y x
      have hu : 0 ≤ u := totalAbs_nonneg Y x
      have hw : Real.exp (-Φ s x) ≤ Real.exp (b * u) := by
        apply Real.exp_le_exp.mpr
        have hθ : observable Y x θ ≤ ‖θ‖ * u := Real.exp_le_exp.mp (weight_bound Y θ x)
        have hsj : -(s * Y j x) ≤ u := calc
          _ ≤ |s * Y j x| := neg_le_abs _
          _ = |s| * |Y j x| := abs_mul _ _
          _ ≤ 1 * u := mul_le_mul (by simpa only [sub_zero] using hs.le) (abs_le_totalAbs Y x j)
            (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
        change -(-(observable Y x θ) + s * Y j x) ≤ (‖θ‖ + 1) * u
        rw [add_mul, one_mul]
        linarith only [hθ, hsj]
      have hB : (∏ i ∈ B, |Y (js i) x|) ≤ u ^ #B := by
        simpa only [norm_prod, Real.norm_eq_abs] using norm_prod_bound Y B js x
      calc
        _ ≤ Real.exp (b * u) * (1 + u) * u ^ #B := by
          gcongr
          exact abs_le_totalAbs Y x j
        _ = Real.exp (b * u) * u ^ #B + Real.exp (b * u) * u ^ (#B + 1) := by rw [pow_succ]; ring
        _ ≤ _ := add_le_add (exp_times_pow_bound u hu #B b) (exp_times_pow_bound u hu (#B + 1) b)
    have h := (jointCumulantHasDerivWithinAtFamily Ω μ l Φ (fun _ => Y j) (fun i => Y (js i))
      Set.univ 0 hl hμ convex_univ (Set.mem_univ _) hΦ (fun _ => hY j) (fun i => hY (js i))
      hΦd hmaj).2.2.2
    have he (t : ℝ) : (μ.tilted fun x => -Φ t x) = ν (θ - t • Pi.single j 1) := by
      congr 1
      funext x
      rw [map_sub, map_smul, observable_single]
      simp only [Φ, smul_eq_mul]
      ring
    simp_rw [he] at h
    have hc : (Fin.cons (Y j) (fun i => Y (js i)) : Fin (l + 1) → Ω → ℝ) =
        fun i => Y ((Fin.cons j js : Fin (l + 1) → J) i) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    simpa only [zero_smul, sub_zero, hc] using hasDerivWithinAt_univ.mp h
  induction k generalizing θ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [iteratedFDeriv_one_apply, first, jointCumulant_fin_one]
    | succ k =>
      let v (i : Fin (k + 2)) : J → ℝ := Pi.single (js i) 1
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) K) θ :=
        ((hK.iteratedFDeriv_right (m := k + 1) (by simp)).differentiable (by simp)) θ
      change iteratedFDeriv ℝ (k + 2) K θ v = _
      rw [hdiff.iteratedFDeriv_succ_apply_left']
      let tailK := fun η : J → ℝ => iteratedFDeriv ℝ (k + 1) K η (Fin.tail v)
      have hd : HasDerivAt (fun t : ℝ => tailK (θ - t • v 0))
          (fderiv ℝ tailK θ (-v 0)) 0 := by
        have hline : HasDerivAt (fun t : ℝ => θ - t • v 0) (-v 0) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) θ).sub ((hasDerivAt_id (0 : ℝ)).smul_const (v 0))
          exact h.congr_deriv (by rw [one_smul, zero_sub])
        have hdif := hdiff.continuousMultilinear_apply_const (Fin.tail v)
        exact hdif.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hh := hstep (k + 1) (by omega) θ (js 0) (Fin.tail js)
      have htail (η : J → ℝ) :
          tailK η = jointCumulant (ν η) (fun i => Y (Fin.tail js i)) := ih η (Fin.tail js) (by omega)
      simp_rw [htail] at hd
      have he := hd.unique hh
      rw [map_neg, neg_inj, Fin.cons_self_tail] at he
      exact he

end Phi44.Proofs
