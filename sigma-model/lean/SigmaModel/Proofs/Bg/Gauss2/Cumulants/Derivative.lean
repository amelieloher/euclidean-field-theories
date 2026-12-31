module

public import SigmaModel.Statements.Bg.Gauss2.Cumulants
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.LaplaceMoments
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Mixed derivatives of the log-Laplace transform

`JointCumulantDerivative` at L6514–6519 and L6542–6547.
The normalized moment differentiation follows the formalization of the four-dimensional model,
`lean/Phi44/Proofs/Foundations/Fnd/Cumul/Laplace.lean`.

-/

public section

open Finset MeasureTheory
open scoped Topology

namespace SigmaModel.Bg

open Cumulants

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  (X : J → Ω → ℂ) (μ : Measure Ω) [IsProbabilityMeasure μ]

private abbrev laplace := laplaceMoment X μ (fun _ => 1)

omit [DecidableEq J] in
private theorem laplace_zero : laplace X μ 0 = 1 := by
  simp [laplaceMoment]

omit [DecidableEq J] in
private theorem laplace_norm_sub_one {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ j, Measurable (X j)) (hXB : ∀ j x, ‖X j x‖ ≤ B) (t : J → ℂ)
    (ht : ‖t‖ < 1 / (2 * ((Fintype.card J : ℝ) * B + 1))) :
    ‖laplace X μ t - 1‖ < 1 := by
  let C := (Fintype.card J : ℝ) * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht' := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp ht
  have hCt : 2 * (C * ‖t‖) < 1 := by nlinarith [norm_nonneg t]
  have hsum (x : Ω) : ‖∑ j, t j * X j x‖ ≤ C * ‖t‖ := by
    calc
      _ ≤ ∑ j, ‖t j * X j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j : J, ‖t‖ * B := by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm t j) (hXB j x) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [C, mul_left_comm, mul_comm, mul_assoc]
  have hI : Integrable (fun x => Complex.exp (∑ j, t j * X j x)) μ := by
    simpa only [mul_one] using
      laplaceMoment_integrable X μ hX hB hXB measurable_const (A := 1)
        (fun _ => norm_one.le) t
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (.of_forall fun x =>
      (Complex.norm_exp_sub_one_le ((hsum x).trans (by linarith))).trans
        (mul_le_mul_of_nonneg_left (hsum x) zero_le_two))
  calc
    _ = ‖∫ x, Complex.exp (∑ j, t j * X j x) - 1 ∂μ‖ := by
      rw [integral_sub hI (integrable_const _)]
      simp [laplaceMoment]
    _ ≤ 2 * (C * ‖t‖) := by simpa using h
    _ < 1 := hCt

omit [DecidableEq J] in
private theorem hasDerivAt_line (t d : J → ℂ) :
    HasDerivAt (fun z : ℂ => t + z • d) d 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const (𝕜' := ℂ) d).const_add t

private theorem laplaceMoment_axis {B A : ℝ} (hB : 0 ≤ B)
    (hX : ∀ j, Measurable (X j)) (hXB : ∀ j x, ‖X j x‖ ≤ B)
    {G : Ω → ℂ} (hG : Measurable G) (hGA : ∀ x, ‖G x‖ ≤ A) (t : J → ℂ) (j : J) :
    HasDerivAt (fun z : ℂ => laplaceMoment X μ G (t + z • Pi.single j 1))
      (laplaceMoment X μ (fun x => G x * X j x) t) 0 := by
  have h := (laplaceMoment_hasFDerivAt X μ hX hB hXB hG hGA t).comp_hasDerivAt_of_eq
    0 (hasDerivAt_line t (Pi.single j 1)) (by simp)
  simpa only [Function.comp_def, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    using h

private def normalized {I : Type*} (a : I → J) (t : J → ℂ) (s : Finset I) : ℂ :=
  laplaceMoment X μ (fun x => ∏ i ∈ s, X (a i) x) t / laplace X μ t

private theorem normalized_axis {I : Type*} [DecidableEq I] (a : I → J)
    {B : ℝ} (hB : 0 ≤ B) (hX : ∀ j, Measurable (X j)) (hXB : ∀ j x, ‖X j x‖ ≤ B)
    (t : J → ℂ) (ht : laplace X μ t ≠ 0) {i : I} {s : Finset I} (hi : i ∉ s) :
    HasDerivAt (fun z : ℂ => normalized X μ a (t + z • Pi.single (a i) 1) s)
      (normalized X μ a t (insert i s) -
        normalized X μ a t {i} * normalized X μ a t s) 0 := by
  have hprod (x : Ω) : ‖∏ j ∈ s, X (a j) x‖ ≤ B ^ s.card := by
    rw [norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hXB (a j) x)
  have hnum := laplaceMoment_axis X μ hB hX hXB
    (Finset.measurable_prod s (fun j _ => hX (a j))) hprod t (a i)
  have hden := laplaceMoment_axis X μ hB hX hXB measurable_const
    (A := 1) (fun _ => norm_one.le) t (a i)
  have h := hnum.div hden (by simpa only [zero_smul, add_zero] using ht)
  refine h.congr_deriv ?_
  simp only [normalized, zero_smul, add_zero, prod_insert hi, prod_singleton, one_mul]
  have he : (fun x => X (a i) x * ∏ j ∈ s, X (a j) x) =
      fun x => (∏ j ∈ s, X (a j) x) * X (a i) x := funext fun _ => mul_comm _ _
  rw [he]
  field_simp

private theorem logLaplace_axis {B : ℝ} (hB : 0 ≤ B) (hX : ∀ j, Measurable (X j))
    (hXB : ∀ j x, ‖X j x‖ ≤ B) (t : J → ℂ) (ht : laplace X μ t ∈ Complex.slitPlane)
    (j : J) :
    HasDerivAt (fun z : ℂ => Complex.log (laplace X μ (t + z • Pi.single j 1)))
      (normalized X μ (fun _ : Unit => j) t {()}) 0 := by
  have hi := laplaceMoment_axis X μ hB hX hXB measurable_const
    (A := 1) (fun _ => norm_one.le) t j
  have h := (Complex.hasDerivAt_log (z := laplace X μ t) ht).comp_of_eq 0 hi (by simp)
  simpa only [normalized, prod_singleton, one_mul, div_eq_inv_mul, Function.comp_def] using h

private theorem cumulant_axis {B : ℝ} (hB : 0 ≤ B) (hX : ∀ j, Measurable (X j))
    (hXB : ∀ j x, ‖X j x‖ ≤ B) {m : ℕ} (hm : 0 < m) (a : Fin (m + 1) → J)
    (t : J → ℂ) (ht : laplace X μ t ≠ 0) :
    HasDerivAt
      (fun z : ℂ => subsetCumulant
        (normalized X μ (Fin.tail a) (t + z • Pi.single (a 0) 1)) univ)
      (subsetCumulant (normalized X μ a t) univ) 0 := by
  let S := (univ : Finset (Fin m)).map (Fin.succEmb m)
  have hS : (0 : Fin (m + 1)) ∉ S := by simp [S]
  have hS' : S.Nonempty := ⟨Fin.succ ⟨0, hm⟩, by simp [S]⟩
  have hfull : insert 0 S = univ := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp [S]
  have h := hasDerivAt_partitionSum
    (m := fun z => normalized X μ a (t + z • Pi.single (a 0) 1))
    (M := normalized X μ a t) hS hS'
    (fun b _ => by simp) (fun _ hb => normalized_axis X μ a hB hX hXB t ht (fun hz => hS (hb hz)))
  change HasDerivAt
    (fun z : ℂ => subsetCumulant (normalized X μ a (t + z • Pi.single (a 0) 1)) S)
    (subsetCumulant (normalized X μ a t) (insert 0 S)) 0 at h
  rw [hfull] at h
  have hn (u : J → ℂ) (s : Finset (Fin m)) :
      normalized X μ a u (s.map (Fin.succEmb m)) = normalized X μ (Fin.tail a) u s := by
    have hp (x : Ω) : (∏ i ∈ s.map (Fin.succEmb m), X (a i) x) =
        ∏ i ∈ s, X (Fin.tail a i) x := prod_map s (Fin.succEmb m) (fun i => X (a i) x)
    simp only [normalized, hp]
  simpa only [S, subsetCumulant_map, hn] using h

private theorem mixedDerivative {B r : ℝ} (hB : 0 ≤ B) (hX : ∀ j, Measurable (X j))
    (hXB : ∀ j x, ‖X j x‖ ≤ B)
    (hslit : ∀ t ∈ Metric.ball (0 : J → ℂ) r, laplace X μ t ∈ Complex.slitPlane)
    (hlog : ∀ t ∈ Metric.ball (0 : J → ℂ) r,
      ContDiffAt ℂ ((⊤ : ENat) : WithTop ENat) (fun s => Complex.log (laplace X μ s)) t)
    (m : ℕ) (hm : 0 < m) (a : Fin m → J) (t : J → ℂ) (ht : t ∈ Metric.ball 0 r) :
    iteratedFDeriv ℂ m (fun s => Complex.log (laplace X μ s)) t
      (fun i => Pi.single (a i) 1) = subsetCumulant (normalized X μ a t) univ := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    let v (i : Fin (m + 1)) : J → ℂ := Pi.single (a i) 1
    let K := fun s => Complex.log (laplace X μ s)
    change iteratedFDeriv ℂ (m + 1) K t v = _
    cases m with
    | zero =>
      rw [iteratedFDeriv_one_apply]
      have hd := ((hlog t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 (hasDerivAt_line t (v 0)) (by simp)
      have he := hd.unique (logLaplace_axis X μ hB hX hXB t (hslit t ht) (a 0))
      rw [he, show (univ : Finset (Fin 1)) = {0} from Finset.univ_unique,
        subsetCumulant_singleton]
      simp [normalized]
    | succ m =>
      have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ (m + 1) K) t :=
        ((hlog t ht).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp)
      rw [hd.iteratedFDeriv_succ_apply_left']
      have hline := hasDerivAt_line t (v 0)
      have h := (hd.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hline (by simp)
      have ht' : t + (0 : ℂ) • v 0 ∈ Metric.ball 0 r := by simpa using ht
      have hnear : ∀ᶠ z : ℂ in 𝓝 0, t + z • v 0 ∈ Metric.ball 0 r :=
        hline.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds ht')
      have he : (fun z : ℂ => iteratedFDeriv ℂ (m + 1) K (t + z • v 0) (Fin.tail v))
          =ᶠ[𝓝 0] (fun z : ℂ =>
            subsetCumulant (normalized X μ (Fin.tail a) (t + z • v 0)) univ) := by
        filter_upwards [hnear] with z hz
        exact ih (by omega) (Fin.tail a) _ hz
      exact (he.hasDerivAt_iff.mp h).unique
        (cumulant_axis X μ hB hX hXB (by omega) a t (Complex.slitPlane_ne_zero (hslit t ht)))

theorem JointCumulantDerivative.proof : JointCumulantDerivative.Stmt := by
  intro k B hB
  let r := 1 / (2 * ((k : ℝ) * B + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro Ω J _ _ _ μ _ X hk hX hXB
  have hi (t : J → ℂ) : Integrable (fun x => Complex.exp (∑ j, t j * X j x)) μ := by
    simpa only [mul_one] using laplaceMoment_integrable X μ hX hB hXB measurable_const
      (A := 1) (fun _ => norm_one.le) t
  have hb (t : J → ℂ) (ht : ‖t‖ < r) : ‖laplace X μ t - 1‖ < 1 :=
    laplace_norm_sub_one X μ hB hX hXB t (by rwa [hk])
  have hs (t : J → ℂ) (ht : t ∈ Metric.ball 0 r) : laplace X μ t ∈ Complex.slitPlane := by
    have h := Complex.mem_slitPlane_of_norm_lt_one (hb t (by simpa using ht))
    rwa [show 1 + (laplace X μ t - 1) = laplace X μ t by ring] at h
  have hM := laplaceMoment_contDiff X μ hX hB hXB _ measurable_const 1 (fun _ => norm_one.le)
  have hlog (t : J → ℂ) (ht : t ∈ Metric.ball 0 r) :
      ContDiffAt ℂ ((⊤ : ENat) : WithTop ENat) (fun s => Complex.log (laplace X μ s)) t :=
    (Complex.contDiffAt_log (hs t ht)).comp t hM.contDiffAt
  have hfun (t : J → ℂ) : (∫ x, Complex.exp (∑ j, t j * X j x) ∂μ) = laplace X μ t := by
    simp [laplaceMoment]
  dsimp only
  simp_rw [hfun]
  refine ⟨hi, hb, fun t ht => (hlog t ht).contDiffWithinAt, ?_⟩
  intro m a hm
  rw [mixedDerivative X μ hB hX hXB hs hlog m hm a 0 (Metric.mem_ball_self hr)]
  simp only [normalized, laplace_zero, div_one, laplaceMoment, Pi.zero_apply, zero_mul,
    sum_const_zero, Complex.exp_zero, one_mul, subsetCumulant, jointCumulant]

end

end SigmaModel.Bg



