module

public import SigmaModel.Statements.Stable.TwoField
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Analytic lemmas for the rotor logarithmic response

Partial derivatives and local estimates used for L6521–L6545.
-/

public section

open Set Metric Filter MvPolynomial
open scoped Topology

namespace SigmaModel.RotorLogarithm

theorem biEval_analytic (p : MvPolynomial (Fin 2) ℝ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => rotorBiEval p u.1 u.2) v := by
  have coord (i : Fin 2) : AnalyticAt ℂ (fun u : ℂ × ℂ => ![u.1, u.2] i) v := by
    fin_cases i
    · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt v
    · exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [rotorBiEval] using
      (analyticAt_const (𝕜 := ℂ) (v := (algebraMap ℝ ℂ a)) (x := v))
  | add p q hp hq => simpa only [rotorBiEval, map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [rotorBiEval, map_mul, aeval_X] using hp.fun_mul (coord i)

theorem biEval_hasDeriv_left (p : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    HasDerivAt (fun u => rotorBiEval p u w) (rotorBiEval (pderiv 0 p) z w) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [rotorBiEval, pderiv_C] using hasDerivAt_const z (algebraMap ℝ ℂ a)
  | add p q hp hq => simpa only [map_add, rotorBiEval, Pi.add_apply] using hp.fun_add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun u : ℂ => ![u, w] i)
        (rotorBiEval (pderiv 0 (X i : MvPolynomial (Fin 2) ℝ)) z w) z := by
      fin_cases i
      · simpa [pderiv_X_self, rotorBiEval, id_eq] using hasDerivAt_id' z
      · simpa [pderiv_X_of_ne, rotorBiEval] using hasDerivAt_const z w
    simpa only [Derivation.leibniz, smul_eq_mul, rotorBiEval, map_add, map_mul, aeval_X, add_comm,
      mul_comm] using hp.fun_mul hX

theorem deriv_left {f : ℂ × ℂ → ℂ} {v : ℂ × ℂ} (hf : DifferentiableAt ℂ f v) :
    deriv (fun z : ℂ => f (z, v.2)) v.1 = fderiv ℂ f v (1, 0) := by
  have h : HasDerivAt (fun z : ℂ => (z, v.2)) (1, 0) v.1 :=
    (hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt v.1 h).deriv

theorem deriv_right {f : ℂ × ℂ → ℂ} {v : ℂ × ℂ} (hf : DifferentiableAt ℂ f v) :
    deriv (fun w : ℂ => f (v.1, w)) v.2 = fderiv ℂ f v (0, 1) := by
  have h : HasDerivAt (fun w : ℂ => (v.1, w)) (0, 1) v.2 :=
    (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt v.2 h).deriv

theorem analytic_direction {f : ℂ × ℂ → ℂ} {v : ℂ × ℂ} (h : AnalyticAt ℂ f v)
    (e : ℂ × ℂ) : AnalyticAt ℂ (fun x => fderiv ℂ f x e) v :=
  ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp h.fderiv

theorem analytic_slice_left {f : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ f (z, w)) :
    AnalyticAt ℂ (fun u => f (u, w)) z :=
  have hg : AnalyticAt ℂ (fun u : ℂ => (u, w)) z := analyticAt_id.prod analyticAt_const
  AnalyticAt.comp (g := f) h hg

theorem analytic_slice_right {f : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ f (z, w)) :
    AnalyticAt ℂ (fun u => f (z, u)) w :=
  have hg : AnalyticAt ℂ (fun u : ℂ => (z, u)) w := analyticAt_const.prod analyticAt_id
  AnalyticAt.comp (g := f) h hg

theorem response_eq_neg_direction {f : ℂ → ℂ → ℂ} {v : ℂ × ℂ}
    (h : AnalyticAt ℂ (fun u : ℂ × ℂ => f u.1 u.2) v) (hn : f v.1 v.2 ≠ 0) :
    rotorLogResponse f v.1 v.2 =
      -fderiv ℂ (fun u : ℂ × ℂ =>
        fderiv ℂ (fun q : ℂ × ℂ => f q.1 q.2) u (1, 0) / f u.1 u.2) v (0, 1) := by
  have ha := (analytic_direction h (1, 0)).div h hn
  have he : (fun w => deriv (fun z => f z w) v.1 / f v.1 w) =ᶠ[𝓝 v.2]
      (fun w => fderiv ℂ (fun q : ℂ × ℂ => f q.1 q.2) (v.1, w) (1, 0) / f v.1 w) := by
    have ht : Tendsto (fun w : ℂ => (v.1, w)) (𝓝 v.2) (𝓝 v) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually h.eventually_analyticAt] with w hw
    rw [deriv_left (v := (v.1, w)) hw.differentiableAt]
  rw [rotorLogResponse, he.deriv_eq]
  exact congrArg Neg.neg (deriv_right ha.differentiableAt)

theorem analytic_response {f : ℂ → ℂ → ℂ} {v : ℂ × ℂ}
    (h : AnalyticAt ℂ (fun u : ℂ × ℂ => f u.1 u.2) v) (hn : f v.1 v.2 ≠ 0) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => rotorLogResponse f u.1 u.2) v := by
  refine (analytic_direction ((analytic_direction h (1, 0)).div h hn) (0, 1)).neg.congr ?_
  have hn' : ∀ᶠ u in 𝓝 v, f u.1 u.2 ≠ 0 :=
    h.continuousAt.eventually_ne hn
  filter_upwards [h.eventually_analyticAt, hn'] with u hu hnu
  exact (response_eq_neg_direction hu hnu).symm

private theorem second_direction {f : ℂ × ℂ → ℂ} {v : ℂ × ℂ}
    (h : AnalyticAt ℂ f v) (a b : ℂ × ℂ) :
    fderiv ℂ (fun u => fderiv ℂ f u a) v b = fderiv ℂ (fderiv ℂ f) v b a := by
  exact DFunLike.congr_fun
    (((ContinuousLinearMap.apply ℂ ℂ a).hasFDerivAt.comp v
      h.fderiv.differentiableAt.hasFDerivAt).fderiv) b

theorem action_of_log {f L : ℂ × ℂ → ℂ} {v : ℂ × ℂ} (hL : AnalyticAt ℂ L v)
    (he : ∀ᶠ u in 𝓝 v, ∀ e, fderiv ℂ L u e = fderiv ℂ f u e / f u) :
    fderiv ℂ (fun u => fderiv ℂ f u (1, 0) / f u) v (0, 1) =
      fderiv ℂ (fun u => fderiv ℂ L u (0, 1)) v (1, 0) := by
  have hEq : (fun u => fderiv ℂ L u (1, 0)) =ᶠ[𝓝 v]
      (fun u => fderiv ℂ f u (1, 0) / f u) :=
    he.mono fun _ h => h _
  rw [← hEq.fderiv_eq, second_direction hL, second_direction hL]
  exact (hL.contDiffAt.isSymmSndFDerivAt_of_omega).eq _ _

theorem fderiv_clog_apply {f : ℂ × ℂ → ℂ} {v : ℂ × ℂ}
    (h : DifferentiableAt ℂ f v) (hs : f v ∈ Complex.slitPlane) (e : ℂ × ℂ) :
    fderiv ℂ (fun u => Complex.log (f u)) v e = fderiv ℂ f v e / f v := by
  change fderiv ℂ (Complex.log ∘ f) v e = _
  rw [((Complex.hasDerivAt_log hs).comp_hasFDerivAt v h.hasFDerivAt).fderiv]
  simp [div_eq_inv_mul]

theorem swapped_response {f : ℂ → ℂ → ℂ} {v : ℂ × ℂ}
    (h : AnalyticAt ℂ (fun u : ℂ × ℂ => f u.1 u.2) v) (hn : f v.1 v.2 ≠ 0) :
    rotorLogResponse (fun z w => f w z) v.2 v.1 = rotorLogResponse f v.1 v.2 := by
  let F : ℂ × ℂ → ℂ := fun u => f u.1 u.2
  let G : ℂ × ℂ → ℂ := fun u => F u / F v
  let L : ℂ × ℂ → ℂ := fun u => Complex.log (G u)
  have hG : AnalyticAt ℂ G v := h.div analyticAt_const hn
  have hOne : G v = 1 := div_self hn
  have hS : ∀ᶠ u in 𝓝 v, G u ∈ Complex.slitPlane :=
    hG.continuousAt (Complex.isOpen_slitPlane.mem_nhds (hOne ▸ Complex.one_mem_slitPlane))
  have hL : AnalyticAt ℂ L v :=
    (analyticAt_clog (hOne ▸ Complex.one_mem_slitPlane)).comp hG
  have hEq : ∀ᶠ u in 𝓝 v, ∀ e, fderiv ℂ L u e = fderiv ℂ F u e / F u := by
    filter_upwards [h.eventually_analyticAt, hS] with u hu hs e
    have hg : DifferentiableAt ℂ G u := (hu.div analyticAt_const hn).differentiableAt
    change fderiv ℂ (fun q => Complex.log (G q)) u e = _
    rw [fderiv_clog_apply hg hs]
    change fderiv ℂ (fun q => F q / F v) u e / (F u / F v) = _
    rw [show (fun q => F q / F v) = fun q => F q * (F v)⁻¹ by funext q; exact div_eq_mul_inv ..,
      fderiv_mul_const hu.differentiableAt]
    have hfu : F u ≠ 0 := by
      intro hz
      simp [G, hz] at hs
    simp only [smul_apply, smul_eq_mul]
    change ((F v)⁻¹ * fderiv ℂ F u e) / (F u / F v) = _
    field_simp [show F v ≠ 0 from hn, hfu]
  have hLeft : (fun w => deriv (fun z => f z w) v.1 / f v.1 w) =ᶠ[𝓝 v.2]
      (fun w => fderiv ℂ L (v.1, w) (1, 0)) := by
    have ht : Tendsto (fun w : ℂ => (v.1, w)) (𝓝 v.2) (𝓝 v) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually hEq, ht.eventually h.eventually_analyticAt] with w hw ha
    rw [deriv_left (v := (v.1, w)) ha.differentiableAt, hw]
  have hRight : (fun z => deriv (f z) v.2 / f z v.2) =ᶠ[𝓝 v.1]
      (fun z => fderiv ℂ L (z, v.2) (0, 1)) := by
    have ht : Tendsto (fun z : ℂ => (z, v.2)) (𝓝 v.1) (𝓝 v) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually hEq, ht.eventually h.eventually_analyticAt] with z hz ha
    rw [deriv_right (v := (z, v.2)) ha.differentiableAt, hz]
  rw [rotorLogResponse, rotorLogResponse, hRight.deriv_eq, hLeft.deriv_eq,
    deriv_left (analytic_direction hL (0, 1)).differentiableAt,
    deriv_right (analytic_direction hL (1, 0)).differentiableAt,
    second_direction hL, second_direction hL]
  exact congrArg Neg.neg ((hL.contDiffAt.isSymmSndFDerivAt_of_omega).eq _ _)

noncomputable def rightIter : ℕ → (ℂ × ℂ → ℂ) → ℂ × ℂ → ℂ
  | 0, f => f
  | n + 1, f => fun u => fderiv ℂ (rightIter n f) u (0, 1)

theorem rightIter_analytic {s : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (n : ℕ) : AnalyticOnNhd ℂ (rightIter n f) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact fun u hu => analytic_direction (ih u hu) (0, 1)

theorem rightIter_eq {s : Set (ℂ × ℂ)} (hs : IsOpen s) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (n : ℕ) {u : ℂ × ℂ} (hu : u ∈ s) :
    rightIter n f u = iteratedDeriv n (fun w => f (u.1, w)) u.2 := by
  induction n generalizing u with
  | zero => simp [rightIter]
  | succ n ih =>
    have ht : Tendsto (fun w : ℂ => (u.1, w)) (𝓝 u.2) (𝓝 u) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have he : (fun w => rightIter n f (u.1, w)) =ᶠ[𝓝 u.2]
        iteratedDeriv n (fun w => f (u.1, w)) :=
      (ht.eventually (hs.mem_nhds hu)).mono fun w hw => ih (u := (u.1, w)) hw
    rw [iteratedDeriv_succ, ← he.deriv_eq]
    exact (deriv_right ((rightIter_analytic hf n) u hu).differentiableAt).symm

private theorem norm_cauchy {g : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hg : ∀ z, ‖z‖ ≤ ρ → AnalyticAt ℂ g z) (hb : ∀ z, ‖z‖ = ρ → ‖g z‖ ≤ M)
    (n : ℕ) : ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / ρ ^ n := by
  have ha : DifferentiableOn ℂ g (closedBall 0 ρ) := by
    intro z hz
    have hz' : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
    exact (hg z hz').differentiableAt.differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
    (ha.diffContOnCl_ball Subset.rfl) fun z hz =>
      hb z (by simpa [mem_sphere, dist_zero_right] using hz)

theorem mixed_cauchy {f : ℂ → ℂ → ℂ} {ρ r M : ℝ} (hρ : 0 < ρ) (hr : ρ < r)
    (hf : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => f u.1 u.2) (ball 0 r))
    (hb : ∀ z w : ℂ, ‖z‖ ≤ ρ → ‖w‖ ≤ ρ → ‖f z w‖ ≤ M) (a b : ℕ) :
    ‖rotorMixedAtZero f a b‖ ≤ (a.factorial : ℝ) * ((b.factorial : ℝ) * M / ρ ^ b) / ρ ^ a := by
  let F : ℂ × ℂ → ℂ := fun u => f u.1 u.2
  have hmem {z w : ℂ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) : (z, w) ∈ ball (0 : ℂ × ℂ) r := by
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt (hz.trans_lt hr) (hw.trans_lt hr)
  have hEq : (fun z => rightIter b F (z, 0)) =ᶠ[𝓝 0] fun z => iteratedDeriv b (f z) 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    have hz' : ‖z‖ ≤ ρ := (by simpa [mem_ball, dist_zero_right] using hz : ‖z‖ < ρ).le
    exact rightIter_eq isOpen_ball hf b (hmem hz' (by simpa using hρ.le))
  have hB z (hz : ‖z‖ = ρ) : ‖rightIter b F (z, 0)‖ ≤ (b.factorial : ℝ) * M / ρ ^ b := by
    rw [rightIter_eq isOpen_ball hf b (hmem hz.le (by simpa using hρ.le))]
    exact norm_cauchy hρ (fun w hw => analytic_slice_right (hf _ (hmem hz.le hw)))
      (fun w hw => hb z w hz.le hw.le) b
  rw [rotorMixedAtZero, ← (hEq.iteratedDeriv a).eq_of_nhds]
  exact norm_cauchy hρ
    (fun z hz => analytic_slice_left ((rightIter_analytic hf b) _ (hmem hz (by simpa using hρ.le))))
    hB a

noncomputable def direction (e : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (u : ℂ × ℂ) : ℂ :=
  fderiv ℂ f u e

theorem direction_congr {s : Set (ℂ × ℂ)} (hs : IsOpen s) {f g : ℂ × ℂ → ℂ}
    (h : EqOn f g s) (e : ℂ × ℂ) : EqOn (direction e f) (direction e g) s :=
  fun _ hu => DFunLike.congr_fun (show f =ᶠ[𝓝 _] g from Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨s, hs.mem_nhds hu, h⟩).fderiv_eq e

private theorem direction_comm {s : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f s) (a b : ℂ × ℂ) :
    EqOn (direction a (direction b f)) (direction b (direction a f)) s := by
  intro u hu
  exact (second_direction (h u hu) b a).trans
    (((h u hu).contDiffAt.isSymmSndFDerivAt_of_omega.eq a b).trans
      (second_direction (h u hu) a b).symm)

private theorem rightIter_succ' (f : ℂ × ℂ → ℂ) (b : ℕ) :
    rightIter b (rightIter 1 f) = rightIter (b + 1) f := by
  induction b with
  | zero => rfl
  | succ n ih =>
    change direction (0, 1) (rightIter n (rightIter 1 f)) =
      direction (0, 1) (rightIter (n + 1) f)
    rw [ih]

private theorem rightIter_left {s : Set (ℂ × ℂ)} (hs : IsOpen s) {f : ℂ × ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f s) (b : ℕ) :
    EqOn (rightIter b (direction (1, 0) f)) (direction (1, 0) (rightIter b f)) s := by
  induction b with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    exact (direction_congr hs ih (0, 1)).trans (direction_comm (rightIter_analytic h n) _ _)

theorem mixed_log_response {f : ℂ → ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => f u.1 u.2) (ball 0 r))
    (hn : ∀ u : ℂ × ℂ, u ∈ ball 0 r → f u.1 u.2 ∈ Complex.slitPlane)
    (a b : ℕ) :
    rotorMixedAtZero (rotorLogResponse f) a b =
      -rotorMixedAtZero (fun z w => Complex.log (f z w)) (a + 1) (b + 1) := by
  let F : ℂ × ℂ → ℂ := fun u => f u.1 u.2
  let L : ℂ × ℂ → ℂ := fun u => Complex.log (F u)
  let G := direction (1, 0) (rightIter 1 L)
  have hL : AnalyticOnNhd ℂ L (ball 0 r) :=
    fun v hv => AnalyticAt.comp (f := F) (analyticAt_clog (hn v hv)) (h v hv)
  have hEq : EqOn (fun v : ℂ × ℂ => rotorLogResponse f v.1 v.2) (fun u => -G u) (ball 0 r) := by
    intro v hv
    change rotorLogResponse f v.1 v.2 = -G v
    rw [response_eq_neg_direction (h v hv) (fun hz => Complex.zero_notMem_slitPlane (hz ▸ hn v hv))]
    congr 1
    apply action_of_log (f := F) (hL v hv)
    filter_upwards [isOpen_ball.mem_nhds hv] with u hu e
    exact fderiv_clog_apply (h u hu).differentiableAt (hn u hu) e
  have hball (z : ℂ) (hz : z ∈ ball 0 r) : (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r := by
    simpa [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, hr] using hz
  have he : (fun z => iteratedDeriv b (rotorLogResponse f z) 0) =ᶠ[𝓝 0]
      (fun z => -deriv (fun x => iteratedDeriv (b + 1) (fun w => L (x, w)) 0) z) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    have hv := hball z hz
    have hw : Tendsto (fun w : ℂ => (z, w)) (𝓝 0) (𝓝 (z, (0 : ℂ))) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hlocal : rotorLogResponse f z =ᶠ[𝓝 0] fun w => -G (z, w) :=
      (hw.eventually (isOpen_ball.mem_nhds hv)).mono fun w hmem => hEq hmem
    have hz' : (fun x => rightIter (b + 1) L (x, 0)) =ᶠ[𝓝 z]
        (fun x => iteratedDeriv (b + 1) (fun w => L (x, w)) 0) :=
      show ∀ᶠ x in 𝓝 z, _ from
        Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun x hx =>
          rightIter_eq isOpen_ball hL _ (hball x hx)
    have hG : AnalyticOnNhd ℂ G (ball 0 r) :=
      fun u hu => analytic_direction (rightIter_analytic hL 1 u hu) (1, 0)
    rw [(hlocal.iteratedDeriv b).eq_of_nhds, iteratedDeriv_fun_neg,
      ← rightIter_eq isOpen_ball hG b hv,
      rightIter_left isOpen_ball (rightIter_analytic hL 1) b hv, rightIter_succ',
      ← hz'.deriv_eq]
    exact congrArg Neg.neg (deriv_left
      (rightIter_analytic hL (b + 1) _ hv).differentiableAt).symm
  rw [rotorMixedAtZero, (he.iteratedDeriv a).eq_of_nhds, iteratedDeriv_fun_neg,
    rotorMixedAtZero, iteratedDeriv_succ']

end SigmaModel.RotorLogarithm
