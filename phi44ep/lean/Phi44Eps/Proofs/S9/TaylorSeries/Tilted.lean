module

public import Phi44Eps.Defs.Core.Cumulant
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Moment
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S9.TaylorSeries.PowerSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# The Taylor series of a joint cumulant in the source

Paper `paper/phi44eps.tex`, lines 2849–2857 (proof of Lemma 9.5). Let `Y_j` be finitely many variables with all exponential moments, and let `μ_t` have the density proportional to `e^{tH}`, where `H` is one
of the `Y_j`. The function `t ↦ cum_{μ_t}(Y_{j(i)}, i ∈ κ)` is analytic on `ℝ`, since the weighted moments are entire functions of `t`, and its derivative of order `n` is the cumulant with `n` more
entries `H`. So its Taylor series at zero, if the coefficients decrease geometrically, gives the cumulant under `μ₁`.
-/

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.TaylorSeries

open LogLaplace

variable {Ω J κ : Type} [MeasurableSpace Ω] [Fintype J] {Y : J → Ω → ℝ} {μ : Measure Ω}

omit [Fintype J] in
private theorem aemeasurable_prod_family (hY : ∀ j, AEMeasurable (Y j) μ) {ι : Type*} (B : Finset ι) (js : ι → J) :
    AEMeasurable (fun x => ∏ i ∈ B, Y (js i) x) μ :=
  Finset.aemeasurable_fun_prod _ fun i _ => hY (js i)

/-! ### The weighted moments are entire -/

/-- `t ↦ ∫ e^{tH} G` is the sum of its Taylor series at zero, for every real `t`. -/
private theorem hasSum_weighted (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (j₀ : J) {G : Ω → ℝ} (hG : AEMeasurable G μ) (k : ℕ) (hB : ∀ x, ‖G x‖ ≤ totalAbs Y x ^ k) (t : ℝ) :
    HasSum (fun n : ℕ => (∫ x, Y j₀ x ^ n * G x ∂μ) / n.factorial * t ^ n) (∫ x, Real.exp (t * Y j₀ x) * G x ∂μ) := by
  have hT (x : Ω) := totalAbs_nonneg Y x
  have hs (x : Ω) : HasSum (fun n : ℕ => (|t| * totalAbs Y x) ^ n / n.factorial * totalAbs Y x ^ k) (Real.exp (|t| * totalAbs Y x) * totalAbs Y x ^ k) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (|t| * totalAbs Y x)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_right _
  have hTm : AEMeasurable (totalAbs Y) μ := Finset.aemeasurable_fun_sum _ fun j _ => continuous_abs.measurable.comp_aemeasurable (hY j)
  have key := hasSum_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) x => (t * Y j₀ x) ^ n / n.factorial * G x)
    (f := fun x => Real.exp (t * Y j₀ x) * G x) (fun n x => (|t| * totalAbs Y x) ^ n / n.factorial * totalAbs Y x ^ k)
    (fun n => ((((hY j₀).const_mul t).pow_const n).div_const _ |>.mul hG).aestronglyMeasurable)
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => (hs x).summable) ?_ (.of_forall fun x => ?_)
  · refine key.congr_fun fun n => ?_
    rw [← integral_div, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by simp only [mul_pow]; ring)
  · rw [norm_mul, norm_div, norm_pow, norm_mul, Real.norm_eq_abs t, Real.norm_natCast]
    refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)) (hB x) (norm_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg t) (hT x)) n) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_left (abs_le_totalAbs Y x j₀) (abs_nonneg t)
  · simp only [(hs _).tsum_eq]
    refine ((hexp (|t| + 1)).const_mul (k.factorial : ℝ)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hT x) k))]
    exact exp_times_pow_bound _ (hT x) k _
  · have h := NormedSpace.expSeries_div_hasSum_exp (t * Y j₀ x)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_right _

private theorem analyticOnNhd_weighted (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (j₀ : J) {G : Ω → ℝ} (hG : AEMeasurable G μ) (k : ℕ) (hB : ∀ x, ‖G x‖ ≤ totalAbs Y x ^ k) :
    AnalyticOnNhd ℝ (fun t => ∫ x, Real.exp (t * Y j₀ x) * G x ∂μ) Set.univ := fun t _ =>
  analyticOnNhd_of_hasSum (r := |t| + 1) (by positivity) (fun s _ => hasSum_weighted hY hexp j₀ hG k hB s) t
    (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact lt_add_one _)

/-! ### The laws `μ_t` -/

private theorem integral_tilted_eq (H G : Ω → ℝ) (t : ℝ) :
    ∫ x, G x ∂(μ.tilted fun x => t * H x) = (∫ x, Real.exp (t * H x) * G x ∂μ) / ∫ x, Real.exp (t * H x) * 1 ∂μ := by
  rw [integral_tilted]
  simp only [smul_eq_mul, mul_one]
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun x => by ring)

omit [MeasurableSpace Ω] in
private theorem one_bound (x : Ω) : ‖(1 : ℝ)‖ ≤ totalAbs Y x ^ 0 := by simp

omit [MeasurableSpace Ω] in
private theorem line_eq [DecidableEq J] (j₀ : J) (t : ℝ) (x : Ω) : ∑ j, (t • (Pi.single j₀ 1 : J → ℝ)) j * Y j x = t * Y j₀ x := by
  simp [Pi.single_apply]

private theorem partition_pos [NeZero μ] (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (j₀ : J) (t : ℝ) : 0 < ∫ x, Real.exp (t * Y j₀ x) * 1 ∂μ := by
  classical
  have h := integrable_moment hY hexp (aemeasurable_const (b := (1 : ℝ))) 0 one_bound (t • (Pi.single j₀ 1 : J → ℝ))
  simp only [line_eq, mul_one] at h ⊢
  exact integral_exp_pos h

/-- The cumulant under `μ_t` is analytic in `t ∈ ℝ`. -/
private theorem analyticOnNhd_cumulant [NeZero μ] [Fintype κ] [DecidableEq κ] (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ) (j₀ : J) (js : κ → J) :
    AnalyticOnNhd ℝ (fun t : ℝ => jointCumulant (μ.tilted fun x => t * Y j₀ x) fun i => Y (js i)) Set.univ := by
  unfold jointCumulant
  simp only [integral_tilted_eq]
  refine Finset.analyticOnNhd_fun_sum _ fun π _ => analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun Q _ => ?_)
  exact (analyticOnNhd_weighted hY hexp j₀ (aemeasurable_prod_family hY Q js) #Q (norm_prod_bound Y Q js)).div
    (analyticOnNhd_weighted hY hexp j₀ aemeasurable_const 0 one_bound) fun t _ => (partition_pos hY hexp j₀ t).ne'

private theorem weighted_hasDerivAt (hY : ∀ j, AEMeasurable (Y j) μ) (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ)
    (j₀ : J) {G : Ω → ℝ} (hG : AEMeasurable G μ) (k : ℕ) (hB : ∀ x, ‖G x‖ ≤ totalAbs Y x ^ k) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, Real.exp (t * Y j₀ x) * G x ∂μ) (∫ x, Real.exp (t * Y j₀ x) * (G x * Y j₀ x) ∂μ) t := by
  classical
  have h := moment_hasDerivAt hY hexp hG k hB (t • (Pi.single j₀ 1 : J → ℝ)) j₀
  simp only [moment, ← add_smul, line_eq] at h
  have h' : HasDerivAt (fun s : ℝ => ∫ x, Real.exp ((t + s) * Y j₀ x) * G x ∂μ) (∫ x, Real.exp (t * Y j₀ x) * (G x * Y j₀ x) ∂μ) (t - t) := by
    rwa [sub_self]
  have h2 := h'.comp_sub_const t t
  simpa only [add_sub_cancel] using h2

/-- The derivative in `t` is the cumulant with one more entry. -/
private theorem cumulant_hasDerivAt [NeZero μ] [Fintype κ] [DecidableEq κ] [Nonempty κ] (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ) (j₀ : J) (js : κ → J) (t : ℝ) :
    HasDerivAt (fun t : ℝ => jointCumulant (μ.tilted fun x => t * Y j₀ x) fun i => Y (js i))
      (jointCumulant (μ.tilted fun x => t * Y j₀ x) fun o : Option κ => o.elim (Y j₀) fun i => Y (js i)) t := by
  refine hasDerivWithinAt_univ.mp (jointCumulantFamilyDerivative Ω (fun t => μ.tilted fun x => t * Y j₀ x) κ (fun i => Y (js i)) (Y j₀) Set.univ t fun Q _ => ?_)
  have hN := weighted_hasDerivAt hY hexp j₀ (aemeasurable_prod_family hY Q js) #Q (norm_prod_bound Y Q js) t
  have hZ := weighted_hasDerivAt hY hexp j₀ (aemeasurable_const (b := (1 : ℝ))) 0 one_bound t
  have hZ0 := (partition_pos hY hexp j₀ t).ne'
  simp only [integral_tilted_eq]
  refine ((hN.div hZ hZ0).congr_deriv ?_).hasDerivWithinAt
  simp only [one_mul]
  field_simp

/-- `ι ⊕ {0,…,n}` is `ι ⊕ {1,…,n}` with one more element. -/
private def sumSuccEquiv (ι : Type) (n : ℕ) : ι ⊕ Fin (n + 1) ≃ Option (ι ⊕ Fin n) where
  toFun := Sum.elim (fun i => some (Sum.inl i)) (Fin.cases none fun k => some (Sum.inr k))
  invFun o := o.elim (Sum.inr 0) (Sum.map id Fin.succ)
  left_inv := by
    rintro (i | k)
    · rfl
    · refine Fin.cases rfl (fun k => rfl) k
  right_inv := by
    rintro (_ | i | k) <;> rfl

/-- The derivative of order `n` in `t` is the cumulant with `n` more entries. -/
private theorem iteratedDeriv_cumulant [NeZero μ] [Fintype κ] [DecidableEq κ] [Nonempty κ] (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * totalAbs Y x)) μ) (j₀ : J) (js : κ → J) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => jointCumulant (μ.tilted fun x => t * Y j₀ x) fun i => Y (js i)) =
      fun t => jointCumulant (μ.tilted fun x => t * Y j₀ x) fun i : κ ⊕ Fin n => Y (Sum.elim js (fun _ => j₀) i) := by
  induction n with
  | zero =>
    funext t
    rw [iteratedDeriv_zero, ← jointCumulant_equiv _ (Equiv.sumEmpty κ (Fin 0))]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · exact i.elim0
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(cumulant_hasDerivAt hY hexp j₀ _ t).deriv, ← jointCumulant_equiv _ (sumSuccEquiv κ n)]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · refine Fin.cases rfl (fun k => rfl) i

/-- **The Taylor series of a cumulant in the source.** The variables `F_i` and `H` have all exponential moments jointly. If the numbers `cum(F, H, …, H)/n!` decrease geometrically from some `n` on, then
they sum to the cumulant of the family `F` under the law with the density proportional to `e^H`. -/
public theorem hasSum_cumulant_tilted [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] [Nonempty κ] {F : κ → Ω → ℝ} {H : Ω → ℝ}
    (hF : ∀ i, AEMeasurable (F i) μ) (hH : AEMeasurable H μ)
    (hexp : ∀ (θ : κ → ℝ) (t : ℝ), Integrable (fun x => Real.exp (t * H x + ∑ i, θ i * F i x)) μ)
    {C ρ : ℝ} {k n₀ : ℕ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb : ∀ n, n₀ ≤ n → |jointCumulant μ (Sum.elim F fun _ : Fin n => H) / n.factorial| ≤ C * ((n : ℝ) + 1) ^ k * ρ ^ n) :
    HasSum (fun n : ℕ => jointCumulant μ (Sum.elim F fun _ : Fin n => H) / n.factorial) (jointCumulant (μ.tilted H) F) := by
  let Y : Option κ → Ω → ℝ := fun o => o.elim H F
  have hY : ∀ j, AEMeasurable (Y j) μ := by
    rintro (_ | i)
    · exact hH
    · exact hF i
  have hE := integrable_exp_totalAbs Y hY fun θ => by
    simpa only [Fintype.sum_option, Y, Option.elim] using hexp (fun i => θ (some i)) (θ none)
  have hd (n : ℕ) : iteratedDeriv n (fun t : ℝ => jointCumulant (μ.tilted fun x => t * H x) F) 0 = jointCumulant μ (Sum.elim F fun _ : Fin n => H) := by
    have h := congrFun (iteratedDeriv_cumulant hY hE none some n) 0
    simp only [zero_mul, tilted_const] at h
    refine h.trans (congrArg (jointCumulant μ) ?_)
    funext i
    rcases i with i | i <;> rfl
  have key := hasSum_taylor_one (analyticOnNhd_cumulant hY hE none some) (C := C) (k := k) (n₀ := n₀) hρ0 hρ fun n hn => by
    have := hb n hn
    rw [← hd n] at this
    exact this
  simp only [one_mul] at key
  refine key.congr_fun fun n => ?_
  rw [← hd n]
  rfl

end Phi44Eps.Proofs.TaylorSeries
