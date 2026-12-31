module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Chain.Functional
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Functions on a normed space that are differentiated twice

Paper `paper/phi44eps.tex`, line 8660: "All functions that we differentiate are locally Lipschitz and, with their derivatives, of polynomial growth." `IsTame f` is the class of functions `f` on a normed space that are differentiable, with a
derivative that is locally Lipschitz and of polynomial growth. For functions of finitely many spins it is `IsTrialFunction`. The class is closed under linear maps, sums and products, and under the mean `k ↦ ∫ f(Lk + v) ν(dv)` over a law with
all moments (`IsTame.mean`).
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.LowerIdentity

variable {E E' V V' A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The bounds of the class, with the constants `C` and `m`. -/
structure TameWith (C : ℝ) (m : ℕ) (f : E → V) : Prop where
  nonneg : 0 ≤ C
  diff : Differentiable ℝ f
  growth : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ m
  deriv_growth : ∀ x, ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ m
  deriv_lip : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖

/-- The class of line 8660 for functions that are differentiated twice. -/
@[expose] def IsTame (f : E → V) : Prop := ∃ (C : ℝ) (m : ℕ), TameWith C m f

private theorem poly_mono {C C' a : ℝ} {m m' : ℕ} (hC : 0 ≤ C) (h : C ≤ C') (hm : m ≤ m') (ha : 0 ≤ a) : C * (1 + a) ^ m ≤ C' * (1 + a) ^ m' :=
  mul_le_mul h (pow_le_pow_right₀ (by linarith) hm) (by positivity) (hC.trans h)

theorem TameWith.mono {C C' : ℝ} {m m' : ℕ} {f : E → V} (h : TameWith C m f) (hC : C ≤ C') (hm : m ≤ m') : TameWith C' m' f where
  nonneg := h.nonneg.trans hC
  diff := h.diff
  growth x := (h.growth x).trans (poly_mono h.nonneg hC hm (norm_nonneg x))
  deriv_growth x := (h.deriv_growth x).trans (poly_mono h.nonneg hC hm (norm_nonneg x))
  deriv_lip x y := (h.deriv_lip x y).trans (mul_le_mul_of_nonneg_right (by simpa only [add_assoc] using poly_mono h.nonneg hC hm (add_nonneg (norm_nonneg x) (norm_nonneg y))) (norm_nonneg _))

/-- Two functions have common constants. -/
theorem IsTame.common {f : E → V} {g : E → V'} (hf : IsTame f) (hg : IsTame g) : ∃ (C : ℝ) (m : ℕ), TameWith C m f ∧ TameWith C m g := by
  obtain ⟨C, m, hf⟩ := hf
  obtain ⟨C', m', hg⟩ := hg
  exact ⟨max C C', max m m', hf.mono (le_max_left _ _) (le_max_left _ _), hg.mono (le_max_right _ _) (le_max_right _ _)⟩

theorem TameWith.lip {C : ℝ} {m : ℕ} {f : E → V} (h : TameWith C m f) (x y : E) : ‖f x - f y‖ ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ := by
  refine (convex_closedBall (0 : E) (‖x‖ + ‖y‖)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => h.diff z) (fun z hz => (h.deriv_growth z).trans ?_) ?_ ?_
  · rw [mem_closedBall_zero_iff] at hz
    have := h.nonneg
    rw [add_assoc]
    gcongr
  · rw [mem_closedBall_zero_iff]
    exact le_add_of_nonneg_left (norm_nonneg x)
  · rw [mem_closedBall_zero_iff]
    exact le_add_of_nonneg_right (norm_nonneg y)

theorem IsTame.differentiable {f : E → V} (h : IsTame f) : Differentiable ℝ f := h.choose_spec.choose_spec.diff

theorem IsTame.continuous {f : E → V} (h : IsTame f) : Continuous f := h.differentiable.continuous

theorem IsTame.polyLip {f : E → ℝ} (h : IsTame f) : ∃ (C : ℝ) (m : ℕ), LowerChainPath.PolyLip C m f := by
  obtain ⟨C, m, h⟩ := h
  exact ⟨C, m, h.nonneg, h.lip⟩

theorem TameWith.continuous_fderiv {C : ℝ} {m : ℕ} {f : E → V} (h : TameWith C m f) : Continuous (fderiv ℝ f) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun y : E => C * (1 + ‖y‖ + ‖x‖) ^ m * ‖y - x‖ := by fun_prop
  have h2 := h1.tendsto x
  rw [sub_self, norm_zero, mul_zero] at h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => h.deriv_lip y x) h2

/-! ### Closure properties -/

theorem isTame_clm (L : E →L[ℝ] V) : IsTame L := by
  refine ⟨‖L‖, 1, norm_nonneg _, L.differentiable, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [pow_one]
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  · rw [L.fderiv, pow_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg x])
  · rw [L.fderiv, L.fderiv, sub_self, norm_zero]
    positivity

theorem isTame_const (c : V) : IsTame fun _ : E => c := by
  refine ⟨‖c‖, 0, norm_nonneg _, differentiable_const c, fun x => by simp, fun x => by simp, fun x y => ?_⟩
  simp only [fderiv_fun_const, Pi.zero_apply, sub_self, norm_zero]
  positivity

theorem IsTame.clm_comp {f : E → V} (h : IsTame f) (L : V →L[ℝ] V') : IsTame fun x => L (f x) := by
  obtain ⟨C, m, h⟩ := h
  have hC := h.nonneg
  have e (x : E) : fderiv ℝ (fun x => L (f x)) x = L.comp (fderiv ℝ f x) := (L.hasFDerivAt.comp x (h.diff x).hasFDerivAt).fderiv
  refine ⟨‖L‖ * C, m, by positivity, L.differentiable.comp h.diff, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.growth x) (norm_nonneg _))
  · rw [e, mul_assoc]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (h.deriv_growth x) (norm_nonneg _))
  · rw [e, e, ← ContinuousLinearMap.comp_sub, mul_assoc ‖L‖, mul_assoc ‖L‖]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (h.deriv_lip x y) (norm_nonneg _))

theorem IsTame.comp_clm {f : E → V} (h : IsTame f) (L : E' →L[ℝ] E) : IsTame fun x => f (L x) := by
  obtain ⟨C, m, h⟩ := h
  have hC := h.nonneg
  have hL := norm_nonneg L
  have hn (x : E') : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
  have h1 (x : E') : C * (1 + ‖L x‖) ^ m ≤ C * (1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m := by
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hC
    nlinarith [hn x, norm_nonneg x]
  have e (x : E') : fderiv ℝ (fun x => f (L x)) x = (fderiv ℝ f (L x)).comp L := ((h.diff (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hK : C * (1 + ‖L‖) ^ m ≤ C * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  refine ⟨C * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2, m, by positivity, h.diff.comp L.differentiable, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · exact ((h.growth _).trans (h1 x)).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  · rw [e]
    calc _ ≤ ‖fderiv ℝ f (L x)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m * (1 + ‖L‖) ^ 2 := mul_le_mul ((h.deriv_growth _).trans (h1 x)) (by nlinarith) hL (by positivity)
      _ = _ := by ring
  · rw [e, e, ← ContinuousLinearMap.sub_comp]
    have h2 : C * (1 + ‖L x‖ + ‖L y‖) ^ m ≤ C * (1 + ‖L‖) ^ m * (1 + ‖x‖ + ‖y‖) ^ m := by
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) hC
      nlinarith [hn x, hn y, norm_nonneg x, norm_nonneg y]
    calc _ ≤ ‖fderiv ℝ f (L x) - fderiv ℝ f (L y)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (1 + ‖L x‖ + ‖L y‖) ^ m * ‖L x - L y‖) * ‖L‖ := mul_le_mul_of_nonneg_right (h.deriv_lip _ _) hL
      _ ≤ (C * (1 + ‖L‖) ^ m * (1 + ‖x‖ + ‖y‖) ^ m * (‖L‖ * ‖x - y‖)) * ‖L‖ := by
          rw [← map_sub]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 (hn _) (norm_nonneg _) (by positivity)) hL
      _ = C * (1 + ‖L‖) ^ m * ‖L‖ ^ 2 * ((1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖) := by ring
      _ ≤ C * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2 * ((1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL (by linarith) 2) (by positivity)) (by positivity)
      _ = _ := by ring

theorem IsTame.add {f g : E → V} (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x + g x := by
  obtain ⟨C, m, hf, hg⟩ := hf.common hg
  have e (x : E) : fderiv ℝ (fun x => f x + g x) x = fderiv ℝ f x + fderiv ℝ g x := fderiv_fun_add (hf.diff x) (hg.diff x)
  refine ⟨2 * C, m, by linarith [hf.nonneg], hf.diff.add hg.diff, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · exact (norm_add_le _ _).trans ((add_le_add (hf.growth x) (hg.growth x)).trans_eq (by ring))
  · rw [e]
    exact (norm_add_le _ _).trans ((add_le_add (hf.deriv_growth x) (hg.deriv_growth x)).trans_eq (by ring))
  · rw [e, e, add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (hf.deriv_lip x y) (hg.deriv_lip x y)).trans_eq (by ring))

theorem isTame_sum {ι : Type*} (s : Finset ι) {f : ι → E → V} (h : ∀ i ∈ s, IsTame (f i)) : IsTame fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTame_const (E := E) (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The operator norm of `v ↦ a S(v)`. -/
private theorem norm_ring_smul_le (a : A) (S : E →L[ℝ] A) : ‖a • S‖ ≤ ‖a‖ * ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖a * S v‖ ≤ _
  rw [mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm v) (norm_nonneg a))

theorem IsTame.mul {f g : E → A} (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x * g x := by
  obtain ⟨C, m, hf, hg⟩ := hf.common hg
  have hC := hf.nonneg
  have e (x : E) : fderiv ℝ (fun x => f x * g x) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x := fderiv_fun_mul (hf.diff x) (hg.diff x)
  have hp (x : E) : C * (1 + ‖x‖) ^ m * (C * (1 + ‖x‖) ^ m) = C ^ 2 * (1 + ‖x‖) ^ (m * 2) := by rw [pow_mul]; ring
  refine ⟨4 * C ^ 2, m * 2, by positivity, hf.diff.mul hg.diff, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · calc _ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
      _ ≤ C * (1 + ‖x‖) ^ m * (C * (1 + ‖x‖) ^ m) := mul_le_mul (hf.growth x) (hg.growth x) (norm_nonneg _) (by positivity)
      _ = 1 * C ^ 2 * (1 + ‖x‖) ^ (m * 2) := by rw [hp, one_mul]
      _ ≤ _ := by gcongr; norm_num
  · rw [e]
    calc _ ≤ ‖f x‖ * ‖fderiv ℝ g x‖ + ‖g x‖ * ‖fderiv ℝ f x‖ := (norm_add_le _ _).trans (add_le_add (norm_ring_smul_le _ _) (norm_ring_smul_le _ _))
      _ ≤ C * (1 + ‖x‖) ^ m * (C * (1 + ‖x‖) ^ m) + C * (1 + ‖x‖) ^ m * (C * (1 + ‖x‖) ^ m) :=
          add_le_add (mul_le_mul (hf.growth x) (hg.deriv_growth x) (norm_nonneg _) (by positivity)) (mul_le_mul (hg.growth x) (hf.deriv_growth x) (norm_nonneg _) (by positivity))
      _ = 2 * C ^ 2 * (1 + ‖x‖) ^ (m * 2) := by rw [hp]; ring
      _ ≤ _ := by gcongr; norm_num
  · rw [e, e]
    set K := C * (1 + ‖x‖ + ‖y‖) ^ m with hK
    have hK0 : 0 ≤ K := by positivity
    have hx : C * (1 + ‖x‖) ^ m ≤ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg y]) m) hC
    have hy : C * (1 + ‖y‖) ^ m ≤ K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) m) hC
    have key {a b : A} {S T : E →L[ℝ] A} (h1 : ‖a - b‖ ≤ K * ‖x - y‖) (h2 : ‖S‖ ≤ K) (h3 : ‖b‖ ≤ K) (h4 : ‖S - T‖ ≤ K * ‖x - y‖) : ‖a • S - b • T‖ ≤ 2 * K ^ 2 * ‖x - y‖ := by
      have h5 : a • S - b • T = (a - b) • S + b • (S - T) := by
        ext v
        change a * S v - b * T v = (a - b) * S v + b * (S v - T v)
        ring
      rw [h5]
      calc _ ≤ ‖a - b‖ * ‖S‖ + ‖b‖ * ‖S - T‖ := (norm_add_le _ _).trans (add_le_add (norm_ring_smul_le _ _) (norm_ring_smul_le _ _))
        _ ≤ (K * ‖x - y‖) * K + K * (K * ‖x - y‖) := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (mul_le_mul h3 h4 (norm_nonneg _) hK0)
        _ = _ := by ring
    rw [add_sub_add_comm]
    calc _ ≤ 2 * K ^ 2 * ‖x - y‖ + 2 * K ^ 2 * ‖x - y‖ := (norm_add_le _ _).trans (add_le_add
          (key (hf.lip x y) ((hg.deriv_growth x).trans hx) ((hf.growth y).trans hy) (hg.deriv_lip x y))
          (key (hg.lip x y) ((hf.deriv_growth x).trans hx) ((hg.growth y).trans hy) (hf.deriv_lip x y)))
      _ = _ := by rw [hK, mul_pow, pow_mul]; ring

theorem IsTame.const_mul {f : E → ℝ} (hf : IsTame f) (c : ℝ) : IsTame fun x => c * f x := (isTame_const c).mul hf

theorem IsTame.sub {f g : E → ℝ} (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x - g x := by
  have h := hf.add (hg.const_mul (-1))
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using h

/-! ### The mean -/

/-- The mean over a law with all moments. -/
theorem IsTame.mean [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsProbabilityMeasure ν] (hν : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n) ν)
    {f : E → ℝ} (h : IsTame f) (L : E' →L[ℝ] E) : IsTame fun k => ∫ v, f (L k + v) ∂ν := by
  obtain ⟨C, m, h⟩ := h
  have hC := h.nonneg
  have hL := norm_nonneg L
  have hmom (a : ℝ) (ha : 0 ≤ a) : Integrable (fun v => (a + ‖v‖) ^ m) ν := LowerChainPath.integrable_add_pow (fun v => norm_nonneg v) continuous_norm.aestronglyMeasurable hν ha m
  set M := ∫ v, (1 + ‖v‖) ^ m ∂ν with hM
  have hM0 : 0 ≤ M := integral_nonneg fun v => by positivity
  have hle (a : ℝ) (k : E') (v : E) (hk : ‖k‖ ≤ a) : 1 + ‖L k + v‖ ≤ (1 + ‖L‖) * (1 + a) * (1 + ‖v‖) := by
    have h1 : ‖L k + v‖ ≤ ‖L‖ * a + ‖v‖ := (norm_add_le _ _).trans (add_le_add ((L.le_opNorm k).trans (mul_le_mul_of_nonneg_left hk hL)) le_rfl)
    have ha : 0 ≤ a := (norm_nonneg k).trans hk
    have h2 : 0 ≤ ‖L‖ * a := by positivity
    have h3 : 0 ≤ (‖L‖ + a + ‖L‖ * a) * ‖v‖ := by positivity
    linarith
  have hb (a : ℝ) (k : E') (hk : ‖k‖ ≤ a) (v : E) : C * (1 + ‖L k + v‖) ^ m ≤ C * (1 + ‖L‖) ^ m * (1 + a) ^ m * (1 + ‖v‖) ^ m := by
    calc C * (1 + ‖L k + v‖) ^ m ≤ C * ((1 + ‖L‖) * (1 + a) * (1 + ‖v‖)) ^ m := by gcongr; exact hle a k v hk
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hc (k : E') : Continuous fun v : E => L k + v := continuous_const_add _
  have hfm (k : E') : AEStronglyMeasurable (fun v => f (L k + v)) ν := (h.diff.continuous.comp (hc k)).aestronglyMeasurable
  have hdm (k : E') : AEStronglyMeasurable (fun v => fderiv ℝ f (L k + v)) ν := (h.continuous_fderiv.comp (hc k)).aestronglyMeasurable
  have hfi (k : E') : Integrable (fun v => f (L k + v)) ν := ((hmom 1 zero_le_one).const_mul _).mono' (hfm k) (.of_forall fun v => (h.growth _).trans (hb _ k le_rfl v))
  have hdi (k : E') : Integrable (fun v => fderiv ℝ f (L k + v)) ν := ((hmom 1 zero_le_one).const_mul _).mono' (hdm k) (.of_forall fun v => (h.deriv_growth _).trans (hb _ k le_rfl v))
  let R : (E →L[ℝ] ℝ) →L[ℝ] (E' →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E' E ℝ).flip L
  have hR (T : E →L[ℝ] ℝ) : ‖R T‖ ≤ ‖T‖ * ‖L‖ := T.opNorm_comp_le L
  have hder (k : E') : HasFDerivAt (fun k => ∫ v, f (L k + v) ∂ν) (∫ v, R (fderiv ℝ f (L k + v)) ∂ν) k := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun k v => f (L k + v)) (F' := fun k v => R (fderiv ℝ f (L k + v))) (Metric.ball_mem_nhds k one_pos)
      (.of_forall hfm) (hfi k) (R.continuous.comp_aestronglyMeasurable (hdm k)) (bound := fun v => C * (1 + ‖L‖) ^ m * (1 + (‖k‖ + 1)) ^ m * (1 + ‖v‖) ^ m * ‖L‖)
      (.of_forall fun v x hx => ?_) (((hmom 1 zero_le_one).const_mul _).mul_const _) (.of_forall fun v x _ => ?_)
    · have hx' : ‖x‖ ≤ ‖k‖ + 1 := by
        rw [mem_ball_iff_norm] at hx
        linarith [norm_le_norm_add_norm_sub' x k]
      exact (hR _).trans (mul_le_mul_of_nonneg_right ((h.deriv_growth _).trans (hb _ x hx' v)) hL)
    · exact (h.diff (L x + v)).hasFDerivAt.comp x (L.hasFDerivAt.add_const v)
  have hK : C * (1 + ‖L‖) ^ m * M ≤ C * (2 + ‖L‖) ^ m * M * (1 + ‖L‖) ^ 2 := by
    calc C * (1 + ‖L‖) ^ m * M ≤ C * (2 + ‖L‖) ^ m * M := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  refine ⟨C * (2 + ‖L‖) ^ m * M * (1 + ‖L‖) ^ 2, m, by positivity, fun k => (hder k).differentiableAt, fun k => ?_, fun k => ?_, fun k k' => ?_⟩
  · refine (norm_integral_le_of_norm_le ((hmom 1 zero_le_one).const_mul _) (.of_forall fun v => (h.growth _).trans (hb _ k le_rfl v))).trans ?_
    rw [integral_const_mul, ← hM]
    calc _ = C * (1 + ‖L‖) ^ m * M * (1 + ‖k‖) ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)
  · rw [(hder k).fderiv]
    refine (norm_integral_le_of_norm_le (((hmom 1 zero_le_one).const_mul (C * (1 + ‖L‖) ^ m * (1 + ‖k‖) ^ m)).mul_const ‖L‖)
      (.of_forall fun v => (hR _).trans (mul_le_mul_of_nonneg_right ((h.deriv_growth _).trans (hb _ k le_rfl v)) hL))).trans ?_
    rw [integral_mul_const, integral_const_mul, ← hM]
    calc C * (1 + ‖L‖) ^ m * (1 + ‖k‖) ^ m * M * ‖L‖ ≤ C * (2 + ‖L‖) ^ m * (1 + ‖k‖) ^ m * M * (1 + ‖L‖) ^ 2 := by gcongr <;> nlinarith
      _ = _ := by ring
  · rw [(hder k).fderiv, (hder k').fderiv, ← integral_sub (R.integrable_comp (hdi k)) (R.integrable_comp (hdi k'))]
    have h1 (v : E) : ‖R (fderiv ℝ f (L k + v)) - R (fderiv ℝ f (L k' + v))‖ ≤ C * (2 + ‖L‖) ^ m * (1 + ‖k‖ + ‖k'‖) ^ m * ‖L‖ ^ 2 * ‖k - k'‖ * (1 + ‖v‖) ^ m := by
      rw [← map_sub]
      have h2 : 1 + ‖L k + v‖ + ‖L k' + v‖ ≤ (2 + ‖L‖) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖v‖) := by
        have a1 := (norm_add_le (L k) v).trans (add_le_add (L.le_opNorm k) le_rfl)
        have a2 := (norm_add_le (L k') v).trans (add_le_add (L.le_opNorm k') le_rfl)
        have b1 : 0 ≤ ‖k‖ + ‖k'‖ := by positivity
        have b2 : 0 ≤ ‖L‖ * (‖k‖ + ‖k'‖) := by positivity
        have b3 : 0 ≤ (‖L‖ + 2 * (‖k‖ + ‖k'‖) + ‖L‖ * (‖k‖ + ‖k'‖)) * ‖v‖ := by positivity
        linarith
      calc _ ≤ ‖fderiv ℝ f (L k + v) - fderiv ℝ f (L k' + v)‖ * ‖L‖ := hR _
        _ ≤ (C * (1 + ‖L k + v‖ + ‖L k' + v‖) ^ m * ‖L k + v - (L k' + v)‖) * ‖L‖ := mul_le_mul_of_nonneg_right (h.deriv_lip _ _) hL
        _ ≤ (C * ((2 + ‖L‖) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖v‖)) ^ m * (‖L‖ * ‖k - k'‖)) * ‖L‖ := by
            rw [add_sub_add_right_eq_sub, ← map_sub]
            gcongr
            exact L.le_opNorm _
        _ = _ := by rw [mul_pow, mul_pow]; ring
    refine (norm_integral_le_of_norm_le ((hmom 1 zero_le_one).const_mul _) (.of_forall h1)).trans ?_
    rw [integral_const_mul, ← hM]
    calc _ ≤ C * (2 + ‖L‖) ^ m * (1 + ‖k‖ + ‖k'‖) ^ m * (1 + ‖L‖) ^ 2 * ‖k - k'‖ * M := by gcongr; linarith
      _ = _ := by ring

/-! ### Functions of finitely many spins -/

section Spins

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem opNorm_le_sum (T : (X → ℝ) →L[ℝ] ℝ) : ‖T‖ ≤ ∑ y, |T (Pi.single y 1)| := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun y _ => abs_nonneg _) fun v => ?_
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v y) (norm_nonneg _)

theorem IsTame.isTrialFunction {f : (X → ℝ) → ℝ} (h : IsTame f) : IsTrialFunction f := by
  obtain ⟨C, m, h⟩ := h
  refine ⟨h.diff, ⟨C, m, h.lip⟩, fun y => ⟨C, m, fun x x' => ?_⟩⟩
  have h1 := (fderiv ℝ f x - fderiv ℝ f x').le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one] at h1
  exact h1.trans (h.deriv_lip x x')

omit [DecidableEq X] in
/-- A function of the class `PolyLipschitz` has a common constant for its growth and its Lipschitz bound. -/
theorem growth_of_polyLipschitz {u : (X → ℝ) → ℝ} (hu : PolyLipschitz u) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ (∀ x, |u x| ≤ C * (1 + ‖x‖) ^ m) ∧ ∀ x y, |u x - u y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ := by
  obtain ⟨C, m, h⟩ := hu
  have hp : LowerChainPath.PolyLip |C| m u := ⟨abs_nonneg C, fun x y => (h x y).trans (by gcongr; exact le_abs_self C)⟩
  refine ⟨|u 0| + |C|, m + 1, by positivity, hp.growth, fun x y => (hp.2 x y).trans ?_⟩
  gcongr
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · linarith [norm_nonneg x, norm_nonneg y]
  · exact Nat.le_succ m

theorem isTame_of_isTrialFunction {f : (X → ℝ) → ℝ} (h : IsTrialFunction f) : IsTame f := by
  obtain ⟨C, m, hC, hg, -⟩ := growth_of_polyLipschitz h.polyLipschitz
  choose D n hD hDg hDl using fun y => growth_of_polyLipschitz (h.gradient y)
  have hS : 0 ≤ ∑ y, D y := Finset.sum_nonneg fun y _ => hD y
  have hmn (y : X) : n y ≤ m + ∑ y, n y := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans (Nat.le_add_left _ _)
  have hle : ∑ y, D y ≤ C + ∑ y, D y := le_add_of_nonneg_left hC
  refine ⟨C + ∑ y, D y, m + ∑ y, n y, by positivity, h.differentiable, fun x => (hg x).trans (poly_mono hC (le_add_of_nonneg_right hS) (Nat.le_add_right _ _) (norm_nonneg x)),
    fun x => ?_, fun x x' => ?_⟩
  · refine (opNorm_le_sum _).trans ((Finset.sum_le_sum fun y _ => (hDg y x).trans (poly_mono (hD y) le_rfl (hmn y) (norm_nonneg x))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  · have h1 (y : X) : D y * (1 + ‖x‖ + ‖x'‖) ^ n y ≤ D y * (1 + ‖x‖ + ‖x'‖) ^ (m + ∑ y, n y) := by
      simpa only [add_assoc] using poly_mono (hD y) le_rfl (hmn y) (add_nonneg (norm_nonneg x) (norm_nonneg x'))
    refine (opNorm_le_sum _).trans ((Finset.sum_le_sum fun y _ => (hDl y x x').trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))).trans ?_)
    · rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (norm_nonneg _)

end Spins

end Phi44Eps.Proofs.LowerIdentity
