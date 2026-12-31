module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.Laplace.Laplace01

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Sub`
- `YMFlow.M1.Proofs.Maxwell.Fubini`
- `YMFlow.M1.Proofs.Weak`
- `YMFlow.M1.Proofs.Byparts.Asymp`
- `YMFlow.M1.Proofs.ManySteps.Expect`
- `YMFlow.M1.Proofs.Maxwell.Line`
- `YMFlow.M1.Proofs.Maxwell.Region`
- `YMFlow.M1.Proofs.Quadratic.Maxwell`
- `YMFlow.M1.Proofs.Forms.Maxwell`
- `YMFlow.M1.Proofs.Backstep.Final`
- `YMFlow.M1.Proofs.PerRule.AsmForm`
- `YMFlow.M1.Proofs.Byparts.Near`
- `YMFlow.M1.Proofs.Byparts.Bridge`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open Filter Topology

/-- Growth slower than every power. -/
def SubPow (g : ℝ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, |g x| ≤ x ^ δ

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace.SubPow

open Filter Topology

theorem const (c : ℝ) : SubPow fun _ => c := fun _ hδ =>
  (tendsto_rpow_atTop hδ).eventually_ge_atTop |c|

theorem logpow (a : ℝ) : SubPow fun x => Real.log x ^ a := fun δ hδ => by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hδ).def one_pos,
    eventually_gt_atTop 0] with x hx hx0
  simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 δ)] using hx

theorem add {g h : ℝ → ℝ} (hg : SubPow g) (hh : SubPow h) : SubPow fun x => g x + h x :=
  fun δ hδ => by
  filter_upwards [hg (δ / 2) (by linarith), hh (δ / 2) (by linarith), eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : 0 < δ / 2)).eventually_ge_atTop 2] with x h1 h2 h0 h3
  have h4 : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add h0]; ring_nf
  rw [h4]
  calc |g x + h x| ≤ |g x| + |h x| := abs_add_le _ _
    _ ≤ x ^ (δ / 2) + x ^ (δ / 2) := add_le_add h1 h2
    _ ≤ x ^ (δ / 2) * x ^ (δ / 2) := by nlinarith

theorem mul {g h : ℝ → ℝ} (hg : SubPow g) (hh : SubPow h) : SubPow fun x => g x * h x :=
  fun δ hδ => by
  filter_upwards [hg (δ / 2) (by linarith), hh (δ / 2) (by linarith), eventually_gt_atTop 0]
    with x h1 h2 h0
  have h4 : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add h0]; ring_nf
  rw [h4, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.rpow_pos_of_pos h0 _).le

theorem pow {g : ℝ → ℝ} (hg : SubPow g) (n : ℕ) : SubPow fun x => g x ^ n := by
  induction n with
  | zero => simpa using SubPow.const 1
  | succ n ih => simpa [pow_succ] using ih.mul hg

theorem congr {g h : ℝ → ℝ} (hg : SubPow g) (he : ∀ x, g x = h x) : SubPow h := by
  have : g = h := funext he
  exact this ▸ hg

end YMFlow.Lib.Laplace.SubPow

namespace YMFlow.Lib.Laplace

open MeasureTheory Set
open YMFlow

/-- The momentum `(y₀, y₁, y₂, x)`. -/
def kpt (y : Fin 3 → ℝ) (x : ℝ) : Dir → ℝ := Fin.snoc (α := fun _ => ℝ) y x

@[simp] theorem kpt_castSucc (y : Fin 3 → ℝ) (x : ℝ) (j : Fin 3) : kpt y x j.castSucc = y j := by
  simp [kpt]

theorem kpt_last (y : Fin 3 → ℝ) (x : ℝ) : kpt y x (Fin.last 3) = x :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

theorem kpt_zero (y : Fin 3 → ℝ) (x : ℝ) : kpt y x 0 = y 0 := kpt_castSucc y x 0

theorem kpt_one (y : Fin 3 → ℝ) (x : ℝ) : kpt y x 1 = y 1 := kpt_castSucc y x 1

theorem kpt_two (y : Fin 3 → ℝ) (x : ℝ) : kpt y x 2 = y 2 := kpt_castSucc y x 2

@[simp] theorem kpt_three (y : Fin 3 → ℝ) (x : ℝ) : kpt y x 3 = x := kpt_last y x

theorem forall_dir_kpt (P : ℝ → Prop) (y : Fin 3 → ℝ) (x : ℝ) :
    (∀ α : Dir, P (kpt y x α)) ↔ (∀ j, P (y j)) ∧ P x := by
  rw [Fin.forall_fin_succ']
  simp

theorem prod_dir_kpt (f : ℝ → ℝ) (y : Fin 3 → ℝ) (x : ℝ) :
    ∏ α : Dir, f (kpt y x α) = (∏ j, f (y j)) * f x := by
  rw [Fin.prod_univ_castSucc]
  simp

/-- The cube `[-π,π]³`. -/
def box3 : Set (Fin 3 → ℝ) := Set.pi univ fun _ => Icc (-Real.pi) Real.pi

theorem measurableSet_box3 : MeasurableSet box3 := MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem kpt_mem_kbox {y : Fin 3 → ℝ} {x : ℝ} : kpt y x ∈ kbox ↔ y ∈ box3 ∧ x ∈ Icc (-Real.pi) Real.pi := by
  unfold kbox box3
  rw [← pi_univ_Icc, mem_univ_pi, mem_univ_pi]
  exact forall_dir_kpt (fun t => t ∈ Icc (-Real.pi) Real.pi) y x

lemma symm_apply (p : ℝ × (Fin 3 → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm p = kpt p.2 p.1 := by
  change Fin.insertNth (α := fun _ => ℝ) (Fin.last 3) p.1 p.2 = _
  exact Fin.insertNth_last' _ _

theorem integrable_kpt_univ {F : (Dir → ℝ) → ℂ} (hF : Integrable F) :
    Integrable (fun p : ℝ × (Fin 3 → ℝ) => F (kpt p.2 p.1)) (volume.prod volume) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have h2 : (fun p : ℝ × (Fin 3 → ℝ) => F (kpt p.2 p.1)) =
      F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm := by
    funext p
    simp only [Function.comp_apply, symm_apply]
  rw [h2]
  exact this

/-- Fubini on `ℝ⁴`. -/
theorem integral_split_univ (F : (Dir → ℝ) → ℂ) (hF : Integrable F) :
    ∫ k, F k = ∫ y : Fin 3 → ℝ, ∫ x : ℝ, F (kpt y x) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have h1 := he.integral_comp' F
  rw [← h1]
  simp_rw [symm_apply]
  exact integral_prod_symm _ (integrable_kpt_univ hF)

/-- Fubini on `[-π,π]⁴`. -/
theorem integral_split_box (F : (Dir → ℝ) → ℂ) (hF : IntegrableOn F kbox) :
    ∫ k in kbox, F k = ∫ y in box3, ∫ x in Icc (-Real.pi) Real.pi, F (kpt y x) := by
  have hm : MeasurableSet kbox := measurableSet_Icc
  rw [← integral_indicator hm, integral_split_univ _ ((integrable_indicator_iff hm).2 hF),
    ← integral_indicator measurableSet_box3]
  congr 1
  funext y
  by_cases hy : y ∈ box3
  · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
    congr 1
    funext x
    by_cases hx : x ∈ Icc (-Real.pi) Real.pi
    · rw [indicator_of_mem (kpt_mem_kbox.2 ⟨hy, hx⟩), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx (kpt_mem_kbox.1 h).2), indicator_of_notMem hx]
  · rw [indicator_of_notMem hy]
    simp only [indicator_of_notMem (fun h => hy (kpt_mem_kbox.1 h).1), integral_zero]

/-- The bound by iterated integrals on `[-π,π]⁴`. -/
theorem norm_integral_box_le (F : (Dir → ℝ) → ℂ) (hF : IntegrableOn F kbox) (B : (Fin 3 → ℝ) → ℝ)
    (hB : IntegrableOn B box3)
    (hb : ∀ y ∈ box3, (∀ j, y j ≠ 0) → ‖∫ x in Icc (-Real.pi) Real.pi, F (kpt y x)‖ ≤ B y) :
    ‖∫ k in kbox, F k‖ ≤ ∫ y in box3, B y := by
  rw [integral_split_box F hF]
  refine norm_integral_le_of_norm_le hB ?_
  have h0 : ∀ᵐ y : Fin 3 → ℝ, ∀ j, y j ≠ 0 := by
    rw [ae_all_iff]
    intro j
    exact Measure.ae_eval_ne (fun _ => volume) j 0
  rw [ae_restrict_iff' measurableSet_box3]
  filter_upwards [h0] with y hy hyb
  exact hb y hyb hy

/-- A product of integrable functions of the three coordinates is integrable on `[-π,π]³`. -/
theorem integrableOn_box3_prod (f : ℝ → ℝ) (hf : IntegrableOn f (Icc (-Real.pi) Real.pi)) :
    IntegrableOn (fun y : Fin 3 → ℝ => ∏ j, f (y j)) box3 := by
  unfold IntegrableOn box3
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun _ => f) fun _ => hf

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

theorem kappa_pos (N : ℕ) (hN : 2 ≤ N) : 0 < _root_.YMFlow.kappa N := by
  have h : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold _root_.YMFlow.kappa
  have := Real.pi_pos
  positivity

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology

/-- `s ℓ^k ≤ α^{-1/4}` eventually. -/
theorem ev_s_log (k : ℝ) : ∀ᶠ β : ℝ in atTop,
    β ^ (-(1 / 2 : ℝ)) * Real.log β ^ k ≤ β ^ (-(1 / 4 : ℝ)) ∧ 0 < Real.log β ^ k := by
  filter_upwards [SubPow.logpow k (1 / 4) (by norm_num), eventually_gt_atTop 1] with β h1 h0
  have hb : 0 < β := by linarith
  have hl : 0 < Real.log β := Real.log_pos h0
  refine ⟨?_, Real.rpow_pos_of_pos hl k⟩
  have h2 : β ^ (-(1 / 4 : ℝ)) = β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (Real.rpow_pos_of_pos hb _).le

theorem ev_small {r : ℝ} (hr : 0 < r) : ∀ᶠ β : ℝ in atTop, β ^ (-(1 / 4 : ℝ)) < r :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (gt_mem_nhds hr)

theorem ev_log_ge (a : ℝ) : ∀ᶠ β : ℝ in atTop, a ≤ Real.log β :=
  Real.tendsto_log_atTop.eventually_ge_atTop a

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory ProbabilityTheory YMFlow
variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem tupleRadius_ge {l : ℕ} (es : Fin l → Link ℤ) (s : Fin l) :
    pdist (es s).1 0 ≤ tupleRadius es :=
  Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ s)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Matrix Set Metric
open YMFlow

theorem abs_le_norm_kpt (y : Fin 3 → ℝ) (x : ℝ) : |x| ≤ ‖kpt y x‖ := by
  have := norm_le_pi_norm (kpt y x) 3
  rwa [kpt_three, Real.norm_eq_abs] at this

theorem abs_y_le_norm_kpt (y : Fin 3 → ℝ) (x : ℝ) (j : Fin 3) : |y j| ≤ ‖kpt y x‖ := by
  have := norm_le_pi_norm (kpt y x) j.castSucc
  rwa [kpt_castSucc, Real.norm_eq_abs] at this

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Set Metric Filter Topology MeasureTheory
open YMFlow

theorem Ghat_offdiag (b r m : ℕ) (z : Dir → ℂ) {i j : Dir} (h : i ≠ j) : Ghat b r m z i j = 0 := by
  unfold Ghat tjz
  simp [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]

theorem intervalIntegrable_abs_rpow {e : ℝ} (he : -1 < e) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ e) volume a b := by
  have h0 : ∀ c, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ e) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' he).congr ?_
    intro x hx
    rw [Set.uIoc_of_le hc] at hx
    simp only [abs_of_pos hx.1]
  have h1 : ∀ c, IntervalIntegrable (fun x : ℝ => |x| ^ e) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h0 c hc
    · rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_zero, abs_neg] using h0 (-c) (by linarith)
  exact (h1 a).symm.trans (h1 b)

/-- `‖k‖⁻³ ≤ Π_α |k_α|^{-3/4}`. -/
theorem inv_norm_cube_le {y : Fin 3 → ℝ} {x : ℝ} (hy : ∀ j, y j ≠ 0) (hx : x ≠ 0) :
    (‖kpt y x‖ ^ 3)⁻¹ ≤ (∏ j, |y j| ^ (-(3 / 4) : ℝ)) * |x| ^ (-(3 / 4) : ℝ) := by
  set n := ‖kpt y x‖
  have hn : 0 < n := lt_of_lt_of_le (abs_pos.2 hx) (abs_le_norm_kpt y x)
  have h : (n ^ 3)⁻¹ = n ^ (-(3 / 4) : ℝ) * n ^ (-(3 / 4) : ℝ) * n ^ (-(3 / 4) : ℝ) *
      n ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn,
      show (-(3 / 4) + -(3 / 4) + -(3 / 4) + -(3 / 4) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hn.le, Real.rpow_natCast]
  have hl : ∀ {t : ℝ}, t ≠ 0 → |t| ≤ n → n ^ (-(3 / 4) : ℝ) ≤ |t| ^ (-(3 / 4) : ℝ) :=
    fun ht htn => Real.rpow_le_rpow_of_nonpos (abs_pos.2 ht) htn (by norm_num)
  have h0 := hl (hy 0) (abs_y_le_norm_kpt y x 0)
  have h1 := hl (hy 1) (abs_y_le_norm_kpt y x 1)
  have h2 := hl (hy 2) (abs_y_le_norm_kpt y x 2)
  have h3 := hl hx (abs_le_norm_kpt y x)
  rw [h, Fin.prod_univ_three]
  gcongr

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {F : Kern}

/-- The momentum `t e₀`. -/
def te0 (t : ℝ) : Dir → ℝ := fun a => if a = 0 then t else 0

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow

theorem symbolK0_te0 (t : ℝ) : symbolK0 (te0 t) 1 1 = (((2 * Real.sin (t / 2)) ^ 2 : ℝ) : ℂ) := by
  have h1 : hvec (te0 t) 1 = 0 := by simp [hvec, te0]
  have h2 : hsq (te0 t) = (2 * Real.sin (t / 2)) ^ 2 := by
    unfold hsq
    simp only [Fin.sum_univ_four]
    have e0 : hvec (te0 t) 0 = Complex.exp (Complex.I * t) - 1 := by simp [hvec, te0]
    have e1 : hvec (te0 t) 1 = 0 := h1
    have e2 : hvec (te0 t) 2 = 0 := by simp [hvec, te0]
    have e3 : hvec (te0 t) 3 = 0 := by simp [hvec, te0]
    rw [e0, e1, e2, e3, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * t) - 1).re = Real.cos t - 1 := by
      rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re]; simp
    have him : (Complex.exp (Complex.I * t) - 1).im = Real.sin t := by
      rw [Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im]; simp
    rw [hre, him]
    have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      have h' := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      nlinarith
    have := Real.sin_sq_add_cos_sq t
    simp only [map_zero]
    rw [hc] at this ⊢
    nlinarith
  unfold symbolK0
  simp [Matrix.vecMulVec_apply, h1, h2]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {F : Kern}

theorem kEuc_te0 (t : ℝ) : kEuc (te0 t) = |t| := by
  unfold kEuc te0
  simp [Real.sqrt_sq_eq_abs]

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open scoped ENNReal
open MeasureTheory YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem kappa_b_nonneg : 0 ≤ kappa N * Real.log K.b := by
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  have : 0 ≤ kappa N := by unfold kappa; positivity
  exact mul_nonneg this (Real.log_nonneg hb)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open scoped ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_form_zero {l : ℕ} : ‖(0 : Lie N [×l]→L[ℝ] ℝ)‖ = 0 :=
  @norm_zero (Lie N [×l]→L[ℝ] ℝ) _

theorem derivForm_vanish (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) {l : ℕ}
    (f : Fin l → Link ℤ) (h : ∃ i, f i ∉ X) : derivForm G X l f = 0 := by
  unfold derivForm
  rw [dif_neg]
  obtain ⟨i, hi⟩ := h
  intro hh
  exact hi (hh i)

theorem tsum_apply_eq {ι : Type*} {l : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ι → ContinuousMultilinearMap ℝ (fun _ : Fin l => E) ℝ) (hD : Summable fun t => ‖D t‖)
    (m : Fin l → E) : (∑' t, D t) m = ∑' t, D t m :=
  ContinuousMultilinearMap.tsum_eval hD.of_norm m

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The number `#bY`-type factor `e·4(2 + 8r)⁴`. -/
def cnt (r : ℝ) : ℝ := Real.exp 1 * (4 * (2 + 8 * r) ^ 4)

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Metric YMFlow Matrix Filter
open scoped ENNReal

theorem cnt_mono {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') : cnt r ≤ cnt r' := by
  unfold cnt
  have : (2 + 8 * r) ^ 4 ≤ (2 + 8 * r') ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have := Real.exp_pos 1
  nlinarith

theorem subPow_cnt {g : ℝ → ℝ} (hg : SubPow g) : SubPow fun x => cnt (g x) :=
  (SubPow.const _).mul ((SubPow.const 4).mul (((SubPow.const 2).add
    ((SubPow.const 8).mul hg)).pow 4))

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The a priori bound of `P` on the support of `χ̂`. -/
def PmB (c Col : ℝ) : ℝ :=
  c⁻¹ * (2 * YMFlow.Lib.Misc.L7 S * cnt (((S.RY + 1) * K.b : ℕ) : ℝ) +
    Col * (Real.log (F.βs m) ^ D * cnt (S.RY : ℝ)))

end YMFlow.Lib.Laplace
