module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Step
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Haar.Haar03
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09

/-!
# YMFlow.Lib.Misc.Misc10

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondLaw.Disint`
- `YMFlow.M1.Proofs.Covariance.FrSym`
- `YMFlow.M1.Proofs.Covariance.GField`
- `YMFlow.M1.Proofs.Covariance.Step`
- `YMFlow.M1.Proofs.F2_2.Bound`
- `YMFlow.M1.Proofs.F2_3.Moment4`
- `YMFlow.M1.Proofs.F2_6.ExpMat`
- `YMFlow.M1.Proofs.F2_6.LieExp`
- `YMFlow.M1.Proofs.Fluctuation.Coercive`
- `YMFlow.M1.Proofs.Fluctuation.QF`
- `YMFlow.M1.Proofs.Joint.Mixture`
- `YMFlow.M1.Proofs.Km.Legendre`
- `YMFlow.M1.Proofs.Legendre.Integ`
- `YMFlow.M1.Proofs.Quadratic.Tensor`
- `YMFlow.M1.Proofs.SU.Exist`
- `YMFlow.M1.Proofs.Stability.Symb2`
- `YMFlow.M1.Proofs.Taylor.Act1`
- `YMFlow.M1.Proofs.TreeGauge.Bound`
- `YMFlow.M2.Proofs.BypartsP.GaugeH`
- `YMFlow.M1.Proofs.Analytic.PartB`
- `YMFlow.M1.Proofs.Chessboard.Iterate`
- `YMFlow.M1.Proofs.CondLaw.Cond`
- `YMFlow.M1.Proofs.Backstep.Small`
- `YMFlow.M1.Proofs.Covariance.Psd`
- `YMFlow.M1.Proofs.Data.Terms`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem lintegral_condLaw (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (f : F.Fine m × Ω (F.side (m + 1)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂(F.condLaw m hm1 V) =
      (∫⁻ p, F.condDensity m hm1 V p ∂nu F m)⁻¹ * ∫⁻ p, F.condDensity m hm1 V p * f p ∂nu F m := by
  unfold Flow.condLaw
  rw [lintegral_smul_measure, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_withDensity_eq_lintegral_mul _ (measurable_cdV F m hm1 V) hf]
  rfl

theorem measurable_lintegral_condLaw (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (g : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞) (hg : Measurable g) :
    Measurable fun V => ∫⁻ q, g (q, V) ∂(F.condLaw m hm1 V) := by
  have h1 : ∀ V, ∫⁻ q, g (q, V) ∂(F.condLaw m hm1 V) =
      (∫⁻ p, F.condDensity m hm1 V p ∂nu F m)⁻¹ *
        ∫⁻ p, F.condDensity m hm1 V p * g (p, V) ∂nu F m := fun V =>
    lintegral_condLaw F m hm1 V _ (hg.comp (measurable_id.prodMk measurable_const))
  simp_rw [h1]
  have hc : Measurable fun x : F.Coarse m × (F.Fine m × Ω (F.side (m + 1))) =>
      F.condDensity m hm1 x.1 x.2 := (measurable_cd F m hm1).comp measurable_swap
  have hc2 : Measurable fun x : F.Coarse m × (F.Fine m × Ω (F.side (m + 1))) =>
      F.condDensity m hm1 x.1 x.2 * g (x.2, x.1) := hc.mul (hg.comp measurable_swap)
  exact hc.lintegral_prod_right'.inv.mul hc2.lintegral_prod_right'

theorem measurable_condLaw_apply (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : Set _)
    (hS : MeasurableSet S) : Measurable fun V => F.condLaw m hm1 V S := by
  have := measurable_lintegral_condLaw F m hm1 (fun p => S.indicator 1 p.1)
    (measurable_one.indicator hS |>.comp measurable_fst)
  simpa [lintegral_indicator_one hS] using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
open scoped Matrix

theorem kdot_add (k : Dir → ℝ) (x y : Pt ℤ) : kdot k (x + y) = kdot k x + kdot k y := by
  simp [kdot, mul_add, Finset.sum_add_distrib]

theorem kdot_zero (k : Dir → ℝ) : kdot k 0 = 0 := by simp [kdot]

theorem ewave_add' (k : Dir → ℝ) (x y : Pt ℤ) : ewave k (x + y) = ewave k x * ewave k y := by
  unfold ewave
  rw [kdot_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix
variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The coordinate `⟨t_a, Y(e)⟩` of a Lie algebra valued field. -/
def yc (Y : Ω → Field ℤ (Lie N)) (e : Link ℤ) (a : LieIdx N) (ω : Ω) : ℝ :=
  inner ℝ (lieBasis N a) (Y ω e)

theorem measurable_yc {Y : Ω → Field ℤ (Lie N)} (hY : Measurable Y) (e : Link ℤ) (a : LieIdx N) :
    Measurable (yc Y e a) :=
  (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply e).comp hY)

theorem yc_law [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) (e : Link ℤ) (a : LieIdx N) :
    P.map (yc Y e a) = gaussianReal 0 (Γ (e, a) (e, a)).toNNReal := by
  classical
  obtain ⟨hpsd, hlaw⟩ := hY.2 1 (fun _ => e)
  have hm := measurable_coordVecC hY.1 (fun _ : Fin 1 => e)
  have h1 : yc Y e a = (fun x : EuclideanSpace ℝ (Fin 1 × LieIdx N) => x ((0 : Fin 1), a)) ∘
      fun ω => coordVec (Y ω) (fun _ : Fin 1 => e) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) hm, hlaw]
  have := (measurePreserving_eval_multivariateGaussian (μ := 0) hpsd (i := ((0 : Fin 1), a))).map_eq
  simpa [covMatGen] using this

theorem yc_memLp [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) (e : Link ℤ) (a : LieIdx N) : MemLp (yc Y e a) 2 P := by
  have h := memLp_id_gaussianReal (μ := 0) (v := (Γ (e, a) (e, a)).toNNReal) 2
  rw [← yc_law hY e a] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_yc hY.1 e a).aemeasurable).1 h

theorem yc_second [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) (e e' : Link ℤ) (a a' : LieIdx N) :
    ∫ ω, yc Y e a ω * yc Y e' a' ω ∂P = Γ (e, a) (e', a') := by
  classical
  obtain ⟨hpsd, hlaw⟩ := hY.2 2 ![e, e']
  have hm := measurable_coordVecC hY.1 ![e, e']
  have h1 : (fun ω => yc Y e a ω * yc Y e' a' ω) =
      (fun x : EuclideanSpace ℝ (Fin 2 × LieIdx N) => x ((0 : Fin 2), a) * x ((1 : Fin 2), a')) ∘
      fun ω => coordVec (Y ω) ![e, e'] := rfl
  have hF : Measurable (fun x : EuclideanSpace ℝ (Fin 2 × LieIdx N) => x ((0 : Fin 2), a) * x ((1 : Fin 2), a')) := by
    fun_prop
  have h2 : ∫ ω, (fun x : EuclideanSpace ℝ (Fin 2 × LieIdx N) => x ((0 : Fin 2), a) * x ((1 : Fin 2), a'))
      (coordVec (Y ω) ![e, e']) ∂P = _ := (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
  rw [h1]
  refine h2.trans ?_
  rw [hlaw]
  have hc := covariance_eval_multivariateGaussian (μ := 0) hpsd ((0 : Fin 2), a) ((1 : Fin 2), a')
  have hmem : ∀ p : Fin 2 × LieIdx N, MemLp (fun x : EuclideanSpace ℝ (Fin 2 × LieIdx N) => x p) 2
      (multivariateGaussian 0 (covMatGen Γ ![e, e'])) := fun p => by
    have := (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (covMatGen Γ ![e, e'])))
    exact (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin 2 × LieIdx N) →L[ℝ] ℝ).comp_memLp' this
  rw [covariance_eq_sub (hmem _) (hmem _)] at hc
  have hz : ∀ p : Fin 2 × LieIdx N,
      ∫ x, x p ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × LieIdx N)) (covMatGen Γ ![e, e'])) = 0 := by
    intro p
    have := integral_id_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2 × LieIdx N)))
      (S := covMatGen Γ ![e, e'])
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 × LieIdx N) => v p) this
    simp only [PiLp.zero_apply] at h2
    rw [← h2]
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2 × LieIdx N) => x)
        (multivariateGaussian 0 (covMatGen Γ ![e, e'])) := IsGaussian.integrable_id
    exact (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin 2 × LieIdx N) →L[ℝ] ℝ).integral_comp_comm hint
  simp only [Pi.mul_apply, hz, mul_zero, sub_zero] at hc
  simpa [covMatGen] using hc

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem l2sq_zero : l2sq (0 : Field ℤ ℝ) = 0 := by simp [l2sq]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Metric Function

theorem iterate_pderiv_update {d : ℕ} (i : Fin d) (k : ℕ) :
    ∀ (g : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) (t : ℂ),
      ((Facts.pderiv i)^[k] g) (update z i t) = deriv^[k] (fun w => g (update z i w)) t := by
  induction k with
  | zero => intro g z t; simp
  | succ k ih =>
    intro g z t
    rw [iterate_succ_apply', iterate_succ_apply', pderiv_update]
    congr 1
    funext w
    exact ih g z w

theorem bound_foldr {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) {ρ : Fin d → ℝ}
    {w : Fin d → ℂ} {f : (Fin d → ℂ) → ℂ} {M : ℝ} (hρ : ∀ i, 0 < ρ i)
    (hP : {z : Fin d → ℂ | ∀ i, ‖z i - w i‖ ≤ ρ i} ⊆ U) (hf : Facts.IsSepHolo f U)
    (hM : ∀ z : Fin d → ℂ, (∀ i, ‖z i - w i‖ ≤ ρ i) → ‖f z‖ ≤ M) (γ : Fin d → ℕ)
    (l : List (Fin d)) : l.Nodup → ∀ z : Fin d → ℂ, (∀ i, ‖z i - w i‖ ≤ ρ i) →
      (∀ j ∈ l, z j = w j) →
      ‖l.foldr (fun i g => (Facts.pderiv i)^[γ i] g) f z‖ ≤
        (l.map fun j => ((γ j).factorial : ℝ) * (ρ j)⁻¹ ^ γ j).prod * M := by
  induction l with
  | nil => intro _ z hz _; simpa using hM z hz
  | cons i l ih =>
    intro hnd z hz hzl
    rw [List.nodup_cons] at hnd
    set G := l.foldr (fun i g => (Facts.pderiv i)^[γ i] g) f with hG
    have hGs : Facts.IsSepHolo G U := isSepHolo_foldr hU γ hf l
    set B : ℝ := (l.map fun j => ((γ j).factorial : ℝ) * (ρ j)⁻¹ ^ γ j).prod * M with hB
    have hzi : z i = w i := hzl i (by simp)
    -- the slice stays in the polydisc, with the coordinates of `l` fixed
    have hmem : ∀ t : ℂ, ‖t - w i‖ ≤ ρ i → (∀ k, ‖update z i t k - w k‖ ≤ ρ k) := by
      intro t ht k
      by_cases hk : k = i
      · subst hk; simpa using ht
      · rw [update_of_ne hk]; exact hz k
    have hfix : ∀ t : ℂ, ∀ j ∈ l, update z i t j = w j := by
      intro t j hj
      have : j ≠ i := fun h => hnd.1 (h ▸ hj)
      rw [update_of_ne this]
      exact hzl j (List.mem_cons_of_mem _ hj)
    have hbd : ∀ t : ℂ, ‖t - w i‖ ≤ ρ i → ‖G (update z i t)‖ ≤ B := fun t ht =>
      ih hnd.2 _ (hmem t ht) (hfix t)
    have hdiff : ∀ t : ℂ, ‖t - w i‖ ≤ ρ i → DifferentiableAt ℂ (fun s => G (update z i s)) t := by
      intro t ht
      have := hGs.2 (update z i t) (hP (hmem t ht)) i
      simpa [update_idem] using this
    have hcl : DiffContOnCl ℂ (fun s => G (update z i s)) (ball (w i) (ρ i)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (hρ i).ne']
      intro t ht
      exact (hdiff t (by simpa [dist_eq_norm] using ht)).differentiableWithinAt
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (γ i) (hρ i) hcl
      (C := B) (fun t ht => hbd t (by simpa [dist_eq_norm] using (sphere_subset_closedBall ht)))
    rw [iteratedDeriv_eq_iterate] at hcau
    have hz' : update z i (w i) = z := by rw [← hzi]; exact update_eq_self i z
    have e : ((Facts.pderiv i)^[γ i] G) z = deriv^[γ i] (fun s => G (update z i s)) (w i) := by
      rw [← iterate_pderiv_update i (γ i) G z (w i), hz']
    rw [List.foldr_cons, ← hG, e, List.map_cons, List.prod_cons]
    refine hcau.trans (le_of_eq ?_)
    rw [hB, inv_pow]
    field_simp [(pow_pos (hρ i) (γ i)).ne']

/-- Cauchy's estimate at the centre. -/
theorem cauchy_bound {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U) {ρ : Fin d → ℝ}
    {w : Fin d → ℂ} {f : (Fin d → ℂ) → ℂ} {M : ℝ} (hρ : ∀ i, 0 < ρ i)
    (hP : {z : Fin d → ℂ | ∀ i, ‖z i - w i‖ ≤ ρ i} ⊆ U) (hf : Facts.IsSepHolo f U)
    (hM : ∀ z : Fin d → ℂ, (∀ i, ‖z i - w i‖ ≤ ρ i) → ‖f z‖ ≤ M) (γ : Fin d → ℕ) :
    ‖Facts.pderivMulti γ f w‖ ≤ (∏ i, ((γ i).factorial : ℝ)) * M * ∏ i, (ρ i)⁻¹ ^ γ i := by
  have := bound_foldr hU hρ hP hf hM γ (List.finRange d) (List.nodup_finRange d) w
    (fun i => by simpa using (hρ i).le) (fun j _ => rfl)
  rw [← Fin.prod_univ_def] at this
  rw [Finset.prod_mul_distrib] at this
  unfold Facts.pderivMulti
  calc _ ≤ _ := this
    _ = _ := by ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hasFDerivAt_cc (m : EuclideanSpace ℝ ι) (j : ι) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun x : EuclideanSpace ℝ ι => x j - m j) (EuclideanSpace.proj j : _ →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (m j)

omit [DecidableEq ι] in
theorem contDiff_cc (m : EuclideanSpace ℝ ι) (j : ι) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι => x j - m j) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).sub contDiff_const

omit [Fintype ι] in
theorem proj_single (j a : ι) :
    (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ ι →L[ℝ] ℝ) (EuclideanSpace.single a 1) =
      if j = a then 1 else 0 := by
  simp

omit [DecidableEq ι] in
theorem bound_cc (m : EuclideanSpace ℝ ι) (j : ι) (x : EuclideanSpace ℝ ι) :
    |x j - m j| ≤ (1 + ‖m‖) * (1 + ‖x‖) ^ 1 ∧
      ‖fderiv ℝ (fun x : EuclideanSpace ℝ ι => x j - m j) x‖ ≤ (1 + ‖m‖) * (1 + ‖x‖) ^ 1 := by
  have h1 : |x j| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x j
  have h2 : |m j| ≤ ‖m‖ := by simpa using PiLp.norm_apply_le m j
  have hm := norm_nonneg m
  have hx := norm_nonneg x
  constructor
  · calc |x j - m j| ≤ |x j| + |m j| := abs_sub _ _
      _ ≤ _ := by nlinarith [mul_nonneg hm hx]
  · rw [(hasFDerivAt_cc m j x).fderiv]
    have : ‖(EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        simpa using PiLp.norm_apply_le y j
    nlinarith [mul_nonneg hm hx]

/-- Functions of class `C¹` which grow at most polynomially together with their derivative. -/
def Poly1 (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ (C : ℝ) (q : ℕ), ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ q ∧
    ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ q

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc.Poly1

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mul {f g : EuclideanSpace ℝ ι → ℝ} (hf : Poly1 f) (hg : Poly1 g) :
    Poly1 (fun x => f x * g x) := by
  obtain ⟨hf1, C, q, hb⟩ := hf
  obtain ⟨hg1, C', q', hb'⟩ := hg
  have hC := YMFlow.Lib.Gaussian.bound_nonneg hb
  have hC' := YMFlow.Lib.Gaussian.bound_nonneg hb'
  refine ⟨hf1.mul hg1, 2 * C * C', q + q', fun x => ?_⟩
  have a1 := (hb x).1
  have a2 := (hb x).2
  have b1 := (hb' x).1
  have b2 := (hb' x).2
  have key : (C * (1 + ‖x‖) ^ q) * (C' * (1 + ‖x‖) ^ q') = C * C' * (1 + ‖x‖) ^ (q + q') := by
    rw [pow_add]; ring
  have key' : (C' * (1 + ‖x‖) ^ q') * (C * (1 + ‖x‖) ^ q) = C * C' * (1 + ‖x‖) ^ (q + q') := by
    rw [pow_add]; ring
  have hP : 0 ≤ C * C' * (1 + ‖x‖) ^ (q + q') := by positivity
  constructor
  · rw [abs_mul]
    calc |f x| * |g x| ≤ (C * (1 + ‖x‖) ^ q) * (C' * (1 + ‖x‖) ^ q') :=
          mul_le_mul a1 b1 (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [key]; nlinarith
  · have hd : fderiv ℝ (fun x => f x * g x) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
      fderiv_mul (hf1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x)
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |f x| * ‖fderiv ℝ g x‖ ≤ (C * (1 + ‖x‖) ^ q) * (C' * (1 + ‖x‖) ^ q') :=
      mul_le_mul a1 b2 (norm_nonneg _) (by positivity)
    have t2 : |g x| * ‖fderiv ℝ f x‖ ≤ (C' * (1 + ‖x‖) ^ q') * (C * (1 + ‖x‖) ^ q) :=
      mul_le_mul b1 a2 (norm_nonneg _) (by positivity)
    rw [key] at t1
    rw [key'] at t2
    nlinarith

end YMFlow.Lib.Misc.Poly1

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem poly1_cc (m : EuclideanSpace ℝ ι) (j : ι) :
    Poly1 (fun x : EuclideanSpace ℝ ι => x j - m j) :=
  ⟨contDiff_cc m j, 1 + ‖m‖, 1, bound_cc m j⟩

theorem memLp_cc (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (j : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι => x j - m j) 2 (multivariateGaussian m Γ) := by
  have h := IsGaussian.memLp_dual (multivariateGaussian m Γ)
    (EuclideanSpace.proj (𝕜 := ℝ) j : StrongDual ℝ (EuclideanSpace ℝ ι)) 2 (by simp)
  exact h.sub (memLp_const (m j))

theorem integrable_cc_mul (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (j k : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => (x j - m j) * (x k - m k))
      (multivariateGaussian m Γ) :=
  (memLp_cc m j).integrable_mul (memLp_cc m k)

theorem second_moment (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (i k : ι) :
    ∫ x, (x i - m i) * (x k - m k) ∂(multivariateGaussian m Γ) = Γ i k := by
  obtain ⟨hk, C, q, hb⟩ := poly1_cc m k
  rw [YMFlow.Lib.Gaussian.ibp m hΓ _ hk C q hb i]
  have : ∀ j, ∫ x, fderiv ℝ (fun x : EuclideanSpace ℝ ι => x k - m k) x (EuclideanSpace.single j 1)
      ∂(multivariateGaussian m Γ) = if k = j then 1 else 0 := by
    intro j
    simp_rw [(hasFDerivAt_cc m k _).fderiv, proj_single]
    split_ifs <;> simp
  simp_rw [this]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem symm_of_posSemidef {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef) (a b : ι) : Γ a b = Γ b a := by
  simpa using (hΓ.isHermitian.apply a b).symm

theorem fourth_moment (m : EuclideanSpace ℝ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosSemidef)
    (i j k l : ι) :
    ∫ x, (x i - m i) * (x j - m j) * (x k - m k) * (x l - m l) ∂(multivariateGaussian m Γ) =
      Γ i j * Γ k l + Γ i k * Γ j l + Γ i l * Γ j k := by
  obtain ⟨hF, C, q, hb⟩ := (((poly1_cc m j).mul (poly1_cc m k)).mul (poly1_cc m l) :
    Poly1 (fun x : EuclideanSpace ℝ ι => (x j - m j) * (x k - m k) * (x l - m l)))
  have e0 : ∀ x : EuclideanSpace ℝ ι, (x i - m i) * (x j - m j) * (x k - m k) * (x l - m l) =
      (x i - m i) * ((x j - m j) * (x k - m k) * (x l - m l)) := fun x => by ring
  simp_rw [e0]
  rw [YMFlow.Lib.Gaussian.ibp m hΓ _ hF C q hb i]
  have hd : ∀ (x : EuclideanSpace ℝ ι) (a : ι),
      fderiv ℝ (fun x : EuclideanSpace ℝ ι => (x j - m j) * (x k - m k) * (x l - m l)) x
        (EuclideanSpace.single a 1) =
      (if l = a then 1 else 0) * ((x j - m j) * (x k - m k)) +
      (if k = a then 1 else 0) * ((x l - m l) * (x j - m j)) +
      (if j = a then 1 else 0) * ((x l - m l) * (x k - m k)) := by
    intro x a
    have h : HasFDerivAt (fun x : EuclideanSpace ℝ ι => (x j - m j) * (x k - m k) * (x l - m l)) _ x :=
      ((hasFDerivAt_cc m j x).mul (hasFDerivAt_cc m k x)).mul (hasFDerivAt_cc m l x)
    rw [h.fderiv]
    simp only [Pi.mul_apply, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, proj_single, smul_eq_mul]
    ring
  have hA : ∀ a : ι, ∫ x, fderiv ℝ (fun x : EuclideanSpace ℝ ι =>
      (x j - m j) * (x k - m k) * (x l - m l)) x (EuclideanSpace.single a 1)
        ∂(multivariateGaussian m Γ) =
      (if l = a then 1 else 0) * Γ j k + (if k = a then 1 else 0) * Γ l j +
        (if j = a then 1 else 0) * Γ l k := by
    intro a
    simp_rw [hd]
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
      second_moment m hΓ, second_moment m hΓ, second_moment m hΓ]
    · exact (integrable_cc_mul m j k).const_mul _
    · exact (integrable_cc_mul m l j).const_mul _
    · exact ((integrable_cc_mul m j k).const_mul _).add ((integrable_cc_mul m l j).const_mul _)
    · exact (integrable_cc_mul m l k).const_mul _
  simp_rw [hA, mul_add, Finset.sum_add_distrib]
  simp only [mul_ite, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [symm_of_posSemidef hΓ l j, symm_of_posSemidef hΓ l k]
  ring

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace MeasureTheory
open scoped Matrix.Norms.Frobenius
open YMFlow Facts
variable (N : ℕ)

theorem expDerivAll : Calc.ExpDerivAllStmt N := by
  intro j _ X Y
  have e : iteratedFDeriv ℝ j (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) X Y =
      ∑ σ : Equiv.Perm (Fin j), Tn X j (fun i => Y (σ i)) 1 := iteratedFDeriv_exp_eq X j Y
  rw [e]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact Tn_eq_integral X j (fun i => Y (σ i)) zero_le_one

/-- The `(i, j)` entry as a continuous linear map. -/
def entryCLM (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem expDeriv : Calc.ExpDerivStmt N := by
  intro X Y i j
  have h := hasDerivAt_exp_add_smul X Y
  have h2 := (entryCLM N i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hc : Continuous fun s : ℝ => exp ((1 - s) • X) * Y * exp (s • X) := by
    have h1 : Continuous fun s : ℝ => exp ((1 - s) • X) :=
      exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    exact (h1.mul continuous_const).mul (continuous_exp_smul X)
  have e : (∫ s in (0 : ℝ)..1, (exp ((1 - s) • X) * Y * exp (s • X)) i j) =
      (entryCLM N i j) (∫ s in (0 : ℝ)..1, exp ((1 - s) • X) * Y * exp (s • X)) :=
    (entryCLM N i j).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  rw [e]
  exact h2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open NormedSpace
open scoped Matrix.Norms.Frobenius
open scoped Matrix
open YMFlow
variable {N : ℕ}

/-- `B ↦ s B` followed by the embedding, as a continuous linear map. -/
def scaleMat (N : ℕ) (s : ℝ) : Lie N →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => s • B.mat
      map_add' := fun B C => smul_add s B.mat C.mat
      map_smul' := fun r B => by
        show s • (r • B.mat) = r • s • B.mat
        exact smul_comm _ _ _ }

theorem scaleMat_apply (s : ℝ) (B : Lie N) : scaleMat N s B = s • B.mat := rfl

theorem contDiff_exp (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun Z : Matrix (Fin N) (Fin N) ℂ => exp Z) :=
  contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem contDiff_expScale (n : WithTop ℕ∞) (s : ℝ) :
    ContDiff ℝ n (fun B : Lie N => exp (s • B.mat)) :=
  (contDiff_exp n).comp (scaleMat N s).contDiff

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

/-- The coarse point of the cell of `x`. -/
def cellOf (b : ℕ) (x : Pt ℤ) : Pt ℤ := fun l => x l / (b : ℤ)

theorem coarseZ_injective_Fluctuation (b : ℕ) (hb : 1 ≤ b) : Function.Injective (coarseZ b) := by
  intro y y' h
  funext l
  have := congrFun h l
  simp only [coarseZ] at this
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  exact mul_left_cancel₀ hb' this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

theorem piOf_piOf (h x : Dir → ℂ) : piOf h *ᵥ (piOf h *ᵥ x) = piOf h *ᵥ x := by
  rw [mulVec_mulVec, piOf_idem]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

theorem prod_map_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {g : α × β → γ} (hg : Measurable g) :
    (μ.prod ν).map g = μ.bind fun a => ν.map fun b => g (a, b) := by
  have hκ : Measurable fun a => ν.map fun b => g (a, b) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have : ∀ a, ν.map (fun b => g (a, b)) s = ν (Prod.mk a ⁻¹' (g ⁻¹' s)) := fun a =>
      Measure.map_apply (hg.comp measurable_prodMk_left) hs
    simp_rw [this]
    exact measurable_measure_prodMk_left (hg hs)
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.bind_apply hs hκ.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact (Measure.map_apply (hg.comp measurable_prodMk_left) hs).symm

theorem lintegral_pair_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {g : α × β → γ} (hg : Measurable g) {f : α × γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂((μ.prod ν).map fun p => (p.1, g p)) =
      ∫⁻ a, ∫⁻ c, f (a, c) ∂(ν.map fun b => g (a, b)) ∂μ := by
  have hm : Measurable fun p : α × β => (p.1, g p) := measurable_fst.prodMk hg
  rw [lintegral_map hf hm, lintegral_prod (fun p : α × β => f (p.1, g p))
    (hf.comp hm).aemeasurable]
  refine lintegral_congr fun a => ?_
  exact (lintegral_map (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)).symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem kernelFrom0_eq : ∀ (j : ℕ) (h : F.Def j) (U : Field (Torus (F.side 0)) (SU N)),
    F.kernelFrom0 j h U = (F.chainFrom j U).map (F.chainU j h)
  | 0, _, U => (Measure.map_id (μ := Measure.dirac U)).symm
  | j + 1, h, U => by
      haveI := isProbabilityMeasure_chainFrom F j U
      have hU := F.measurable_chainU j h.prev
      have e1 : (F.chainFrom (j + 1) U).map (F.chainU (j + 1) h) =
          (((F.chainFrom j U).prod (lawR F j)).map
            (Prod.map (F.chainU j h.prev) (id : F.Coarse j × Ω (F.side (j + 1)) → _))).map
            (fun q : F.Fine j × (F.Coarse j × Ω (F.side (j + 1))) =>
              fun e => q.2.1 e * K.Q (F.side_succ h) q.1 q.2.2 e) := by
        rw [Measure.map_map (F.measurable_stepMap j h) (hU.prodMap measurable_id)]
        rfl
      change (F.kernelFrom0 j h.prev U).bind (F.stepKernel j h) = _
      haveI : IsProbabilityMeasure (F.kernelFrom0 j h.prev U) := by
        rw [kernelFrom0_eq j h.prev U]
        exact Measure.isProbabilityMeasure_map hU.aemeasurable
      rw [e1, ← Measure.map_prod_map _ _ hU measurable_id, Measure.map_id,
        ← kernelFrom0_eq j h.prev U, prod_map_eq_bind _ _ (F.measurable_stepMap j h)]
      rfl

theorem lintegral_chainLaw : ∀ (j : ℕ) (h : F.Def j) (f : F.chainSpace j → ℝ≥0∞), Measurable f →
    ∫⁻ x, f x ∂(F.chainLaw j h) =
      ∫⁻ U, ∫⁻ x, f x ∂(F.chainFrom j U) ∂(wilsonLaw (F.side 0) (F.βs 0))
  | 0, _, f, hf => by
      change ∫⁻ x, f x ∂(wilsonLaw (F.side 0) (F.βs 0)) = _
      refine (lintegral_congr fun U => ?_).symm
      exact lintegral_dirac' U hf
  | j + 1, h, f, hf => by
      haveI := F.isProbabilityMeasure_chainLaw j h.prev
      have hf' : Measurable fun x : F.chainSpace j => ∫⁻ r, f (x, r) ∂(lawR F j) :=
        hf.lintegral_prod_right'
      have e1 : ∫⁻ x, f x ∂(F.chainLaw (j + 1) h) =
          ∫⁻ x, ∫⁻ r, f (x, r) ∂(lawR F j) ∂(F.chainLaw j h.prev) :=
        lintegral_prod _ hf.aemeasurable
      rw [e1, lintegral_chainLaw j h.prev _ hf']
      refine lintegral_congr fun U => ?_
      haveI := isProbabilityMeasure_chainFrom F j U
      exact (lintegral_prod _ hf.aemeasurable).symm

theorem map_chainDrop (j : ℕ) (h : F.Def j) : ∀ (k : ℕ) (hk : F.Def (j + k)),
    (F.chainLaw (j + k) hk).map (F.chainDrop j k) = F.chainLaw j h
  | 0, _ => Measure.map_id
  | k + 1, hk => by
      haveI := F.isProbabilityMeasure_chainLaw (j + k) hk.prev
      have := map_prod_comp_fst (F.chainLaw (j + k) hk.prev) (lawR F (j + k))
        (F.measurable_chainDrop j k)
      exact this.trans (map_chainDrop j h k hk.prev)

theorem measurable_chainFrom : ∀ j : ℕ, Measurable (F.chainFrom (N := N) j)
  | 0 => Measure.measurable_dirac
  | j + 1 => by
      have ih := measurable_chainFrom j
      change Measurable fun U => (F.chainFrom j U).prod (lawR F j)
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have : ∀ U, ((F.chainFrom j U).prod (lawR F j)) s =
          ∫⁻ x, lawR F j (Prod.mk x ⁻¹' s) ∂(F.chainFrom j U) := fun U => Measure.prod_apply hs
      simp_rw [this]
      exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hs)).comp ih

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- The shift of a momentum by `2π n`. -/
def shv (n : Pt ℤ) : Dir → ℝ := fun α => 2 * Real.pi * (n α : ℝ)

theorem exists_reduce (k : Dir → ℝ) : ∃ n : Pt ℤ, (k - shv n) ∈ kbox := by
  refine ⟨fun α => round (k α / (2 * Real.pi)), ?_⟩
  have hpi := Real.pi_pos
  constructor <;> intro α <;> simp only [Pi.sub_apply, shv] <;>
  · have h := abs_sub_round (k α / (2 * Real.pi))
    rw [_root_.abs_le] at h
    have e : k α - 2 * Real.pi * (round (k α / (2 * Real.pi)) : ℝ) =
        2 * Real.pi * (k α / (2 * Real.pi) - round (k α / (2 * Real.pi))) := by field_simp
    rw [e]
    nlinarith [h.1, h.2]

theorem hsq_zero : hsq 0 = 0 := by simp [hsq, hvec]

theorem hvec_ne_of_hsq {k : Dir → ℝ} (h : hsq k ≠ 0) : hvec k ≠ 0 := by
  intro h0; apply h; unfold hsq; simp [h0]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open YMFlow

theorem continuous_hvec : Continuous hvec := by
  refine continuous_pi fun i => ?_
  unfold hvec
  fun_prop

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {F : Kern}

/-- The Euclidean pairing `k·d`. -/
def dot (k d : Dir → ℝ) : ℝ := ∑ a, k a * d a

/-- The linear function `c·x` of a point. -/
def lin (c : Dir → ℝ) (x : Pt ℤ) : ℝ := ∑ a, c a * (x a : ℝ)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {N : ℕ}

theorem two_sub_two_cos (x : ℝ) : 2 - 2 * Real.cos x = 4 * Real.sin (x / 2) ^ 2 := by
  have h : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul_eq_one_sub (x / 2)
    rwa [show 2 * (x / 2) = x by ring] at this
  rw [h]; ring

/-- Jordan's inequality: `|x| ≤ π |sin (x/2)|` for `|x| ≤ π`. -/
theorem abs_le_mul_abs_sin (x : ℝ) (hx : |x| ≤ Real.pi) : |x| ≤ Real.pi * |Real.sin (x / 2)| := by
  have h1 := Real.mul_le_sin (x := |x| / 2) (by positivity) (by linarith)
  have h2 : Real.sin (|x| / 2) = |Real.sin (x / 2)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h])
    · rw [abs_of_nonpos h, abs_of_nonpos]
      · rw [neg_div, Real.sin_neg]
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -x / 2) (by linarith)
          (by linarith [abs_of_nonpos h])
        rw [neg_div, Real.sin_neg] at this
        linarith
  rw [h2] at h1
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h1
  nlinarith

theorem sq_le_two_sub_two_cos (x : ℝ) (hx : |x| ≤ Real.pi) :
    x ^ 2 ≤ Real.pi ^ 2 / 4 * (2 - 2 * Real.cos x) := by
  rw [two_sub_two_cos]
  have h := abs_le_mul_abs_sin x hx
  have h2 : x ^ 2 ≤ (Real.pi * |Real.sin (x / 2)|) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow, sq_abs] at h2
  nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem kEuc_zero : kEuc (0 : Dir → ℝ) = 0 := by simp [kEuc]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

variable {N : ℕ}

/-- The coordinates `A ↦ (A_g)_{g ∈ univ}` of the charts. -/
def iotaU (L : ℕ+) : Field (Torus L) (Lie N) →L[ℝ] (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) :=
  ContinuousLinearMap.pi fun g => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) g.1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {R : Type} [CommRing R] {N : ℕ}

/-- The properties of `|·|` on `SU(N)` which the bound uses (Statement 2.8, clauses 1–3; `|1| = 0`). -/
structure SUAbs (N : ℕ) : Prop where
  sub : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W
  conj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V
  inv : ∀ V : SU N, absSU V⁻¹ = absSU V
  one : absSU (1 : SU N) = 0

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Measure YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_gaugeAct' {L : ℕ+} (g : Gauge (Torus L) N) :
    Measurable (gaugeAct (N := N) g) := by
  unfold gaugeAct
  fun_prop

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory Measure YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable (F : Flow K)

/-- **`H_m` is gauge invariant.** -/
theorem gaugeInv_energy (hA : CondLaw.PartA N ε K) (hB : CondLaw.PartB N ε K) :
    ∀ (m : ℕ) (hm : F.Def m), GaugeInv (F.energyAt m hm)
  | 0, hm => fun g U => by
      show wilsonEnergy _ (F.βs 0) (gaugeAct g U) = wilsonEnergy _ (F.βs 0) U
      unfold wilsonEnergy
      rw [← F.data0_W, ← F.data0_W, F.data0.W_inv.1 g U]
  | m + 1, hm => fun g V => by
      have ih := gaugeInv_energy hA hB m hm.prev
      have hm1 : F.Def (m + 1) := hm
      set h := F.side_succ hm1
      set g' : Gauge (Torus (F.side m)) N := Function.extend (coarsePt h) g 1 with hg'
      have hgg : (fun y => g' (coarsePt h y)) = g := funext fun y =>
        (YMFlow.Lib.Critical.coarsePt_injective h).extend_apply g 1 y
      have hden := (hA F m hm1).2.1
      have key : ∀ V' : F.Coarse m, ENNReal.ofReal (Real.exp (-F.energyAt (m + 1) hm1 V')) =
          CondLaw.normFactor F m * ∫⁻ U, ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U)) *
            ENNReal.ofReal (F.Xi m hm1 U V') ∂(haarField (F.side m)) := fun V' => by
        rw [(hden V').2, YMFlow.Lib.Haar.lintegral_condDensity F m hm1 V']
      have hmf : ∀ V' : F.Coarse m, Measurable fun U : F.Fine m =>
          ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U)) * ENNReal.ofReal (F.Xi m hm1 U V') :=
        fun V' => ((Real.measurable_exp.comp (YMFlow.Lib.Haar.measurable_energy_level F m hm1.prev).neg).ennreal_ofReal).mul
          (measurable_Xi' (hm1 := hm1) V').ennreal_ofReal
      have hsub : ∫⁻ U, ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U)) *
            ENNReal.ofReal (F.Xi m hm1 U (gaugeAct g V)) ∂(haarField (F.side m)) =
          ∫⁻ U, ENNReal.ofReal (Real.exp (-F.energyAt m hm1.prev U)) *
            ENNReal.ofReal (F.Xi m hm1 U V) ∂(haarField (F.side m)) := by
        conv_lhs => rw [← YMFlow.Lib.Haar.haarField_map_gauge g']
        rw [lintegral_map (hmf _) (measurable_gaugeAct' g')]
        refine lintegral_congr fun U => ?_
        rw [ih g' U, ← hgg, hB F m hm1 g' U V]
      have h1 := key (gaugeAct g V)
      rw [hsub, ← key V] at h1
      have h2 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h1
      have h3 := Real.exp_injective h2
      linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

theorem card_dir : (Finset.univ : Finset Dir).card = 4 := by simp [Dir]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}

/-- The block indices which vanish on the axes not yet processed. -/
def idx (m : ℕ) [NeZero (2 * m)] (S : Finset Dir) : Finset (Dir → Fin (2 * m)) :=
  Fintype.piFinset fun α => if α ∈ S then Finset.univ else {0}

/-- The product of `F₀(U^{Θ_x})` over `x` supported on the axes `S` (note:1131). -/
noncomputable def PS (m : ℕ) [NeZero (2 * m)] (F0 : Field (Torus L) (SU N) → ℝ) (ℓ : ℕ)
    (S : Finset Dir) (U : Field (Torus L) (SU N)) : ℝ :=
  ∏ x ∈ idx m S, F0 ((chessSym ℓ x).pull U)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory YMFlow
variable {N : ℕ} {L : ℕ+}
variable {m : ℕ} [NeZero (2 * m)] {ℓ : ℕ} {F0 : Field (Torus L) (SU N) → ℝ}

theorem PS_univ (U : Field (Torus L) (SU N)) :
    PS m F0 ℓ Finset.univ U = ∏ x : Dir → Fin (2 * m), F0 ((chessSym ℓ x).pull U) := by
  unfold PS idx
  simp [Fintype.piFinset_univ]

theorem mem_idx {S : Finset Dir} {x : Dir → Fin (2 * m)} :
    x ∈ idx m S ↔ ∀ α, x α ∈ (if α ∈ S then (Finset.univ : Finset (Fin (2 * m))) else {0}) :=
  Fintype.mem_piFinset

theorem PS_bdd (hb : IsBoundedBorel F0) (S : Finset Dir) : IsBoundedBorel (PS m F0 ℓ S) := by
  obtain ⟨hm, M, hM⟩ := hb
  exact boundedBorel_prod _ (fun x U => F0 ((chessSym ℓ x).pull U))
    (fun x => hm.comp (measurable_pull _)) (fun x U => hM _)

theorem PS_low {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ U, δ ≤ F0 U) (S : Finset Dir)
    (U : Field (Torus L) (SU N)) : δ ^ (idx m S).card ≤ PS m F0 ℓ S U := by
  unfold PS
  calc δ ^ (idx m S).card = ∏ _x ∈ idx m S, δ := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hδ.le) fun x _ => hlow _

theorem PS_nonneg (h0 : ∀ U, 0 ≤ F0 U) (S : Finset Dir) (U : Field (Torus L) (SU N)) :
    0 ≤ PS m F0 ℓ S U :=
  Finset.prod_nonneg fun _ _ => h0 _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isProbabilityMeasure_law (F : Flow K) (j : ℕ) (h : F.Def j) :
    IsProbabilityMeasure (F.law j h) := by
  haveI := F.isProbabilityMeasure_chainLaw j h
  rw [← F.chainLaw_map_chainU j h]
  exact Measure.isProbabilityMeasure_map (F.measurable_chainU j h).aemeasurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal
open MeasureTheory ProbabilityTheory YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isProb_joint (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    IsProbabilityMeasure (F.jointLaw m hm1) := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law F m hm1.prev
  unfold Flow.jointLaw
  exact Measure.isProbabilityMeasure_map (F.measurable_pairMap m hm1).aemeasurable

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The kernel `V ↦ P̃_V`. -/
def condKer (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    Kernel (F.Coarse m) (F.Fine m × Ω (F.side (m + 1))) :=
  ⟨fun V => F.condLaw m hm1 V, Measure.measurable_of_measurable_coe _ fun S hS =>
    measurable_condLaw_apply F m hm1 S hS⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow

theorem gamma_symm (p : BlockParams) (K : Kern) (e e' : Link ℤ) :
    K.gamma p e e' = K.gamma p e' e := by
  unfold Kern.gamma
  rw [add_comm (unitField e) (unitField e')]
  by_cases h : inTree p.b e ∨ inTree p.b e'
  · rw [if_pos h, if_pos (or_comm.1 h)]
  · rw [if_neg h, if_neg fun h' => h (or_comm.1 h')]
    congr 1
    ring

theorem tb_zero (p : BlockParams) : p.Tb (0 : Field ℤ ℝ) = 0 := by
  funext e
  simp [BlockParams.Tb, TbarM]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem sliceFn_shift {R S : Type} [CommRing R] [DecidableEq R] (f : Field S (SU N) → ℝ)
    (τ : Link S → Link R) (s : ℝ) (A : Field R (Lie N)) {k : ℕ} (es : Fin k → Link R)
    (Xs : Fin k → Lie N) (t0 t : Fin k → ℝ) :
    sliceFn f τ s A es Xs (t0 + t) =
      sliceFn f τ s (A + ∑ i, t0 i • atLink (es i) (Xs i)) es Xs t := by
  have h : A + ∑ i, (t0 + t) i • atLink (es i) (Xs i) =
      (A + ∑ i, t0 i • atLink (es i) (Xs i)) + ∑ i, t i • atLink (es i) (Xs i) := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  unfold sliceFn
  rw [h]

end YMFlow.Lib.Misc
