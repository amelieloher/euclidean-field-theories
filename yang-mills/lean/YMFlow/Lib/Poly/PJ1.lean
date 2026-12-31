module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.MetricSpace.Thickening
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Defs.Group
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M2.Statements.Flow
public import YMFlow.Paper.Defs.S12

/-!
# YMFlow.Lib.Poly.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.LocalCoeff.DomInt`: `tube_exists'`, `iteratedFDeriv_slice_eq'`, `continuousOn_slice_deriv'`, `contDiffAt_integral01`
- `YMFlow.M2.Proofs.LocalCoeff.DomLoop`: `lval_cons`, `lval_filter`, `pat`, `filter_length_le`, `filter_invL_length`, `pat_length_le`, `pat_mem`, `patterns_finite`
- `YMFlow.M2.Proofs.LocalCoeff.DomMat`: `lgc`, `abs_lgc_le`, `LgA`, `lgS_norm_le`, `lgS_radius`, `LgA_hasFPS`, `mem_eball_half`, `LgA_contDiffAt`, `LgA_zero`, `LgA_hasFDerivAt_zero`, `LgA_hasSum`, `Lg`, …
- `YMFlow.M2.Proofs.LocalCoeff.DomOmega`: `LcoC`, `LcoC_apply`, `At`, `Ssl`, `mat_sum`, `At_mat`, `contDiff_At`, `At_off`, `psiO`, `Om`, `psiO_contDiffAt`, `Om_contDiffAt`, …
- `YMFlow.M2.Proofs.LocalCoeff.DomEval`: `PQ`, `instFintypePQ`, `kap`, `OmQ`, `OmQ_contDiffAt`, `OmQ_bound`, `coord_eq_OmQ`, `cP`, `summable_near`, `eval_eq_near`, `eval_contDiffAt`
- `YMFlow.M2.Proofs.LocalCoeff.Jet`: `Sm`, `of`, `tc_add`, `tc_mul_const`, `tc_mul`, `tc_sum`, `tc_pow_mul`, `tc_parity`, `denom`, `gh`, `denom_zero`, `gh_zero`, …
-/

@[expose] public section

section

noncomputable section

namespace YMFlow.Lib.Poly

open Set MeasureTheory
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {f : ℝ → E → ℝ} {s : Set E} {a b : ℝ} {n : ℕ}

end

section Tube

variable {ψ : ℝ × E → ℝ} {x₀ : E}

theorem tube_exists' {m : ℕ} (h : ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ m ψ (θ, x₀)) :
    ∃ r : ℝ, 0 < r ∧ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ r ⊆ {p | ContDiffAt ℝ m ψ p} := by
  have hW : IsOpen {p | ContDiffAt ℝ m ψ p} :=
    isOpen_iff_mem_nhds.2 fun p hp => (show ContDiffAt ℝ m ψ p from hp).eventually (by simp)
  have hK0 : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E)) := isCompact_Icc.prod isCompact_singleton
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E) ⊆ {p | ContDiffAt ℝ m ψ p} := by
    rintro ⟨θ, t⟩ ⟨h1, h2⟩
    rw [Set.mem_singleton_iff] at h2
    subst h2
    exact h θ h1
  obtain ⟨δ, hδ, hth⟩ := hK0.exists_thickening_subset_open hW hsub
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rintro ⟨θ, t⟩ ⟨h1, h2⟩
  refine hth (Metric.mem_thickening_iff.2 ⟨(θ, x₀), ⟨h1, rfl⟩, ?_⟩)
  rw [dist_prod_same_left]
  have : dist t x₀ ≤ δ / 2 := h2
  linarith

theorem iteratedFDeriv_slice_eq' {i : ℕ} {θ : ℝ} {t : E} (hp : ContDiffAt ℝ i ψ (θ, t)) :
    iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t =
      (iteratedFDeriv ℝ i ψ (θ, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  have e : ∀ u : E, ((θ, 0) : ℝ × E) + ContinuousLinearMap.inr ℝ ℝ E u = (θ, u) := fun u => by simp
  have hp' : ContDiffAt ℝ i ψ ((θ, 0) + ContinuousLinearMap.inr ℝ ℝ E t) := by
    rw [e]; exact hp
  have := YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (p := ((θ, 0) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) hp'
  simp only [e] at this
  exact this

theorem continuousOn_slice_deriv' {i m : ℕ} (hi : i ≤ m) {S : Set (ℝ × E)}
    (hS : S ⊆ {p | ContDiffAt ℝ m ψ p}) :
    ContinuousOn (fun p : ℝ × E => (iteratedFDeriv ℝ i ψ p).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ E)) S := fun p hp =>
  ((ContinuousMultilinearMap.continuous_precomp _).continuousAt.comp
    ((show ContDiffAt ℝ m ψ p from hS hp).continuousAt_iteratedFDeriv (by exact_mod_cast hi))).continuousWithinAt

/-- **Integrals over `θ ∈ [0,1]` of jointly smooth functions.** -/
theorem contDiffAt_integral01 [ProperSpace E] (h : ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ ψ (θ, x₀)) :
    ContDiffAt ℝ ∞ (fun x => ∫ θ in (0 : ℝ)..1, ψ (θ, x)) x₀ := by
  refine contDiffAt_infty.2 fun n => ?_
  obtain ⟨r, hr, hT⟩ := tube_exists' (m := n + 1) fun θ hθ => (h θ hθ).of_le (by exact_mod_cast le_top)
  have hmem : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.ball x₀ r, ContDiffAt ℝ (n + 1 : ℕ) ψ (θ, t) :=
    fun θ hθ t ht => hT ⟨hθ, Metric.ball_subset_closedBall ht⟩
  have hrel : ∀ i ≤ n + 1, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.ball x₀ r,
      iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t = (iteratedFDeriv ℝ i ψ (θ, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := fun i hi θ hθ t ht =>
    iteratedFDeriv_slice_eq' ((hmem θ hθ t ht).of_le (by exact_mod_cast hi))
  have hc : ∀ i ≤ n + 1, ∀ t ∈ Metric.ball x₀ r,
      ContinuousOn (fun θ => iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t) (Icc (0 : ℝ) 1) := by
    intro i hi t ht
    refine ContinuousOn.congr ?_ fun θ hθ => hrel i hi θ hθ t ht
    exact (continuousOn_slice_deriv' hi hT).comp (Continuous.continuousOn (by fun_prop))
      fun θ hθ => ⟨hθ, Metric.ball_subset_closedBall ht⟩
  have hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Metric.ball x₀ r,
      ‖iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t‖ ≤ C := by
    intro i hi
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ r)).exists_bound_of_continuousOn
      (continuousOn_slice_deriv' hi hT)
    exact ⟨C, fun θ hθ t ht => by
      rw [hrel i hi θ hθ t ht]; exact hC (θ, t) ⟨hθ, Metric.ball_subset_closedBall ht⟩⟩
  have hf : ∀ θ ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ (n + 1 : ℕ) (fun t => ψ (θ, t)) (Metric.ball x₀ r) :=
    fun θ hθ t ht => ((hmem θ hθ t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have h0 : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  exact ((YMFlow.Lib.Taylor.contDiffOn_intervalIntegral (f := fun θ t => ψ (θ, t)) zero_le_one Metric.isOpen_ball hf hc
    hb).1 x₀ h0).contDiffAt (Metric.isOpen_ball.mem_nhds h0)

end Tube

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow

/-! ## Patterns -/

theorem lval_cons {G : Type} [Group G] (U : Link ℤ → G) (a : Link ℤ × Bool) (L : List (Link ℤ × Bool)) :
    YMFlow.Lib.OneStep.lval U (a :: L) = (if a.2 then U a.1 else (U a.1)⁻¹) * YMFlow.Lib.OneStep.lval U L := by
  simp [YMFlow.Lib.OneStep.lval]

/-- Only the links where `U ≠ 1` matter. -/
theorem lval_filter {G : Type} [Group G] (U : Link ℤ → G) (S : Finset (Link ℤ))
    (hU : ∀ f ∉ S, U f = 1) (L : List (Link ℤ × Bool)) :
    YMFlow.Lib.OneStep.lval U L = YMFlow.Lib.OneStep.lval U (L.filter fun a => decide (a.1 ∈ S)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a.1 ∈ S
    · rw [List.filter_cons_of_pos (by simpa using h), lval_cons, lval_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using h), lval_cons, ← ih, hU a.1 h]
      simp

/-- The pattern of the loop of `e` for the set `S`. -/
def pat (S : Finset (Link ℤ)) (e : Link ℤ) : List (Link ℤ × Bool) :=
  (YMFlow.Lib.OneStep.loopL e.1 e.2).filter fun a => decide (a.1 ∈ S)

theorem filter_length_le (S : Finset (Link ℤ)) (L : List (Link ℤ × Bool)) (hL : (L.map Prod.fst).Nodup) :
    (L.filter fun a => decide (a.1 ∈ S)).length ≤ S.card := by
  classical
  set L' := L.filter fun a => decide (a.1 ∈ S)
  have hnd : (L'.map Prod.fst).Nodup := hL.sublist ((List.filter_sublist).map Prod.fst)
  have h1 : L'.length = (L'.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [h1]
  refine Finset.card_le_card fun f hf => ?_
  rw [List.mem_toFinset, List.mem_map] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  have := (List.mem_filter.1 ha).2
  simpa using this

theorem filter_invL_length (S : Finset (Link ℤ)) (L : List (Link ℤ × Bool)) :
    ((YMFlow.Lib.OneStep.invL L).filter fun a => decide (a.1 ∈ S)).length = (L.filter fun a => decide (a.1 ∈ S)).length := by
  simp only [YMFlow.Lib.OneStep.invL, ← List.countP_eq_length_filter, List.countP_map, List.countP_reverse]
  rfl

theorem pat_length_le (S : Finset (Link ℤ)) (e : Link ℤ) : (pat S e).length ≤ 2 * S.card + 1 := by
  unfold pat YMFlow.Lib.OneStep.loopL
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
    filter_invL_length]
  have h1 := filter_length_le S _ (YMFlow.Lib.OneStep.pathL_fst_nodup e.1)
  have h2 := filter_length_le S _ (YMFlow.Lib.OneStep.pathL_fst_nodup (e.1 + unit e.2))
  have h3 := List.length_filter_le (fun a : Link ℤ × Bool => decide (a.1 ∈ S)) [((e.1, e.2), true)]
  rw [List.length_singleton] at h3
  omega

theorem pat_mem (S : Finset (Link ℤ)) (e : Link ℤ) : ∀ a ∈ pat S e, a.1 ∈ S := by
  intro a ha
  simpa using (List.mem_filter.1 ha).2

/-- **Finitely many patterns.** -/
theorem patterns_finite (S : Finset (Link ℤ)) : (Set.range (pat S)).Finite := by
  classical
  set T : Set (Link ℤ × Bool) := {a | a.1 ∈ S}
  have hT : T.Finite := ((S : Set (Link ℤ)) ×ˢ (Set.univ : Set Bool)).toFinite.subset fun a ha => by
    exact ⟨ha, Set.mem_univ _⟩
  haveI : Finite T := hT.to_subtype
  refine ((List.finite_length_le T (2 * S.card + 1)).image (List.map Subtype.val)).subset ?_
  rintro _ ⟨e, rfl⟩
  refine ⟨(pat S e).pmap Subtype.mk (pat_mem S e), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, List.length_pmap]
    exact pat_length_le S e
  · simp [List.map_pmap]

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow
open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-! ## The logarithm series -/

/-- The coefficients of `log(1 + X)`. -/
def lgc : ℕ → ℝ
  | 0 => 0
  | k + 1 => (-1) ^ k / ((k : ℝ) + 1)

theorem abs_lgc_le (n : ℕ) : ‖lgc n‖ ≤ 1 := by
  cases n with
  | zero => simp [lgc]
  | succ k =>
    simp only [lgc, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)

section Alg

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `log(1 + X)` in a Banach algebra. -/
def LgA (X : 𝔸) : 𝔸 := FormalMultilinearSeries.ofScalarsSum lgc X

omit [CompleteSpace 𝔸] in
theorem lgS_norm_le (n : ℕ) : ‖FormalMultilinearSeries.ofScalars 𝔸 lgc n‖ ≤ 1 := by
  rw [FormalMultilinearSeries.ofScalars_norm_eq_mul]
  cases n with
  | zero => simp [lgc]
  | succ k =>
    exact mul_le_one₀ (abs_lgc_le _) (by positivity)
      (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (Nat.succ_pos k))

omit [CompleteSpace 𝔸] in
theorem lgS_radius : ((1 / 2 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars 𝔸 lgc).radius := by
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  have h1 : ((1 / 2 : NNReal) : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc ‖FormalMultilinearSeries.ofScalars 𝔸 lgc n‖ * ((1 / 2 : NNReal) : ℝ) ^ n ≤ 1 * 1 :=
        mul_le_mul (lgS_norm_le n) h1 (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem LgA_hasFPS :
    HasFPowerSeriesOnBall (LgA (𝔸 := 𝔸)) (FormalMultilinearSeries.ofScalars 𝔸 lgc) 0
      ((1 / 2 : NNReal) : ENNReal) := by
  have h := (FormalMultilinearSeries.ofScalars 𝔸 lgc).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num) lgS_radius)
  exact h.mono (by norm_num) lgS_radius

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem mem_eball_half {X : 𝔸} (hX : ‖X‖ < 1 / 2) :
    X ∈ Metric.eball (0 : 𝔸) ((1 / 2 : NNReal) : ENNReal) := by
  rw [Metric.mem_eball, edist_zero_right]
  have : (‖X‖₊ : ℝ) < ((1 / 2 : NNReal) : ℝ) := by simpa using hX
  exact_mod_cast this

theorem LgA_contDiffAt {X : 𝔸} (hX : ‖X‖ < 1 / 2) {n : WithTop ℕ∞} : ContDiffAt ℝ n LgA X :=
  (LgA_hasFPS.analyticAt_of_mem (mem_eball_half hX)).contDiffAt

omit [CompleteSpace 𝔸] in
theorem LgA_zero : LgA (0 : 𝔸) = 0 := by
  rw [LgA, FormalMultilinearSeries.ofScalarsSum_zero]
  simp [lgc]

theorem LgA_hasFDerivAt_zero : HasFDerivAt (LgA (𝔸 := 𝔸)) (ContinuousLinearMap.id ℝ 𝔸) 0 := by
  have h := (LgA_hasFPS (𝔸 := 𝔸)).hasFPowerSeriesAt.hasFDerivAt
  have e : continuousMultilinearCurryFin1 ℝ 𝔸 𝔸 (FormalMultilinearSeries.ofScalars 𝔸 lgc 1) =
      ContinuousLinearMap.id ℝ 𝔸 := by
    ext X; simp [FormalMultilinearSeries.ofScalars, lgc]
  rw [e] at h; exact h

theorem LgA_hasSum {X : 𝔸} (hX : ‖X‖ < 1 / 2) :
    HasSum (fun k : ℕ => lgc (k + 1) • X ^ (k + 1)) (LgA X) := by
  have hs := LgA_hasFPS.hasSum (mem_eball_half hX)
  have hs2 : HasSum (fun n => lgc n • X ^ n) (LgA X) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add] using hs
  have hs' := (hasSum_nat_add_iff' 1).mpr hs2
  simpa [lgc] using hs'

end Alg

/-- `log(1 + X)` for matrices. -/
def Lg (X : YMFlow.Lib.SUChart.Mat N) : YMFlow.Lib.SUChart.Mat N := LgA X

theorem logSeries_eq_Lg {V : YMFlow.Lib.SUChart.Mat N} (hV : ‖V - 1‖ < 1 / 2) : logSeries V = Lg (V - 1) := by
  rw [logSeries, Lg, ← (LgA_hasSum hV).tsum_eq]
  congr 1
  funext k
  rw [YMFlow.Lib.OneStep.real_smul_mat]
  congr 1
  simp only [lgc]
  push_cast
  ring

/-! ## Ordered products of exponentials -/

theorem contDiff_mexp {n : WithTop ℕ∞} : ContDiff ℝ n fun X : YMFlow.Lib.SUChart.Mat N => NormedSpace.exp X :=
  contDiff_iff_contDiffAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt (n := n)

/-- The value of a list of signed links for `exp(B)`, as a matrix. -/
theorem lval_mat (B : Field ℤ (Lie N)) (L : List (Link ℤ × Bool)) :
    ((YMFlow.Lib.OneStep.lval (expField B) L : SU N) : YMFlow.Lib.SUChart.Mat N) =
      (L.map fun a => NormedSpace.exp (YMFlow.Lib.OneStep.sgn a.2 • (B a.1).mat)).prod := by
  rw [YMFlow.Lib.OneStep.lval, YMFlow.Lib.Misc.coe_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨f, b⟩ := a
  cases b
  · simp only [Function.comp, Bool.false_eq_true, if_false, YMFlow.Lib.OneStep.sgn, expField]
    rw [← YMFlow.Lib.SUChart.expSU_neg]
    simp only [neg_one_smul]
    rfl
  · simp only [Function.comp, if_true, YMFlow.Lib.OneStep.sgn, expField, one_smul]
    rfl

/-- The ordered product `Π_{a ∈ π} exp(s σ_a B(t)_a)` for a family of fields `B` depending on `t`. -/
def Mx {V : Type} (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (p : V × ℝ) : YMFlow.Lib.SUChart.Mat N :=
  (π.map fun a => NormedSpace.exp ((p.2 * YMFlow.Lib.OneStep.sgn a.2) • (B p.1 a.1).mat)).prod

theorem Mx_cons {V : Type} (B : V → Field ℤ (Lie N)) (a : Link ℤ × Bool) (π : List (Link ℤ × Bool))
    (p : V × ℝ) :
    Mx B (a :: π) p = NormedSpace.exp ((p.2 * YMFlow.Lib.OneStep.sgn a.2) • (B p.1 a.1).mat) * Mx B π p := by
  simp [Mx]

theorem Mx_zero {V : Type} (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (t : V) :
    Mx B π (t, 0) = 1 := by
  induction π with
  | nil => simp [Mx]
  | cons a π ih => rw [Mx_cons, ih]; simp

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contDiff_Mx {B : V → Field ℤ (Lie N)} (hB : ∀ e, ContDiff ℝ ∞ fun t => (B t e).mat)
    (π : List (Link ℤ × Bool)) : ContDiff ℝ ∞ (Mx B π) := by
  induction π with
  | nil =>
    have h : Mx B [] = fun _ => (1 : YMFlow.Lib.SUChart.Mat N) := by funext p; simp [Mx]
    rw [h]; exact contDiff_const
  | cons a π ih =>
    have h1 : ContDiff ℝ ∞ fun p : V × ℝ => (p.2 * YMFlow.Lib.OneStep.sgn a.2) • (B p.1 a.1).mat :=
      (contDiff_snd.mul contDiff_const).smul ((hB a.1).comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : V × ℝ =>
        NormedSpace.exp ((p.2 * YMFlow.Lib.OneStep.sgn a.2) • (B p.1 a.1).mat) * Mx B π p :=
      ((contDiff_mexp (n := ∞)).comp h1).mul ih
    have e : Mx B (a :: π) = fun p : V × ℝ =>
        NormedSpace.exp ((p.2 * YMFlow.Lib.OneStep.sgn a.2) • (B p.1 a.1).mat) * Mx B π p := by
      funext p; rw [Mx_cons]
    rw [e]; exact h2

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The derivative in `s` at `s = 0` of the ordered product. -/
theorem hasDerivAt_Mx (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (t : V) :
    HasDerivAt (fun s => Mx B π (t, s)) (π.map fun a => YMFlow.Lib.OneStep.sgn a.2 • (B t a.1).mat).sum 0 := by
  induction π with
  | nil => simp only [Mx, List.map_nil, List.prod_nil, List.sum_nil]; exact hasDerivAt_const _ _
  | cons a π ih =>
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) (YMFlow.Lib.OneStep.sgn a.2 • (B t a.1).mat) (0 : ℝ)
    have h := he.mul ih
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, Mx_zero] at h
    rw [List.map_cons, List.sum_cons]
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by
      rw [mul_one])
    simp only [Mx_cons, smul_smul, Pi.mul_apply]
    rfl

/-- `G(t, s) = log Mx(t, s)`, the logarithm of the ordered product. -/
def Gx (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (p : V × ℝ) : YMFlow.Lib.SUChart.Mat N := Lg (Mx B π p - 1)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Gx_zero (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (t : V) : Gx B π (t, 0) = 0 := by
  rw [Gx, Mx_zero, sub_self, Lg, LgA_zero]

/-- Near `s = 0` the product is close to `1`. -/
theorem Mx_near {B : V → Field ℤ (Lie N)} (hB : ∀ e, ContDiff ℝ ∞ fun t => (B t e).mat)
    (π : List (Link ℤ × Bool)) (t : V) : ∀ᶠ p in nhds (t, (0 : ℝ)), ‖Mx B π p - 1‖ < 1 / 2 := by
  have hc : Continuous fun p => Mx B π p - 1 := ((contDiff_Mx hB π).continuous).sub continuous_const
  have h0 : Mx B π (t, 0) - 1 = 0 := by rw [Mx_zero, sub_self]
  have := hc.continuousAt (x := (t, (0 : ℝ)))
  rw [ContinuousAt, h0] at this
  filter_upwards [this (Metric.ball_mem_nhds (0 : YMFlow.Lib.SUChart.Mat N) (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
  simpa using hp

theorem Gx_contDiffAt {B : V → Field ℤ (Lie N)} (hB : ∀ e, ContDiff ℝ ∞ fun t => (B t e).mat)
    (π : List (Link ℤ × Bool)) {p : V × ℝ} (hp : ‖Mx B π p - 1‖ < 1 / 2) :
    ContDiffAt ℝ ∞ (Gx B π) p :=
  (LgA_contDiffAt (n := ∞) hp).comp p (((contDiff_Mx hB π).sub contDiff_const).contDiffAt)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The derivative in `s` of `G` at `s = 0`. -/
theorem hasDerivAt_Gx (B : V → Field ℤ (Lie N)) (π : List (Link ℤ × Bool)) (t : V) :
    HasDerivAt (fun s => Gx B π (t, s)) (π.map fun a => YMFlow.Lib.OneStep.sgn a.2 • (B t a.1).mat).sum 0 := by
  have h1 := (hasDerivAt_Mx B π t).sub_const 1
  have hL : HasFDerivAt (Lg (N := N)) (ContinuousLinearMap.id ℝ (YMFlow.Lib.SUChart.Mat N)) (Mx B π (t, 0) - 1) := by
    rw [Mx_zero, sub_self]; exact LgA_hasFDerivAt_zero
  exact hL.comp_hasDerivAt (0 : ℝ) h1

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Set
open scoped Matrix.Norms.Frobenius ContDiff Topology

variable {N : ℕ}

/-! ## The coordinate functionals -/

/-- The coordinate functional as a continuous linear map. -/
def LcoC (α : LieIdx N) :=
  (YMFlow.Lib.Misc.Lco α).mkContinuous (∑ i, ∑ j, (|YMFlow.Lib.Misc.Lco α (Matrix.single i j 1)| + |YMFlow.Lib.Misc.Lco α (Matrix.single i j Complex.I)|))
    fun M => by rw [Real.norm_eq_abs]; exact YMFlow.Lib.Misc.abs_lin_le (YMFlow.Lib.Misc.Lco α) M

theorem LcoC_apply (α : LieIdx N) (M : YMFlow.Lib.SUChart.Mat N) : LcoC α M = YMFlow.Lib.Misc.Lco α M := rfl

/-! ## The fields `A_t` -/

variable {d : ℕ} (sl : Fin d → Link ℤ × LieIdx N)

/-- `A_t = Σ_i t_i δ_{e_i} u_{α_i}`. -/
def At (t : Fin d → ℝ) : Field ℤ (Lie N) := ∑ i, t i • Pi.single (sl i).1 (lieBasis N (sl i).2)

/-- The links of the directions. -/
def Ssl : Finset (Link ℤ) := Finset.univ.image fun i => (sl i).1

theorem mat_sum {ι : Type} (s : Finset ι) (X : ι → Lie N) : (∑ i ∈ s, X i).mat = ∑ i ∈ s, (X i).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem At_mat (t : Fin d → ℝ) (e : Link ℤ) :
    (At sl t e).mat = ∑ i, t i • ((Pi.single (sl i).1 (lieBasis N (sl i).2) : Field ℤ (Lie N)) e).mat := by
  rw [At, Finset.sum_apply, mat_sum]
  rfl

theorem contDiff_At (e : Link ℤ) : ContDiff ℝ ∞ fun t => (At sl t e).mat := by
  have h : (fun t => (At sl t e).mat) =
      fun t : Fin d → ℝ => ∑ i, t i • ((Pi.single (sl i).1 (lieBasis N (sl i).2) : Field ℤ (Lie N)) e).mat := by
    funext t; exact At_mat sl t e
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const

theorem At_off (t : Fin d → ℝ) {e : Link ℤ} (he : e ∉ Ssl sl) : At sl t e = 0 := by
  rw [At, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : e ≠ (sl i).1 := fun h => he (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩)
  simp [hne]

/-! ## The functions `Om` -/

/-- The integrand `L_α(∂_s G_π(t, θ s))`. -/
def psiO (π : List (Link ℤ × Bool)) (α : LieIdx N) (q : ℝ × ((Fin d → ℝ) × ℝ)) : ℝ :=
  LcoC α (fderiv ℝ (Gx (At sl) π) (q.2.1, q.1 * q.2.2) (0, 1))

/-- `Ω_{π,α}(t, s) = ∫_0^1 L_α(∂_s G_π(t, θ s)) dθ`. -/
def Om (π : List (Link ℤ × Bool)) (α : LieIdx N) (p : (Fin d → ℝ) × ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, psiO sl π α (θ, p)

theorem psiO_contDiffAt (π : List (Link ℤ × Bool)) (α : LieIdx N) {q : ℝ × ((Fin d → ℝ) × ℝ)}
    (hq : ‖Mx (At sl) π (q.2.1, q.1 * q.2.2) - 1‖ < 1 / 2) : ContDiffAt ℝ ∞ (psiO sl π α) q := by
  have hG := (Gx_contDiffAt (contDiff_At sl) π hq).fderiv_right (m := ∞) (by simp)
  have hmap : ContDiff ℝ ∞ fun q : ℝ × ((Fin d → ℝ) × ℝ) => (q.2.1, q.1 * q.2.2) :=
    (contDiff_snd.fst).prodMk (contDiff_fst.mul contDiff_snd.snd)
  have h1 := (hG.comp q hmap.contDiffAt).clm_apply (contDiffAt_const (c := ((0 : Fin d → ℝ), (1 : ℝ))))
  exact (LcoC α).contDiff.contDiffAt.comp q h1

theorem Om_contDiffAt (t₀ : Fin d → ℝ) (π : List (Link ℤ × Bool)) (α : LieIdx N) :
    ContDiffAt ℝ ∞ (Om sl π α) (t₀, 0) := by
  refine contDiffAt_integral01 fun θ _ => psiO_contDiffAt sl π α ?_
  simp [Mx_zero]

/-! ## The identities -/

theorem good_nhds (t₀ : Fin d → ℝ) (π : List (Link ℤ × Bool)) :
    ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖Mx (At sl) π (p.1, θ * p.2) - 1‖ < 1 / 2 := by
  have h := Mx_near (contDiff_At sl) π t₀
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun p hp θ hθ => hball ?_⟩
  refine lt_of_le_of_lt ?_ hp
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max le_rfl ?_
  rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_of_nonneg hθ.1]
  exact hθ.2

theorem Gx_eq_Om (π : List (Link ℤ × Bool)) (α : LieIdx N) {p : (Fin d → ℝ) × ℝ}
    (hp : ∀ θ ∈ Icc (0 : ℝ) 1, ‖Mx (At sl) π (p.1, θ * p.2) - 1‖ < 1 / 2) :
    LcoC α (Gx (At sl) π p) = p.2 * Om sl π α p := by
  obtain ⟨t, s⟩ := p
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => LcoC α (Gx (At sl) π (t, θ * s)))
      (s * psiO sl π α (θ, (t, s))) θ := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have hG : HasFDerivAt (Gx (At sl) π) (fderiv ℝ (Gx (At sl) π) (t, θ * s)) (t, θ * s) :=
      ((Gx_contDiffAt (contDiff_At sl) π (hp θ hθ)).differentiableAt (by simp)).hasFDerivAt
    have hc : HasDerivAt (fun θ : ℝ => (t, θ * s)) ((0 : Fin d → ℝ), s) θ :=
      (hasDerivAt_const θ t).prodMk (((hasDerivAt_id θ).mul_const s).congr_deriv (one_mul s))
    have h := (LcoC α).hasFDerivAt.comp_hasDerivAt θ (hG.comp_hasDerivAt θ hc)
    have e : ((0 : Fin d → ℝ), s) = s • ((0 : Fin d → ℝ), (1 : ℝ)) := by
      ext <;> simp
    have e2 : s * psiO sl π α (θ, (t, s)) =
        LcoC α (fderiv ℝ (Gx (At sl) π) (t, θ * s) ((0 : Fin d → ℝ), s)) := by
      rw [e, map_smul, map_smul, smul_eq_mul]; rfl
    rw [e2]; exact h
  have hcont : ContinuousOn (fun θ => s * psiO sl π α (θ, (t, s))) (uIcc 0 1) := by
    intro θ hθ
    rw [uIcc_of_le zero_le_one] at hθ
    have h1 := (psiO_contDiffAt sl π α (q := (θ, (t, s))) (hp θ hθ)).continuousAt
    have h2 : ContinuousAt (fun θ : ℝ => (θ, (t, s))) θ :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact (continuousAt_const.mul (ContinuousAt.comp (g := psiO sl π α)
      (f := fun θ : ℝ => (θ, (t, s))) h1 h2)).continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hI
  simp only [one_mul, zero_mul, Gx_zero, map_zero, sub_zero] at hI
  rw [Om]
  exact hI.symm

theorem Om_zero (π : List (Link ℤ × Bool)) (α : LieIdx N) (t : Fin d → ℝ) :
    Om sl π α (t, 0) = YMFlow.Lib.Misc.Lco α (π.map fun a => YMFlow.Lib.OneStep.sgn a.2 • (At sl t a.1).mat).sum := by
  have hG : HasFDerivAt (Gx (At sl) π) (fderiv ℝ (Gx (At sl) π) (t, 0)) (t, 0) :=
    ((Gx_contDiffAt (contDiff_At sl) π (p := (t, 0)) (by simp [Mx_zero])).differentiableAt
      (by simp)).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ => (t, s)) ((0 : Fin d → ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0)
  have h1 := hG.comp_hasDerivAt (0 : ℝ) hc
  have hu := h1.unique (hasDerivAt_Gx (At sl) π t)
  have e : (fun θ : ℝ => psiO sl π α (θ, (t, 0))) =
      fun _ => LcoC α (fderiv ℝ (Gx (At sl) π) (t, 0) (0, 1)) := by
    funext θ; simp [psiO]
  rw [Om, e, intervalIntegral.integral_const, sub_zero, one_smul, LcoC_apply]
  exact congrArg (YMFlow.Lib.Misc.Lco α) hu

theorem list_sum_filter {M : Type} [AddCommMonoid M] (f : Link ℤ × Bool → M) (S : Finset (Link ℤ))
    (hf : ∀ a : Link ℤ × Bool, a.1 ∉ S → f a = 0) (L : List (Link ℤ × Bool)) :
    (L.map f).sum = ((L.filter fun a => decide (a.1 ∈ S)).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a.1 ∈ S
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using h), List.map_cons, List.sum_cons, ih, hf a h,
        zero_add]

theorem coord_Wfill_zero (t : Fin d → ℝ) (e : Link ℤ) (α : LieIdx N) :
    inner ℝ (lieBasis N α) (Wfill 0 (At sl t) e) =
      YMFlow.Lib.Misc.Lco α ((pat (Ssl sl) e).map fun a => YMFlow.Lib.OneStep.sgn a.2 • (At sl t a.1).mat).sum := by
  have h0 : Wfill 0 (At sl t) e = W0 (At sl t) (e.1, e.2) := by simp [Wfill]
  rw [h0, YMFlow.Lib.OneStep.W0_eq_loop, list_sum_filter _ (Ssl sl) (fun a ha => by rw [At_off sl t ha, smul_zero]),
    ← YMFlow.Lib.Misc.Lco_mat, YMFlow.Lib.SUChart.lie_mat_sum, List.map_map]
  rfl

theorem coord_Wfill_ne {t : Fin d → ℝ} {s : ℝ} (hs : s ≠ 0) (e : Link ℤ) (α : LieIdx N)
    (hM : ‖Mx (At sl) (pat (Ssl sl) e) (t, s) - 1‖ < 1 / 2) :
    inner ℝ (lieBasis N α) (Wfill s (At sl t) e) = s⁻¹ * LcoC α (Gx (At sl) (pat (Ssl sl) e) (t, s)) := by
  have hU : ∀ f ∉ Ssl sl, expField (s • At sl t) f = 1 := by
    intro f hf
    show expSU ((s • At sl t) f) = 1
    rw [Pi.smul_apply, At_off sl t hf, smul_zero, YMFlow.Lib.SUChart.expSU_zero']
  have hL : ((loopHol (expField (s • At sl t)) 0 e.1 e.2 : SU N) : YMFlow.Lib.SUChart.Mat N) = Mx (At sl) (pat (Ssl sl) e) (t, s) := by
    rw [YMFlow.Lib.OneStep.loopHol_eq_lval, lval_filter _ (Ssl sl) hU, lval_mat]
    unfold Mx pat
    congr 1
    refine List.map_congr_left fun a _ => ?_
    congr 1
    show YMFlow.Lib.OneStep.sgn a.2 • (s • (At sl t a.1).mat) = _
    rw [smul_smul, mul_comm]
  simp only [Wfill, if_neg hs, inner_smul_right, logSU]
  rw [hL, logSeries_eq_Lg hM]
  rfl

theorem coord_Wfill_Om (t₀ : Fin d → ℝ) :
    ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), ∀ (e : Link ℤ) (α : LieIdx N),
      inner ℝ (lieBasis N α) (Wfill p.2 (At sl p.1) e) = Om sl (pat (Ssl sl) e) α p := by
  have h := (Filter.eventually_all_finite (patterns_finite (Ssl sl))).2 fun π _ => good_nhds sl t₀ π
  filter_upwards [h] with p hp
  intro e α
  have hgood := hp (pat (Ssl sl) e) ⟨e, rfl⟩
  obtain ⟨t, s⟩ := p
  by_cases hs : s = 0
  · subst hs
    rw [coord_Wfill_zero, Om_zero]
  · have h1 := hgood 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h1
    rw [coord_Wfill_ne sl hs e α h1, Gx_eq_Om sl _ α hgood]
    field_simp

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Set Filter
open scoped ContDiff Topology

variable {N : ℕ} {d : ℕ} (sl : Fin d → Link ℤ × LieIdx N) (t₀ : Fin d → ℝ)

/-- The pairs (pattern, colour). -/
abbrev PQ := ↥(Set.range (pat (Ssl sl))) × LieIdx N

instance : Fintype (PQ sl) := by
  haveI := (patterns_finite (Ssl sl)).to_subtype
  exact Fintype.ofFinite _

/-- The pair of a slot. -/
def kap (x : Link ℤ × LieIdx N) : PQ sl := (⟨pat (Ssl sl) x.1, x.1, rfl⟩, x.2)

/-- The function of a pair. -/
def OmQ (q : PQ sl) (p : (Fin d → ℝ) × ℝ) : ℝ := Om sl q.1.1 q.2 p

theorem OmQ_contDiffAt (q : PQ sl) : ContDiffAt ℝ ∞ (OmQ sl q) (t₀, 0) := Om_contDiffAt sl t₀ _ _

/-- A bound of the `Om` near `0`. -/
theorem OmQ_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), ∀ q, |OmQ sl q p| ≤ B := by
  refine ⟨∑ q, (|OmQ sl q (t₀, 0)| + 1), Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  have h : ∀ q, ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), |OmQ sl q p| ≤ |OmQ sl q (t₀, 0)| + 1 := by
    intro q
    have hc := (OmQ_contDiffAt sl t₀ q).continuousAt
    have h1 : ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), OmQ sl q p ∈ Metric.ball (OmQ sl q (t₀, 0)) 1 :=
      hc (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h1] with p hp
    rw [Metric.mem_ball, Real.dist_eq] at hp
    have := abs_sub_abs_le_abs_sub (OmQ sl q p) (OmQ sl q (t₀, 0))
    linarith
  filter_upwards [eventually_all.2 h] with p hp q
  exact (hp q).trans (Finset.single_le_sum (f := fun q => |OmQ sl q (t₀, 0)| + 1)
    (fun _ _ => by positivity) (Finset.mem_univ q))

theorem coord_eq_OmQ : ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), ∀ x : Link ℤ × LieIdx N,
    inner ℝ (lieBasis N x.2) (Wfill p.2 (At sl p.1) x.1) = OmQ sl (kap sl x) p := by
  filter_upwards [coord_Wfill_Om sl t₀] with p hp x
  exact hp x.1 x.2

/-- The grouped coefficients. -/
def cP (P : ZPoly N) (d' : ℕ) (q : Fin d' → PQ sl) : ℝ :=
  ∑' x : ((fun x : Fin d' → Link ℤ × LieIdx N => fun i => kap sl (x i)) ⁻¹' {q}), P d' x

theorem summable_near (P : ZPoly N) (hP : ∀ d', Summable fun x : Fin d' → Link ℤ × LieIdx N => |P d' x|) :
    ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), ∀ d' : ℕ, Summable fun x : Fin d' → Link ℤ × LieIdx N =>
      |P d' x * ∏ i, inner ℝ (lieBasis N (x i).2) (Wfill p.2 (At sl p.1) (x i).1)| := by
  obtain ⟨B, hB0, hB⟩ := OmQ_bound sl t₀
  filter_upwards [hB, coord_eq_OmQ sl t₀] with p hp hc d'
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) ((hP d').mul_right (B ^ d'))
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |inner ℝ (lieBasis N (x i).2) (Wfill p.2 (At sl p.1) (x i).1)|
      ≤ ∏ _i : Fin d', B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => by
        rw [hc (x i)]; exact hp _
    _ = B ^ d' := by simp

theorem eval_eq_near (P : ZPoly N) {D : ℕ} (hD : P.DegLE D)
    (hP : ∀ d', Summable fun x : Fin d' → Link ℤ × LieIdx N => |P d' x|) :
    ∀ᶠ p in 𝓝 (t₀, (0 : ℝ)), P.eval (Wfill p.2 (At sl p.1)) =
      ∑ d' ∈ Finset.range (D + 1), ∑ q : Fin d' → PQ sl, cP sl P d' q * ∏ i, OmQ sl (q i) p := by
  filter_upwards [summable_near sl t₀ P hP, coord_eq_OmQ sl t₀] with p hs hc
  unfold ZPoly.eval
  rw [tsum_eq_sum (s := Finset.range (D + 1)) fun d' hd' => by
    rw [hD d' (by simpa using hd')]; simp]
  refine Finset.sum_congr rfl fun d' _ => ?_
  have e : ∀ x : Fin d' → Link ℤ × LieIdx N,
      P d' x * ∏ i, inner ℝ (lieBasis N (x i).2) (Wfill p.2 (At sl p.1) (x i).1) =
        P d' x * ∏ i, OmQ sl (kap sl (x i)) p := fun x => by simp only [hc]
  simp only [e]
  have hs' : Summable fun x : Fin d' → Link ℤ × LieIdx N => P d' x * ∏ i, OmQ sl (kap sl (x i)) p := by
    refine (hs d').of_abs.congr fun x => ?_
    exact e x
  have hf := hs'.hasSum.tsum_fiberwise (fun x : Fin d' → Link ℤ × LieIdx N => fun i => kap sl (x i))
  rw [← (hasSum_fintype _).unique hf]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cP, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  have hx : ∀ i, kap sl (x.1 i) = q i := fun i => congrFun (x.2 : (fun i => kap sl (x.1 i)) = q) i
  simp only [hx]

theorem eval_contDiffAt (P : ZPoly N) {D : ℕ} (hD : P.DegLE D)
    (hP : ∀ d', Summable fun x : Fin d' → Link ℤ × LieIdx N => |P d' x|) :
    ContDiffAt ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => P.eval (Wfill p.2 (At sl p.1))) (t₀, 0) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (eval_eq_near sl t₀ P hD hP)
  refine ContDiffAt.sum fun d' _ => ContDiffAt.sum fun q _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun i _ => OmQ_contDiffAt sl t₀ (q i)

end YMFlow.Lib.Poly
end
end

section

noncomputable section

namespace YMFlow.Lib.Poly

open YMFlow Finset Filter Topology
open scoped ContDiff

/-- `C^∞` at `0`. -/
abbrev Sm (f : ℝ → ℝ) : Prop := ContDiffAt ℝ ∞ f 0

theorem Sm.of {f : ℝ → ℝ} (hf : Sm f) (j : ℕ) : ContDiffAt ℝ j f 0 := contDiffAt_infty.1 hf j

/-! ## Taylor coefficients at `0` -/

theorem tc_add {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) (j : ℕ) :
    taylorCoeff j (fun s => f s + g s) = taylorCoeff j f + taylorCoeff j g := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_add (hf.of j) (hg.of j), add_div]

theorem tc_mul_const (c : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    taylorCoeff j (fun s => f s * c) = taylorCoeff j f * c := by
  simp_rw [mul_comm _ c]
  rw [YMFlow.Lib.Taylor.taylorCoeff_const_mul, mul_comm]

theorem tc_mul {f g : ℝ → ℝ} (hf : Sm f) (hg : Sm g) (j : ℕ) :
    taylorCoeff j (fun s => f s * g s) =
      ∑ l ∈ range (j + 1), taylorCoeff l f * taylorCoeff (j - l) g := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_mul (hf.of j) (hg.of j), Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hl)
  have h := Nat.choose_mul_factorial_mul_factorial hl'
  have hj : (j.factorial : ℝ) = j.choose l * l.factorial * (j - l).factorial := by
    exact_mod_cast h.symm
  rw [hj]
  have h1 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j - l).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (j.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl').ne'
  field_simp

theorem tc_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ x ∈ s, Sm (f x)) (j : ℕ) :
    taylorCoeff j (fun t => ∑ x ∈ s, f x t) = ∑ x ∈ s, taylorCoeff j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [YMFlow.Lib.Misc.tc_const]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hs : Sm (fun t => ∑ y ∈ s, f y t) :=
      ContDiffAt.sum fun y hy => hf y (mem_insert_of_mem hy)
    rw [tc_add (hf x (mem_insert_self x s)) hs, ih fun y hy => hf y (mem_insert_of_mem hy)]

/-- `c_j(s^p f) = c_{j-p}(f)` for `p ≤ j`, and `0` for `j < p`. -/
theorem tc_pow_mul {f : ℝ → ℝ} (hf : Sm f) (p j : ℕ) :
    taylorCoeff j (fun s => s ^ p * f s) = if p ≤ j then taylorCoeff (j - p) f else 0 := by
  have hp : Sm (fun s : ℝ => s ^ p) := contDiffAt_id.pow p
  rw [tc_mul hp hf]
  simp_rw [YMFlow.Lib.Misc.tc_pow_id]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [mem_range]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

/-- A function which is even or odd up to the sign `(-1)^p` has vanishing Taylor coefficients of the
other parity. -/
theorem tc_parity {f : ℝ → ℝ} {p : ℕ} (hf : ∀ s, f (-s) = (-1) ^ p * f s) {j : ℕ}
    (hj : Odd (j + p)) : taylorCoeff j f = 0 := by
  unfold taylorCoeff
  have h1 : iteratedDeriv j (fun s => f (-s)) 0 = (-1 : ℝ) ^ j * iteratedDeriv j f 0 := by
    rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
  have h2 : iteratedDeriv j (fun s => f (-s)) 0 = (-1 : ℝ) ^ p * iteratedDeriv j f 0 := by
    simp_rw [hf]
    exact iteratedDeriv_const_mul_field _ _
  have h3 : ((-1 : ℝ) ^ j - (-1) ^ p) * iteratedDeriv j f 0 = 0 := by
    rw [sub_mul, ← h1, ← h2, sub_self]
  have h4 : (-1 : ℝ) ^ j - (-1) ^ p ≠ 0 := by
    rcases Nat.even_or_odd j with he | ho
    · have hp : Odd p := by
        rcases Nat.even_or_odd p with hpe | hpo
        · exact absurd hj (Nat.not_odd_iff_even.2 (he.add hpe))
        · exact hpo
      rw [he.neg_one_pow, hp.neg_one_pow]; norm_num
    · have hp : Even p := by
        rcases Nat.even_or_odd p with hpe | hpo
        · exact hpe
        · exact absurd hj (Nat.not_odd_iff_even.2 (ho.add_odd hpo))
      rw [ho.neg_one_pow, hp.neg_one_pow]; norm_num
  rw [(mul_eq_zero.1 h3).resolve_left h4, zero_div]

/-! ## `Ĝ_i` and the formulas for `s̃_i`, `ϱ̃_i` -/

/-- The denominator `1 + Σ_h a_{m+i,h} x^h` of (e.zflow), at `x = s²Ĝ_i(s)`. -/
def denom (a : ℕ → ℕ → ℝ) (m n i : ℕ) (g s : ℝ) : ℝ :=
  1 + ∑ h ∈ Icc 1 n, a (m + i) h * (s ^ 2 * g) ^ h

/-- `Ĝ_i(s)`, with `z_i(s²) = s²Ĝ_i(s)`. -/
def gh (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, s => gh a m n i s / denom a m n i (gh a m n i s) s

theorem denom_zero (a : ℕ → ℕ → ℝ) (m n i : ℕ) (g : ℝ) : denom a m n i g 0 = 1 := by
  unfold denom
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun h hh => ?_
  have h1 : 1 ≤ h := (mem_Icc.1 hh).1
  simp [zero_pow (by omega : h ≠ 0)]

theorem gh_zero (a : ℕ → ℕ → ℝ) (m n : ℕ) : ∀ i, gh a m n i 0 = 1
  | 0 => rfl
  | i + 1 => by rw [gh, gh_zero a m n i, denom_zero, div_one]

theorem zflow_sq (a : ℕ → ℕ → ℝ) (m n : ℕ) (s : ℝ) :
    ∀ i, zflow a m n i (s ^ 2) = s ^ 2 * gh a m n i s
  | 0 => by simp [zflow, gh]
  | i + 1 => by
    rw [zflow, gh, zflow_sq a m n s i, mul_div_assoc]
    rfl

theorem sTilde_eq (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s : ℝ) :
    sTilde a m n i s = s * Real.sqrt (gh a m n i s) := by
  unfold sTilde
  split_ifs with hs
  · simp [hs]
  · rw [zflow_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]

theorem rhoTilde_eq (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s : ℝ) :
    rhoTilde a m n i s = Real.sqrt (gh a m n (i + 1) s / gh a m n i s) := by
  unfold rhoTilde
  split_ifs with hs
  · simp [hs, gh_zero]
  · rw [zflow_sq, zflow_sq, mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

theorem gh_neg (a : ℕ → ℕ → ℝ) (m n : ℕ) (s : ℝ) : ∀ i, gh a m n i (-s) = gh a m n i s
  | 0 => rfl
  | i + 1 => by
    simp only [gh, denom, gh_neg a m n s i, neg_sq]

theorem denom_sm (a : ℕ → ℕ → ℝ) (m n i : ℕ) {g : ℝ → ℝ} (hg : Sm g) :
    Sm (fun s => denom a m n i (g s) s) := by
  unfold denom
  refine contDiffAt_const.add (ContDiffAt.sum fun h _ => contDiffAt_const.mul ?_)
  exact ((contDiffAt_id.pow 2).mul hg).pow h

theorem gh_sm (a : ℕ → ℕ → ℝ) (m n : ℕ) : ∀ i, Sm (gh a m n i)
  | 0 => contDiffAt_const
  | i + 1 => by
    have h := (gh_sm a m n i).div (denom_sm a m n i (gh_sm a m n i)) (by
      simp [denom_zero])
    exact h

theorem sqrt_sm {g : ℝ → ℝ} (hg : Sm g) (h0 : g 0 = 1) : Sm (fun s => Real.sqrt (g s)) :=
  hg.sqrt (by rw [h0]; exact one_ne_zero)

/-- The function `s ↦ s̃_i(s)^p ϱ̃_i(s)^d`. -/
def sr (a : ℕ → ℕ → ℝ) (m n i p d : ℕ) (s : ℝ) : ℝ := sTilde a m n i s ^ p * rhoTilde a m n i s ^ d

/-- `τ_i(j,p,d)`: the coefficient of `s^j` of `s̃_i^p ϱ̃_i^d`. -/
def tau (a : ℕ → ℕ → ℝ) (m n i j p d : ℕ) : ℝ := taylorCoeff j (sr a m n i p d)

/-- `ϱ̃_i = √(Ĝ_{i+1}/Ĝ_i)` as a function. -/
def rh (a : ℕ → ℕ → ℝ) (m n i : ℕ) (s : ℝ) : ℝ := Real.sqrt (gh a m n (i + 1) s / gh a m n i s)

theorem rh_sm (a : ℕ → ℕ → ℝ) (m n i : ℕ) : Sm (rh a m n i) := by
  refine sqrt_sm ((gh_sm a m n (i + 1)).div (gh_sm a m n i) (by rw [gh_zero]; exact one_ne_zero)) ?_
  simp [gh_zero]

theorem sr_eq (a : ℕ → ℕ → ℝ) (m n i p d : ℕ) :
    sr a m n i p d = fun s => s ^ p * ((Real.sqrt (gh a m n i s)) ^ p * rh a m n i s ^ d) := by
  funext s
  rw [sr, sTilde_eq, rhoTilde_eq, mul_pow, mul_assoc]
  rfl

theorem sr_sm (a : ℕ → ℕ → ℝ) (m n i p d : ℕ) : Sm (sr a m n i p d) := by
  rw [sr_eq]
  exact (contDiffAt_id.pow p).mul (((sqrt_sm (gh_sm a m n i) (gh_zero a m n i)).pow p).mul
    ((rh_sm a m n i).pow d))

theorem sr_neg (a : ℕ → ℕ → ℝ) (m n i p d : ℕ) (s : ℝ) :
    sr a m n i p d (-s) = (-1) ^ p * sr a m n i p d s := by
  simp only [sr, sTilde_eq, rhoTilde_eq, gh_neg]
  rw [neg_mul, neg_pow]
  ring

theorem tau_zero (a : ℕ → ℕ → ℝ) (m n i p d : ℕ) : tau a m n i 0 p d = if p = 0 then 1 else 0 := by
  unfold tau
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_eq, sr, sTilde_eq, rhoTilde_eq]
  simp only [gh_zero, div_one, Real.sqrt_one, one_pow, mul_one]
  split_ifs with h
  · simp [h]
  · exact zero_pow h

theorem tau_lt (a : ℕ → ℕ → ℝ) (m n i : ℕ) {j p : ℕ} (d : ℕ) (h : j < p) : tau a m n i j p d = 0 := by
  unfold tau
  rw [sr_eq, tc_pow_mul (((sqrt_sm (gh_sm a m n i) (gh_zero a m n i)).pow p).mul
    ((rh_sm a m n i).pow d)), if_neg (by omega)]

theorem tau_odd (a : ℕ → ℕ → ℝ) (m n i : ℕ) {j p : ℕ} (d : ℕ) (h : Odd (j + p)) :
    tau a m n i j p d = 0 :=
  tc_parity (sr_neg a m n i p d) h

end YMFlow.Lib.Poly
end
end
