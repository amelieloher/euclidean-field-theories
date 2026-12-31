module

public import SigmaModel.Statements.Spin.Expansion
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Derivative bounds for SpinHarmonicExpansion

The graph chart and normalized harmonic in L3293 and L3472–L3475.
-/

public section

noncomputable section

namespace SigmaModel.SpinHarmonic

open Set Metric
open scoped RealInnerProductSpace

private theorem analytic_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h := analyticAt_rexp.comp
    (analyticAt_const.mul (analyticAt_log hx) :
      AnalyticAt ℝ (fun y : ℝ => (1 / 2 : ℝ) * Real.log y) x)
  apply h.congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change Real.exp ((1 / 2 : ℝ) * Real.log y) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, mul_comm]

private theorem analytic_norm_sq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    AnalyticAt ℝ (fun u : EuclideanSpace ℝ ι => ‖u‖ ^ 2) v := by
  have he : (fun u : EuclideanSpace ℝ ι => ‖u‖ ^ 2) =
      fun u => ∑ j, (u j) ^ 2 := by
    funext u
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [pow_two]
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt v).pow 2

@[expose] def graph {n : ℕ} (q : Amb n × Amb n) : Amb n :=
  Real.sqrt (1 - ‖q.2‖ ^ 2) • q.1 + q.2

private theorem graph_analytic {n : ℕ} (q : Amb n × Amb n) (hq : ‖q.2‖ < 1) :
    AnalyticAt ℝ graph q := by
  have ha : AnalyticAt ℝ (fun p : Amb n × Amb n => 1 - ‖p.2‖ ^ 2) q :=
    analyticAt_const.sub ((analytic_norm_sq q.2).comp
      ((ContinuousLinearMap.snd ℝ (Amb n) (Amb n)).analyticAt q))
  have hpos : 0 < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
  have hh : AnalyticAt ℝ (fun p : Amb n × Amb n => Real.sqrt (1 - ‖p.2‖ ^ 2)) q :=
    AnalyticAt.comp (f := fun p : Amb n × Amb n => 1 - ‖p.2‖ ^ 2) (analytic_sqrt hpos) ha
  exact (hh.smul ((ContinuousLinearMap.fst ℝ (Amb n) (Amb n)).analyticAt q)).add
    ((ContinuousLinearMap.snd ℝ (Amb n) (Amb n)).analyticAt q)

private theorem tensorPow_analytic {n l : ℕ} (v : Amb n) : AnalyticAt ℝ (tensorPow l) v := by
  have h : AnalyticAt ℝ (fun (u : Amb n) (i : Fin l → Fin n) => ∏ a, u (i a)) v :=
    analyticAt_pi_iff.mpr fun i => Finset.analyticAt_fun_prod _ fun a _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (i a)).analyticAt v
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin l → Fin n => ℝ)).symm
  exact (L.toContinuousLinearMap.analyticAt _).comp h

private theorem projectedPower_ne_zero {n l : ℕ} (hn : 2 ≤ n) {v : Amb n} (hv : v ≠ 0) :
    (symTraceless n l).starProjection (tensorPow l v) ≠ 0 := by
  obtain ⟨P, c, h⟩ := Bg.Harmonics.proof n l hn
  have hP := (Bg.HarmonicDefs.proof n l P c h).1
  let q : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hq := h.2.2 q
  rw [Bg.spinHarmonic, hP] at hq
  intro hzero
  have he : Bg.spinPower l (q : Amb n) = (‖v‖⁻¹) ^ l • tensorPow l v :=
    Bg.Harmonics.spinPower_smul _ _
  rw [he, map_smul, hzero, smul_zero, smul_zero, norm_zero] at hq
  exact zero_ne_one hq

private theorem harmonic_analytic {n l : ℕ} (hn : 2 ≤ n) {v : Amb n} (hv : v ≠ 0) :
    AnalyticAt ℝ (harmonic l) v := by
  let P := (symTraceless n l).starProjection
  let f := fun u => P (tensorPow l u)
  have hf : AnalyticAt ℝ f v := (P.analyticAt _).comp (tensorPow_analytic v)
  have hne : ‖f v‖ ≠ 0 := norm_ne_zero_iff.mpr (projectedPower_ne_zero hn hv)
  have hs : AnalyticAt ℝ (fun u => ‖f u‖ ^ 2) v :=
    (analytic_norm_sq (f v)).comp hf
  have hpos : 0 < ‖f v‖ ^ 2 := sq_pos_of_ne_zero hne
  have hnorm : AnalyticAt ℝ (fun u => ‖f u‖) v := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      AnalyticAt.comp (f := fun u => ‖f u‖ ^ 2) (analytic_sqrt hpos) hs
  exact (hnorm.inv hne).smul hf

private theorem compact_derivative_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {U S : Set E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ S, ∀ j ≤ 5, ‖iteratedFDeriv ℝ j f v‖ ≤ C := by
  classical
  have h (j : Fin 6) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ S, ‖iteratedFDeriv ℝ j f v‖ ≤ B := by
    have hc := hf.continuousOn_iteratedFDerivWithin (m := (j : ℕ)) (by simp) hU.uniqueDiffOn
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hc.mono hSU)
    refine ⟨max 0 B, le_max_left _ _, fun v hv => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen _ hU (hSU hv)]
    exact (hB v hv).trans (le_max_right _ _)
  choose B hB h using h
  refine ⟨1 + ∑ i, B i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i), ?_⟩
  intro v hv j hj
  let i : Fin 6 := ⟨j, by omega⟩
  exact (h i v hv).trans ((Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

private theorem norm_affine_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F} (hu : IsOpen U) {f : F → G} (hf : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f U)
    (A : E →L[ℝ] F) (a : F) (v : E) (hv : a + A v ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun w => f (a + A w)) v‖ ≤
      ‖iteratedFDeriv ℝ j f (a + A v)‖ * ‖A‖ ^ j := by
  let U' : Set F := (fun w => a + w) ⁻¹' U
  have hU' : IsOpen U' := hu.preimage (continuous_const.add continuous_id)
  have hA : IsOpen (A ⁻¹' U') := hU'.preimage A.continuous
  let f' := fun w => f (a + w)
  have hf' : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f' U' :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hw => hw
  have hv' : A v ∈ U' := hv
  change ‖iteratedFDeriv ℝ j (f' ∘ A) v‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen j hA (show v ∈ A ⁻¹' U' from hv'),
    A.iteratedFDerivWithin_comp_right hf' hU'.uniqueDiffOn hA.uniqueDiffOn hv' (by simp),
    iteratedFDerivWithin_of_isOpen j hU' hv']
  change ‖(iteratedFDeriv ℝ j (fun w => f (a + w)) (A v)).compContinuousLinearMap
    (fun _ => A)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  simpa using (iteratedFDeriv ℝ j f (a + A v)).norm_compContinuousLinearMap_le (fun _ => A)

private theorem graph_sub_le {n : ℕ} (e : Sph n) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ‖graph ((e : Amb n), v) - e‖ ≤ 2 * ‖v‖ := by
  have hs : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hsq := Real.sq_sqrt hs
  have h₁ : Real.sqrt (1 - ‖v‖ ^ 2) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - ‖v‖ ^ 2)]
  have h₂ : ‖v‖ ^ 2 ≤ ‖v‖ := by nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hv)]
  have h₃ : Real.sqrt (1 - ‖v‖ ^ 2) ^ 2 ≤ Real.sqrt (1 - ‖v‖ ^ 2) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - ‖v‖ ^ 2)) (sub_nonneg.mpr h₁)]
  have he : graph ((e : Amb n), v) - e = (Real.sqrt (1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + v := by
    simp only [graph, sub_smul, one_smul, add_sub_right_comm]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
  simp only [show ‖(e : Amb n)‖ = 1 by simp, mul_one]
  linarith

/-- The unnormalized row average of graph-chart spins. -/
@[expose] def chartMean {X : Type*} [Fintype X] {n : ℕ} (e : Sph n) (p : X → ℝ)
    (v : X → Amb n) : Amb n :=
  ∑ x, p x • graph ((e : Amb n), v x)

/-- The harmonic of the row mean, on a ball where the selector is one. -/
@[expose] def chartHarmonic {X : Type*} [Fintype X] {n : ℕ} (l : ℕ) (e : Sph n)
    (p : X → ℝ) (v : X → Amb n) : Tensor n l :=
  harmonic l (chartMean e p v)

theorem mean_sub_le {X : Type*} [Fintype X] {n : ℕ} (e : Sph n) (p : X → ℝ)
    (hp : ∑ x, p x = 1) {v : X → Amb n} (hv : ‖v‖ ≤ 1) :
    ‖chartMean e p v - e‖ ≤ (∑ x, |p x|) * (2 * ‖v‖) := by
  have he : (∑ x, p x • (e : Amb n)) = e := by rw [← Finset.sum_smul, hp, one_smul]
  conv_lhs => rw [← he, chartMean, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((graph_sub_le e _ ((norm_le_pi_norm v x).trans hv)).trans
      (by gcongr; exact norm_le_pi_norm v x))
    (abs_nonneg _)

private theorem row_derivative_bounds (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X : Type*} [Fintype X] (e : Sph n) (p : X → ℝ),
      let U := ball (0 : X → Amb n) 1
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (chartMean e p) U ∧
      ∀ v : X → Amb n, ‖v‖ ≤ 1 / 2 → ∀ j ≤ 5,
        ‖iteratedFDeriv ℝ j (chartMean e p) v‖ ≤ A * ∑ x, |p x| := by
  let U : Set (Amb n × Amb n) := {v | ‖v.2‖ < 1}
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  let S := closedBall (0 : Amb n) 1 ×ˢ closedBall (0 : Amb n) (1 / 2)
  have hSU : S ⊆ U := by
    intro q hq
    have h₂ : ‖q.2‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hq.2
    exact h₂.trans_lt (by norm_num)
  have hgraph : ContDiffOn ℝ (⊤ : WithTop ℕ∞) graph U :=
    fun v hv => (graph_analytic v hv).contDiffAt.contDiffWithinAt
  obtain ⟨A, hA, hbound⟩ := compact_derivative_bound hU
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) hSU hgraph
  refine ⟨A, hA, ?_⟩
  intro X _ e p
  let a : Amb n × Amb n := (e, 0)
  let L (x : X) : (X → Amb n) →L[ℝ] Amb n × Amb n :=
    (0 : (X → Amb n) →L[ℝ] Amb n).prod (ContinuousLinearMap.proj x)
  have hL (x : X) : ‖L x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa [L, Prod.norm_def] using norm_le_pi_norm v x
  let q (x : X) (v : X → Amb n) := graph (a + L x v)
  have hq (x : X) : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (q x) (ball 0 1) := by
    apply hgraph.comp (contDiff_const.add (L x).contDiff).contDiffOn
    intro v hv
    have hv' : ‖v‖ < 1 := by simpa [mem_ball, dist_zero_right] using hv
    simpa [U, a, L] using (norm_le_pi_norm v x).trans_lt hv'
  have hq' : chartMean e p = fun v => ∑ x, p x • q x v := by
    funext v
    simp [chartMean, q, a, L]
  rw [hq']
  refine ⟨ContDiffOn.sum fun x _ => (hq x).const_smul _, ?_⟩
  intro v hv j hj
  have hv' : v ∈ ball (0 : X → Amb n) 1 := by
    simpa [mem_ball, dist_zero_right] using hv.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hs (x : X) : a + L x v ∈ S := by
    have h₂ := (norm_le_pi_norm v x).trans hv
    simpa [S, a, L, mem_closedBall, dist_zero_right] using h₂
  have hqAt (x : X) : ContDiffAt ℝ j (q x) v :=
    ((hq x).contDiffAt (isOpen_ball.mem_nhds hv')).of_le le_top
  rw [iteratedFDeriv_fun_sum_apply
    (fun x _ => (hqAt x).const_smul (p x))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hqAt x), norm_smul, Real.norm_eq_abs, mul_comm A]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_affine_comp hU hgraph (L x) a v (hSU (hs x)) j).trans ?_
  exact (mul_le_mul (hbound _ (hs x) j hj) (pow_le_one₀ (norm_nonneg _) (hL x))
    (by positivity) (zero_le_one.trans hA)).trans_eq (mul_one _)

theorem chartHarmonic_bounds (n l : ℕ) (hn : 2 ≤ n) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧
    ∀ {X : Type*} [Fintype X] (e : Sph n) (p : X → ℝ), (∑ x, p x) = 1 →
    (∑ x, |p x|) ≤ K →
    let U := ball (0 : X → Amb n) δ
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (chartHarmonic l e p) U ∧
      ∀ v ∈ U, 3 / 4 ≤ ‖chartMean e p v‖ ∧
        ‖iteratedFDeriv ℝ 5 (chartHarmonic l e p) v‖ ≤ M := by
  let W : Set (Amb n) := {0}ᶜ
  have hW : IsOpen W := isClosed_singleton.isOpen_compl
  let S := closedBall (0 : Amb n) 2 \ ball 0 (1 / 2)
  have hSW : S ⊆ W := by
    rintro v ⟨_, hv⟩ rfl
    exact hv (by simp)
  have hharm : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (harmonic l) W := by
    intro v hv
    exact (harmonic_analytic hn (by simpa [W] using hv)).contDiffAt.contDiffWithinAt
  obtain ⟨B, hB, hB'⟩ := compact_derivative_bound hW
    ((isCompact_closedBall _ _).diff isOpen_ball) hSW hharm
  obtain ⟨A, hA, hA'⟩ := row_derivative_bounds n
  let δ : ℝ := 1 / (8 * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 / 8 := by
    dsimp [δ]
    gcongr
    linarith
  refine ⟨(5 : ℕ).factorial * B * (A * K) ^ 5, δ, by positivity, hδ, hδ', ?_⟩
  intro X _ e p hp hp'
  let U := ball (0 : X → Amb n) δ
  have hnorm (v : X → Amb n) (hv : v ∈ U) : ‖v‖ < δ := by
    simpa [U, mem_ball, dist_zero_right] using hv
  have hmean (v : X → Amb n) (hv : v ∈ U) : ‖chartMean e p v - e‖ ≤ 1 / 4 := by
    have hv₁ := (hnorm v hv).le.trans (hδ'.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
    calc
      _ ≤ (∑ x, |p x|) * (2 * ‖v‖) := mean_sub_le e p hp hv₁
      _ ≤ K * (2 * δ) := by gcongr; exact (hnorm v hv).le
      _ = 1 / 4 := by dsimp [δ]; field_simp; ring
  have hmem (v : X → Amb n) (hv : v ∈ U) :
      chartMean e p v ∈ S ∧ 3 / 4 ≤ ‖chartMean e p v‖ := by
    have H := hmean v hv
    have he : ‖(e : Amb n)‖ = 1 := by simp
    have hdiff := abs_norm_sub_norm_le (chartMean e p v) (e : Amb n)
    rw [he] at hdiff
    have hlow := abs_le.mp (hdiff.trans H)
    refine ⟨⟨?_, ?_⟩, by linarith⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith
    · rw [mem_ball, dist_zero_right]
      linarith
  have hm := (hA' e p).1
  have hU : U ⊆ ball (0 : X → Amb n) 1 := fun v hv => by
    rw [mem_ball, dist_zero_right]
    exact (hnorm v hv).trans_le (hδ'.trans (by norm_num))
  refine ⟨hharm.comp (hm.mono hU) (fun v hv => hSW (hmem v hv).1), ?_⟩
  intro v hv
  have hv₁ : ‖v‖ ≤ 1 / 2 := (hnorm v hv).le.trans (hδ'.trans (by norm_num))
  have hv' := hmem v hv
  refine ⟨hv'.2, ?_⟩
  apply LocDerivative.norm_comp_at
    ((hm.contDiffAt (isOpen_ball.mem_nhds (hU hv))).of_le le_top)
    ((hharm.contDiffAt (hW.mem_nhds (hSW hv'.1))).of_le le_top)
    (hB' _ hv'.1)
  intro j hj hj'
  exact (((hA' e p).2 v hv₁ j hj').trans
    (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans hA))).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA hK) (by omega))

end SigmaModel.SpinHarmonic
