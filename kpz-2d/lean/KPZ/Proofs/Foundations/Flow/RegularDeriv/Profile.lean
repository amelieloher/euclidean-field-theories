module

public import KPZ.Statements.Foundations.NoiseCalculus
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Foundations.Profile.Smoothness
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.TorusNorm

/-!
# Uniform endpoint derivative bounds for bridge profiles

Difference quotients in the noise Hilbert space identify the derivatives with
their pointwise formulas. Affine dependence on the endpoints then bounds the
operator norm by a spatial derivative bound for the periodized mollifier. The
profile and the affine bridge parametrization are from Section 8.2.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace KPZ.Foundations

private theorem ae_deriv_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → Lp ℝ 2 μ} {F' : Lp ℝ 2 μ} {f : α → ℝ → ℝ} {f' : α → ℝ}
    (hF : HasDerivAt F F' 0) (hf : ∀ t, ⇑(F t) =ᵐ[μ] fun p => f p t)
    (hd : ∀ᵐ p ∂μ, HasDerivAt (f p) (f' p) 0) :
    ⇑F' =ᵐ[μ] f' := by
  let Q (t : ℝ) := t⁻¹ • (F t - F 0)
  have hQ : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 F') := by
    simpa only [Q, zero_add] using hF.tendsto_slope_zero
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨u, hu, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae'
  have heq (k : ℕ) : ⇑(Q (u k)) =ᵐ[μ] fun p =>
      (u k)⁻¹ • (f p (u k) - f p 0) := by
    filter_upwards [Lp.coeFn_smul ((u k)⁻¹) (F (u k) - F 0), Lp.coeFn_sub (F (u k)) (F 0),
      hf (u k), hf 0] with p h₁ h₂ h₃ h₄
    simpa only [Q, h₂, Pi.smul_apply, Pi.sub_apply, h₃, h₄] using h₁
  filter_upwards [hlim, hd, ae_all_iff.2 heq] with p hp hdp hqp
  apply tendsto_nhds_unique hp
  have hpoint := hdp.tendsto_slope_zero.comp hu
  change Tendsto (fun k => (u k)⁻¹ • (f p (0 + u k) - f p 0)) atTop (𝓝 (f' p)) at hpoint
  simpa only [zero_add, hqp] using hpoint

private theorem hasDerivAt_affine_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x u : E} {A : E →L[ℝ] F}
    (h : HasFDerivAt f A x) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (A u) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hbase : HasFDerivAt f A (x + (0 : ℝ) • u) := by simpa only [zero_smul, add_zero] using h
  exact hbase.comp_hasDerivAt 0 hline

private theorem ae_iteratedFDeriv_L2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Lp ℝ 2 μ} {f : α → E → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (f p)) (heq : ∀ x, ⇑(F x) =ᵐ[μ] fun p => f p x)
    (i : ℕ) (x : E) (u : Fin i → E) :
    ⇑(iteratedFDeriv ℝ i F x u) =ᵐ[μ] fun p => iteratedFDeriv ℝ i (f p) x u := by
  induction i generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using heq x
  | succ i ih =>
    let G (y : E) := iteratedFDeriv ℝ i F y (Fin.tail u)
    let g (p : α) (y : E) := iteratedFDeriv ℝ i (f p) y (Fin.tail u)
    have hFi : Differentiable ℝ (iteratedFDeriv ℝ i F) :=
      hF.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast (ENat.natCast_lt_top i))
    have hfi (p : α) : Differentiable ℝ (iteratedFDeriv ℝ i (f p)) :=
      (hf p).differentiable_iteratedFDeriv (m := i) (by exact_mod_cast (ENat.natCast_lt_top i))
    simp only [(hFi x).iteratedFDeriv_succ_apply_left',
      (hfi _ _).iteratedFDeriv_succ_apply_left']
    have hG : DifferentiableAt ℝ G x := (hFi x).continuousMultilinear_apply_const _
    have hg (p : α) : DifferentiableAt ℝ (g p) x := (hfi p x).continuousMultilinear_apply_const _
    exact ae_deriv_L2 (hasDerivAt_affine_line (u := u 0) hG.hasFDerivAt)
      (fun t => ih (x + t • u 0) (Fin.tail u))
      (ae_of_all _ fun p => hasDerivAt_affine_line (u := u 0) (hg p).hasFDerivAt)

private theorem norm_torusRep_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l ≠ ⊤) (x : Plane) :
    ‖torusRep l x‖ ≤ l.toReal := by
  have ha := ENNReal.toReal_pos hl.ne' hlt
  have h := KPZ.norm_le_two_mul (a := l.toReal / 2) (by positivity) (x := torusRep l x) (by
    intro i
    rw [torusRep, dite_eq_left ha]
    change |toIcoMod ha (-(l.toReal / 2)) (x i)| ≤ l.toReal / 2
    have hm := toIcoMod_mem_Ico ha (-(l.toReal / 2)) (x i)
    rw [abs_le]
    exact ⟨hm.1, by linarith only [hm.2]⟩)
  linarith only [h]

private theorem tsupport_rescale (η : Mollifier) {d : ℝ} (hd : 0 < d) :
    tsupport (rescale d η) ⊆ closedBall (0 : Plane) (d / 8) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (Profile.rescale_vanishes η hd h)

private theorem exists_mollifier_deriv_bound (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hl : 0 < l) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ j, ∀ x : Plane, ‖iteratedFDeriv ℝ i (periodize l (rescale d η)) x‖ ≤ B := by
  by_cases hlt : l = ⊤
  · subst l
    rw [periodize_top]
    have hc : HasCompactSupport (rescale d η) := (isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure (tsupport_rescale η hd)
    exact hc.exists_bound_iteratedFDeriv (Profile.contDiff_rescale η d) j
  let φ := periodize l (rescale d η)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := Profile.contDiff_periodize hl (Profile.contDiff_rescale η d)
    (fun _ => Profile.rescale_vanishes η hd)
  have hbound (i : ℕ) : ∃ B : ℝ, ∀ x : Plane, ‖iteratedFDeriv ℝ i φ x‖ ≤ B := by
    have hc : Continuous (iteratedFDeriv ℝ i φ) := hφ.continuous_iteratedFDeriv (by simp)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Plane) l.toReal).image hc).isBounded.exists_norm_le
    refine ⟨B, fun x => ?_⟩
    have hx : torusRep l x ∈ closedBall (0 : Plane) l.toReal := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_torusRep_le hl hlt x
    have hshift : (fun y => φ (y + (torusRep l x - x))) = φ :=
      funext fun y => WeightAux.periodize_add_lattice l (rescale d η) y (WeightAux.torusRep_sub_mem l x)
    have hder := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := φ) i (torusRep l x - x) x
    rw [hshift, add_sub_cancel] at hder
    exact (congrArg norm hder).le.trans (hB _ (mem_image_of_mem _ hx))
  choose B hB using hbound
  refine ⟨max 0 ((Finset.range (j + 1)).sup' ⟨0, by simp⟩ B), le_max_left _ _, ?_⟩
  intro i hi x
  exact (hB i x).trans ((Finset.le_sup' B (Finset.mem_range_succ_iff.2 hi)).trans (le_max_right _ _))

private noncomputable def endpointSlope (θ : unitInterval) : (Plane × Plane) →L[ℝ] Plane :=
  (1 - (θ : ℝ)) • ContinuousLinearMap.fst ℝ Plane Plane +
    (θ : ℝ) • ContinuousLinearMap.snd ℝ Plane Plane

private theorem endpointSlope_bound (θ : unitInterval) (u : Plane × Plane) :
    ‖endpointSlope θ u‖ ≤ ‖u‖ := by
  have hθ := θ.property
  change ‖(1 - (θ : ℝ)) • u.1 + (θ : ℝ) • u.2‖ ≤ _
  calc
    _ ≤ (1 - (θ : ℝ)) * ‖u.1‖ + (θ : ℝ) * ‖u.2‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ.2),
        Real.norm_of_nonneg hθ.1] using norm_add_le ((1 - (θ : ℝ)) • u.1) ((θ : ℝ) • u.2)
    _ ≤ (1 - (θ : ℝ)) * ‖u‖ + (θ : ℝ) * ‖u‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le u) (sub_nonneg.2 hθ.2))
        (mul_le_mul_of_nonneg_left (norm_snd_le u) hθ.1)
    _ = ‖u‖ := by ring

private theorem ae_profile_deriv_formula (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ)
    (b : C(unitInterval, Plane)) (i : ℕ) (z : Plane × Plane) (u : Fin i → Plane × Plane) :
    let F (z' : Plane × Plane) := pathProfile η d v l (Icc s t) (bridgePath s t z'.1 z'.2 b)
    let X := bridgePath s t z.1 z.2 b
    let φ := periodize l (rescale d η)
    ∀ᵐ p ∂spaceTimeMeasure l, iteratedFDeriv ℝ i F z u p =
      (Real.sqrt v * (Icc s t).indicator (1 : ℝ → ℝ) p.1) *
        iteratedFDeriv ℝ i φ (X p.1 - p.2)
          (fun k => endpointSlope (projIcc 0 1 zero_le_one ((p.1 - s) / (t - s))) (u k)) := by
  dsimp only
  let F (z' : Plane × Plane) := pathProfile η d v l (Icc s t) (bridgePath s t z'.1 z'.2 b)
  let f (p : ℝ × Plane) (z' : Plane × Plane) :=
    pathProfileFun η d v l (Icc s t) (bridgePath s t z'.1 z'.2 b) p
  let φ := periodize l (rescale d η)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := Profile.contDiff_periodize hl (Profile.contDiff_rescale η d)
    (fun _ => Profile.rescale_vanishes η hd)
  have hm : volume (Icc s t) < ⊤ := isCompact_Icc.measure_lt_top
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    Profile.smooth_profile η hd hv hl measurableSet_Icc hm s t b
  let θ (p : ℝ × Plane) := projIcc 0 1 zero_le_one ((p.1 - s) / (t - s))
  let c (p : ℝ × Plane) := Real.sqrt (t - s) • b (θ p) - p.2
  let A (p : ℝ × Plane) := endpointSlope (θ p)
  let a (p : ℝ × Plane) := Real.sqrt v * (Icc s t).indicator (1 : ℝ → ℝ) p.1
  have hX (p : ℝ × Plane) (y : Plane × Plane) :
      bridgePath s t y.1 y.2 b p.1 - p.2 = A p y + c p := by
    change y.1 + (θ p : ℝ) • (y.2 - y.1) + Real.sqrt (t - s) • b (θ p) - p.2 =
      ((1 - (θ p : ℝ)) • y.1 + (θ p : ℝ) • y.2) + (Real.sqrt (t - s) • b (θ p) - p.2)
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hf (p) : f p = fun y => a p • φ (A p y + c p) := by
    funext y
    simp only [f, a, φ, pathProfileFun, hX, smul_eq_mul]
  have hfc (p) : ContDiff ℝ (⊤ : ℕ∞) (fun y => φ (A p y + c p)) :=
    hφ.comp ((A p).contDiff.add contDiff_const)
  have hfs (p) : ContDiff ℝ (⊤ : ℕ∞) (f p) := by
    rw [hf]
    exact (hfc p).const_smul _
  have heq (y : Plane × Plane) : ⇑(F y) =ᵐ[spaceTimeMeasure l] fun p => f p y :=
    Profile.ae_profile_eq η hd hv hl measurableSet_Icc hm _
  filter_upwards [ae_iteratedFDeriv_L2 hF hfs heq i z u] with p hp
  rw [hp, hf, iteratedFDeriv_const_smul_apply' ((hfc p).of_le (by simp)).contDiffAt]
  have hcomp := (A p).iteratedFDeriv_comp_right
    (hφ.comp (contDiff_id.add contDiff_const) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => φ (x + c p))) z (i := i) (by simp)
  simp only [Function.comp_def, iteratedFDeriv_comp_add_right] at hcomp
  rw [hcomp, ← hX]
  rfl

private theorem profile_support_measure (d : ℝ) (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (s t : ℝ) (X : Path), ∃ S : Set (ℝ × Plane),
      MeasurableSet S ∧ spaceTimeMeasure l S = ENNReal.ofReal (t - s) * M ∧
      (∀ p : ℝ × Plane, p ∉ S → p.1 ∉ Icc s t ∨ (l = ⊤ ∧ d / 8 < ‖X p.1 - p.2‖)) := by
  by_cases hlt : l = ⊤
  · subst l
    refine ⟨volume (closedBall (0 : Plane) (d / 8)), measure_closedBall_lt_top.ne, ?_⟩
    intro s t X
    let S : Set (ℝ × Plane) := {p | p.1 ∈ Icc s t ∧ dist p.2 (X p.1) ≤ d / 8}
    have hS : MeasurableSet S :=
      (measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_le (continuous_snd.dist (X.continuous.comp continuous_fst)).measurable
          measurable_const)
    refine ⟨S, hS, ?_, ?_⟩
    · rw [spaceTimeMeasure_top, Measure.volume_eq_prod, Measure.prod_apply hS]
      have hsec (r : ℝ) : (volume : Measure Plane) (Prod.mk r ⁻¹' S) =
          (Icc s t).indicator (fun _ => volume (closedBall (0 : Plane) (d / 8))) r := by
        by_cases hr : r ∈ Icc s t
        · rw [indicator_of_mem hr]
          have he : Prod.mk r ⁻¹' S = closedBall (X r) (d / 8) :=
            Set.ext fun q => by simp only [S, mem_preimage, mem_ofPred_eq, hr, true_and, mem_closedBall]
          rw [he, EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
        · rw [indicator_of_notMem hr]
          have he : Prod.mk r ⁻¹' S = ∅ :=
            Set.ext fun q => by simp only [S, mem_preimage, mem_ofPred_eq, hr, false_and, mem_empty_iff_false]
          rw [he, measure_empty]
      simp_rw [hsec]
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, mul_comm]
    · intro p hp
      by_cases ht : p.1 ∈ Icc s t
      · right
        refine ⟨rfl, ?_⟩
        have hdist : d / 8 < dist p.2 (X p.1) := lt_of_not_ge fun h => hp ⟨ht, h⟩
        rwa [dist_comm, dist_eq_norm] at hdist
      · exact Or.inl ht
  · have hc : (volume : Measure Plane) (cell l) < ⊤ := by
      apply lt_of_le_of_lt (measure_mono (t := closedBall 0 l.toReal) ?_) measure_closedBall_lt_top
      intro q hq
      rw [mem_closedBall, dist_zero_right]
      exact KPZ.norm_le_of_mem_cell hl hlt _ hq
    refine ⟨volume (cell l), hc.ne, fun s t _ => ⟨Icc s t ×ˢ univ, measurableSet_Icc.prod
      MeasurableSet.univ, ?_, fun p hp => Or.inl (fun ht => hp ⟨ht, mem_univ _⟩)⟩⟩
    rw [spaceTimeMeasure, Measure.restrict_apply (measurableSet_Icc.prod MeasurableSet.univ),
      prod_inter_prod, inter_univ, univ_inter, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc]

/-- Every endpoint derivative of a bridge profile has an (L^2) bound uniform in the bridge. -/
public theorem profileDerivBound : ProfileDerivBound.Stmt := by
  intro η d l hd hl j
  obtain ⟨B, hB, hbound⟩ := exists_mollifier_deriv_bound η hd hl j
  obtain ⟨M, hM, hsupport⟩ := profile_support_measure d l hl
  refine ⟨B * Real.sqrt M.toReal, ?_⟩
  intro v hv s t hst b z i hi
  let F (z' : Plane × Plane) := pathProfile η d v l (Icc s t) (bridgePath s t z'.1 z'.2 b)
  let X := bridgePath s t z.1 z.2 b
  let φ := periodize l (rescale d η)
  obtain ⟨S, hS, hμ, hout⟩ := hsupport s t X
  have hfin : spaceTimeMeasure l S ≠ ⊤ := by
    rw [hμ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  let a := Real.sqrt v * B * ∏ k, ‖u k‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hLp : ‖iteratedFDeriv ℝ i F z u‖ ≤ ‖indicatorConstLp 2 hS hfin a‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_profile_deriv_formula η hd hv hl s t b i z u,
      indicatorConstLp_coeFn (p := 2) (c := a) (hs := hS) (hμs := hfin)] with p hp hval
    let w (k : Fin i) := endpointSlope (projIcc 0 1 zero_le_one ((p.1 - s) / (t - s))) (u k)
    change iteratedFDeriv ℝ i F z u p =
      (Real.sqrt v * (Icc s t).indicator (1 : ℝ → ℝ) p.1) *
        iteratedFDeriv ℝ i φ (X p.1 - p.2) w at hp
    rw [hp, hval]
    by_cases hpt : p.1 ∈ Icc s t
    · by_cases hpS : p ∈ S
      · rw [indicator_of_mem hpS, indicator_of_mem hpt, Pi.one_apply, mul_one, norm_mul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg ha]
        dsimp only [a]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact (iteratedFDeriv ℝ i φ (X p.1 - p.2)).le_mul_prod_of_opNorm_le_of_le
          (hbound i hi _) (fun k => endpointSlope_bound _ _)
      · obtain ⟨htop, hfar⟩ := (hout p hpS).resolve_left (fun hn => hn hpt)
        have hz : iteratedFDeriv ℝ i φ (X p.1 - p.2) = 0 := by
          unfold φ
          rw [htop, periodize_top]
          apply Function.notMem_support.1
          intro h
          have hm := tsupport_rescale η hd (support_iteratedFDeriv_subset i h)
          rw [mem_closedBall, dist_zero_right] at hm
          exact (not_lt_of_ge hm) hfar
        simp only [indicator_of_notMem hpS, hz, zero_apply, mul_zero, norm_zero, le_refl]
    · simp only [indicator_of_notMem hpt, mul_zero, zero_mul, norm_zero, norm_nonneg]
  refine hLp.trans_eq ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg ha, measureReal_def, hμ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 hst.le), Real.sqrt_mul (sub_nonneg.2 hst.le),
    Real.sqrt_mul hv]
  dsimp only [a]
  ring

end KPZ.Foundations
