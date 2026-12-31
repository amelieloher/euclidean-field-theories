module

public import KPZ.Proofs.Foundations.Flow.Weak.NoiseTest
import KPZ.Proofs.Foundations.Flow.Weak.HeatSeries
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Contacts.GaussianBarrier
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Backward periodic heat tests

Positive time regularization permits smooth global tests. On the prescribed
time interval the time change has derivative minus one. The planar heat
equation then passes through the normally convergent lattice series.
-/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal Laplacian Topology

namespace KPZ.Foundations

private noncomputable def positiveTime (a t : ℝ) : ℝ :=
  a + Real.smoothTransition ((t - a) / a) * (t - a)

private theorem positiveTime_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < positiveTime a t := by
  by_cases ht : a ≤ t
  · exact add_pos_of_pos_of_nonneg ha
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ht))
  · unfold positiveTime
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge ht)) ha.le), zero_mul, add_zero]
    exact ha

private theorem positiveTime_eq {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 2 * a ≤ t) :
    positiveTime a t = t := by
  rw [positiveTime, Real.smoothTransition.one_of_one_le ((le_div_iff₀ ha).2 (by linarith)),
    one_mul, add_sub_cancel]

private theorem positiveTime_smooth (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (positiveTime a) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

private noncomputable def spatialTrace :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × Plane) ℝ →L[ℝ] ℝ :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × Plane) ℝ
    ![((0 : ℝ), e i), ((0 : ℝ), e i)]

private theorem spatialTrace_eq {f : ℝ × Plane → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × Plane) :
    (Δ fun y => f (p.1, y)) p.2 = spatialTrace (iteratedFDeriv ℝ 2 f p) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let j : Plane →L[ℝ] ℝ × Plane := ContinuousLinearMap.inr ℝ ℝ Plane
  let g : ℝ × Plane → ℝ := fun q => f ((p.1, 0) + q)
  have hc : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  have hd := j.iteratedFDeriv_comp_right hc p.2 (i := 2) (by norm_num)
  have hg : g ∘ j = fun y => f (p.1, y) := by funext y; simp [g, j]
  rw [hg] at hd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  dsimp only
  rw [hd]
  simp only [spatialTrace, sum_apply, ContinuousMultilinearMap.apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hq : (p.1, (0 : Plane)) + j p.2 = p := by simp [j]
  have hD := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 (p.1, (0 : Plane)) (j p.2)
  change iteratedFDeriv ℝ 2 g (j p.2) = iteratedFDeriv ℝ 2 f ((p.1, 0) + j p.2) at hD
  rw [hD, hq]
  apply congrArg (iteratedFDeriv ℝ 2 f p)
  funext k
  fin_cases k <;> rfl

private theorem periodized_heat_time {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {α : ℝ → ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hpos : ∀ t, 0 < α t)
    {q : ℝ} (hd : HasDerivAt α (-1) q) (y : Plane) :
    HasDerivAt (fun q' => periodize l (heatKernel (α q')) y)
      (-(Δ (periodize l (heatKernel (α q)))) y / 2) q := by
  let Q (p : ℝ × Plane) := periodize l (heatKernel (α p.1)) p.2
  let F (z : lattice l) (p : ℝ × Plane) := heatKernel (α p.1) (p.2 - z)
  obtain ⟨hQ, hseries⟩ := flowMild_heat_series hl hlt hα hpos
  change ContDiff ℝ (⊤ : ℕ∞) Q at hQ
  have hF (z : lattice l) : ContDiff ℝ 2 (F z) := by
    have hc : ContDiff ℝ 2 (fun p : ℝ × Plane => α p.1) :=
      (hα.of_le (by simp)).comp contDiff_fst
    have hn : ContDiff ℝ 2 (fun p : ℝ × Plane => ‖p.2 - (z : Plane)‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)
    exact ((hc.const_smul (2 * Real.pi : ℝ)).inv
      (fun p => by positivity [hpos p.1, Real.pi_pos])).mul
      ((hn.neg.div (hc.const_smul (2 : ℝ)) (fun p => by positivity [hpos p.1])).exp)
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × Plane) ℝ
    (fun _ => ((1 : ℝ), (0 : Plane)))
  have ht (f : ℝ × Plane → ℝ) (hf : Differentiable ℝ f) :
      HasDerivAt (fun u => f (u, y)) (A (iteratedFDeriv ℝ 1 f (q, y))) q := by
    have hline : HasDerivAt (fun u : ℝ => (u, y)) ((1 : ℝ), (0 : Plane)) q := by
      simpa only [id_eq] using (hasDerivAt_id q).prodMk (hasDerivAt_const q y)
    rw [show A (iteratedFDeriv ℝ 1 f (q, y)) = fderiv ℝ f (q, y) (1, 0) from by
      change iteratedFDeriv ℝ 1 f (q, y) (fun _ => (1, 0)) = _
      rw [iteratedFDeriv_one_apply]]
    exact (hf (q, y)).hasFDerivAt.comp_hasDerivAt q hline
  have hfEq (z : lattice l) :
      A (iteratedFDeriv ℝ 1 (F z) (q, y)) =
        -(spatialTrace (iteratedFDeriv ℝ 2 (F z) (q, y))) / 2 := by
    have hder := (Contacts.contact_heat_hasDerivAt (hpos q) (y - (z : Plane))).comp q hd
    rw [← spatialTrace_eq (hF z)]
    have hlap := Contacts.contact_laplacian_affine (a := -(z : Plane)) (x := y) 1
      ((Contacts.contact_heat_contDiff (α q)).contDiffAt (x := -(z : Plane) + 1 • y))
    simp only [one_smul, one_pow, one_mul, ← sub_eq_add_neg, add_comm (-(z : Plane)) y] at hlap
    have he : (Δ fun x => F z (q, x)) y = Δ (heatKernel (α q)) (y - z) := by
      simpa only [F, sub_eq_add_neg, add_comm] using hlap
    rw [he]
    have hu := (ht (F z) ((hF z).differentiable (by norm_num))).unique hder
    rw [hu]
    ring
  have h₁ := hseries 1 (q, y)
  have h₂ := hseries 2 (q, y)
  change Summable (fun z => iteratedFDeriv ℝ 1 (F z) (q, y)) ∧
    iteratedFDeriv ℝ 1 Q (q, y) = _ at h₁
  change Summable (fun z => iteratedFDeriv ℝ 2 (F z) (q, y)) ∧
    iteratedFDeriv ℝ 2 Q (q, y) = _ at h₂
  have he : A (iteratedFDeriv ℝ 1 Q (q, y)) =
      -(Δ fun x => Q (q, x)) y / 2 := by
    rw [spatialTrace_eq (hQ.of_le (by simp)) (q, y), h₁.2, h₂.2, A.map_tsum h₁.1, spatialTrace.map_tsum h₂.1]
    simp_rw [hfEq, neg_div, div_eq_mul_inv]
    rw [tsum_neg, tsum_mul_right]
  exact he ▸ ht Q (hQ.differentiable (by simp))

/-- A backward heat test, smoothly extended beyond the slab, with enough
positive heat time at the terminal endpoint for use in the weak identity. -/
public theorem flowMild_heat_test {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    ∃ φ : ℝ × Plane → ℝ, ContDiff ℝ 3 φ ∧ (∀ q, IsPeriodic l fun y => φ (q, y)) ∧
      (∀ q ≤ t, ∀ y, φ (q, y) = periodize l (heatKernel (t + ε - q)) (x - y)) ∧
      ∀ q ≤ t, ∀ y, flowWeakTimeDeriv φ (q, y) + (Δ fun z => φ (q, z)) y / 2 = 0 := by
  let α (q : ℝ) := positiveTime (ε / 4) (t + ε - q)
  have ha : 0 < ε / 4 := by positivity
  have hpos (q : ℝ) : 0 < α q := positiveTime_pos ha _
  have hα : ContDiff ℝ (⊤ : ℕ∞) α :=
    (positiveTime_smooth _).comp (contDiff_const.sub contDiff_id)
  let φ (p : ℝ × Plane) := periodize l (heatKernel (α p.1)) (x - p.2)
  have hs := (flowMild_heat_series hl hlt hα hpos).1
  have hc : ContDiff ℝ (⊤ : ℕ∞) φ := hs.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  have hre (q : ℝ) (hq : q ≤ t) : α q = t + ε - q :=
    positiveTime_eq ha (by linarith)
  refine ⟨φ, hc.of_le (by simp), ?_, fun q hq y => by dsimp only [φ]; rw [hre q hq], ?_⟩
  · intro q z hz y
    have hl' : -z ∈ lattice l := WeightAux.neg_mem_lattice hz
    have he := WeightAux.periodize_add_lattice l (heatKernel (α q)) (x - y) hl'
    change periodize l (heatKernel (α q)) (x - (y + z)) =
      periodize l (heatKernel (α q)) (x - y)
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - y) z]
    exact he
  · intro q hq y
    have he : α =ᶠ[𝓝 q] (fun u => t + ε - u) := by
      have hm : Iio (t + ε / 2) ∈ 𝓝 q := Iio_mem_nhds (by linarith)
      exact (show ∀ᶠ u in 𝓝 q, u ∈ Iio (t + ε / 2) from hm).mono fun u hu =>
        positiveTime_eq ha (by have hu' : u < t + ε / 2 := hu; linarith)
    have hαd : HasDerivAt α (-1) q := by
      apply (((hasDerivAt_id q).const_sub (t + ε)).congr_of_eventuallyEq he)
    have htd := periodized_heat_time hl hlt hα hpos hαd (x - y)
    have hφt := flowWeak_timeDeriv_spec (hc.of_le (by simp)) q y
    have htime := hφt.unique htd
    have hP : ContDiff ℝ 2 (periodize l (heatKernel (α q))) :=
      (hs.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hlap := Contacts.contact_laplacian_affine (a := x) (x := y) (-1) hP.contDiffAt
    have heq : (Δ fun z => φ (q, z)) y = Δ (periodize l (heatKernel (α q))) (x - y) := by
      simpa only [φ, neg_one_smul, ← sub_eq_add_neg, neg_sq, one_pow, one_mul] using hlap
    rw [htime, heq]
    ring

end KPZ.Foundations
