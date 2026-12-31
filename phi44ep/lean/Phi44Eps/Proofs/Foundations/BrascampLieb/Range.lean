module

public import Phi44Eps.Proofs.Foundations.BrascampLieb.Scalar
import Phi44Eps.Proofs.Foundations.BrascampLieb.Liouville
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Density of the scalar generator's range in the mean-zero subspace.
The orthogonal complement consists of square-integrable weakly harmonic functions. -/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ContDiff Topology

namespace Phi44Eps.Proofs.BrascampLieb

open Phi44Eps.Proofs.Reversible.Energy

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem generator_changeCoordinates {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 1 W)
    {u : EuclideanSpace ℝ X → ℝ} (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ X) :
    generator (W ∘ WithLp.ofLp) u x =
      -scalarOperator W (u ∘ WithLp.toLp 2) (WithLp.ofLp x) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)
  let b := EuclideanSpace.basisFun X ℝ
  have he (i : X) : e (b i) = Pi.single i 1 := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hpart {f : (X → ℝ) → ℝ} (hf : Differentiable ℝ f) (i : X) :
      dd (b i) (f ∘ e) = sitePartial i f ∘ e := by
    funext y
    have hderiv : HasFDerivAt (⇑e) e.toContinuousLinearMap y := e.toContinuousLinearMap.hasFDerivAt
    rw [dd, fderiv_comp y (hf (e y)) e.differentiableAt, hderiv.fderiv]
    change fderiv ℝ f (e y) (e (b i)) = sitePartial i f (e y)
    rw [he]
    rfl
  let q := u ∘ e.symm
  have hq : ContDiff ℝ 2 q := hu.comp e.symm.contDiff
  have huq : q ∘ e = u := by
    funext y
    simp [q, Function.comp_def]
  change generator (W ∘ e) u x = -scalarOperator W q (e x)
  rw [generator_eq_sum b _ hu, scalarOperator, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← huq, hpart (hq.differentiable (by norm_num)),
    hpart (hW.differentiable one_ne_zero),
    hpart ((partial_contDiff hq (m := 1) (by norm_num) i).differentiable one_ne_zero)]
  simp only [Function.comp_apply, adjPartial, smul_eq_mul]
  ring

private theorem weakHarmonic_eq_const {W w : (X → ℝ) → ℝ} [IsProbabilityMeasure (gibbsMeasure W)]
    (hW : ContDiff ℝ 2 W) (hw : MemLp w 2 (gibbsMeasure W))
    (h : ∀ q : (X → ℝ) → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      ∫ z, w z * scalarOperator W q z ∂gibbsMeasure W = 0) :
    ∃ k : ℝ, w =ᵐ[gibbsMeasure W] fun _ => k := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : X => ℝ)
  let V := W ∘ e
  let v := w ∘ e
  have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp X
  have hV : ContDiff ℝ 1 V := (hW.of_le (by norm_num)).comp e.contDiff
  have hi {g : (X → ℝ) → ℝ} (hg : Integrable g (gibbsMeasure W)) :
      Integrable (fun x => (g ∘ e) x * Real.exp (-V x)) := by
    have hg' := hg
    rw [gibbsMeasure, integrable_withDensity_iff_integrable_smul' (by have := hW.continuous; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg'
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hg'
    refine ((PiLp.volume_preserving_ofLp X).integrable_comp_of_integrable hg').congr
      (ae_of_all _ fun x => ?_)
    change Real.exp (-W (e x)) * g (e x) = g (e x) * Real.exp (-W (e x))
    exact mul_comm _ _
  have hv : LocallyIntegrable v := by
    refine (locallyIntegrable_mul_continuous (hi (hw.integrable (by norm_num))).locallyIntegrable
      hV.continuous.rexp).congr (ae_of_all _ fun x => ?_)
    change (v x * Real.exp (-V x)) * Real.exp (V x) = v x
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hv₂ : Integrable fun x => v x ^ 2 * Real.exp (-V x) :=
    hi ((memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw)
  obtain ⟨k, hk⟩ := ae_const_of_weak_harmonic hV hv hv₂ fun u hu huc => by
    let q := u ∘ e.symm
    have hq : ContDiff ℝ ∞ q := hu.comp e.symm.contDiff
    have hqc : HasCompactSupport q := huc.comp_homeomorph e.symm.toHomeomorph
    have h0 := h q hq hqc
    rw [integral_gibbsMeasure hW.continuous] at h0
    change (∫ x : EuclideanSpace ℝ X, w (e x) * Real.exp (-W (e x)) *
      generator (W ∘ WithLp.ofLp) u x) = 0
    simp_rw [generator_changeCoordinates (hW.of_le (by norm_num)) (hu.of_le (by simp)),
      mul_neg, integral_neg, neg_eq_zero]
    calc
      _ = ∫ x : EuclideanSpace ℝ X, Real.exp (-W (e x)) *
          (w (e x) * scalarOperator W q (e x)) := by
        exact integral_congr_ae (ae_of_all _ fun x => by
          change w (e x) * Real.exp (-W (e x)) * scalarOperator W q (e x) = _
          ring)
      _ = 0 := (hm.integral_comp'
        (fun z => Real.exp (-W z) * (w z * scalarOperator W q z))).trans h0
  refine ⟨k, (withDensity_absolutelyContinuous volume _).ae_le ?_⟩
  filter_upwards [hm.symm.quasiMeasurePreserving.ae hk] with z hz
  change w (e (e.symm z)) = k at hz
  simpa only [e.apply_symm_apply] using hz

omit [Fintype X] [DecidableEq X] in
theorem l2_inner_eq_integral {μ : Measure (X → ℝ)}
    {u v : Lp ℝ 2 μ} {f g : (X → ℝ) → ℝ}
    (hu : (u : (X → ℝ) → ℝ) =ᵐ[μ] f) (hv : (v : (X → ℝ) → ℝ) =ᵐ[μ] g) :
    inner ℝ u v = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with z hz hz' using by rw [Real.inner_apply, hz, hz', mul_comm]

private theorem partial_add {q r : (X → ℝ) → ℝ}
    (hq : Differentiable ℝ q) (hr : Differentiable ℝ r) (i : X) :
    sitePartial i (q + r) = sitePartial i q + sitePartial i r := by
  funext z
  simp only [sitePartial, fderiv_add (hq z) (hr z), add_apply, Pi.add_apply]

private theorem scalar_add {W q r : (X → ℝ) → ℝ}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    scalarOperator W (q + r) = scalarOperator W q + scalarOperator W r := by
  funext z
  simp only [scalarOperator, Pi.add_apply, ← Finset.sum_add_distrib, adjPartial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partial_add (hq.differentiable (by simp)) (hr.differentiable (by simp)),
    partial_add ((partial_contDiff hq (m := ∞) (by simp) i).differentiable (by simp))
      ((partial_contDiff hr (m := ∞) (by simp) i).differentiable (by simp))]
  simp only [Pi.add_apply]
  ring

private theorem partial_smul (t : ℝ) (q : (X → ℝ) → ℝ) (i : X) :
    sitePartial i (t • q) = t • sitePartial i q := by
  funext z
  simp only [sitePartial, fderiv_const_smul_field, Pi.smul_apply, smul_apply]

private theorem scalar_smul (W q : (X → ℝ) → ℝ) (t : ℝ) :
    scalarOperator W (t • q) = t • scalarOperator W q := by
  funext z
  simp only [scalarOperator, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, adjPartial]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [partial_smul, Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def scalarRange (W : (X → ℝ) → ℝ) [IsFiniteMeasure (gibbsMeasure W)]
    (hW : ContDiff ℝ 2 W) : Submodule ℝ (Lp ℝ 2 (gibbsMeasure W)) where
  carrier := {u | ∃ q, ∃ hq : ContDiff ℝ ∞ q, ∃ hqc : HasCompactSupport q,
    (scalar_memLp hW hq hqc).toLp (scalarOperator W q) = u}
  zero_mem' := by
    have h0 : ContDiff ℝ ∞ (0 : (X → ℝ) → ℝ) := contDiff_const
    refine ⟨0, h0, HasCompactSupport.zero, ?_⟩
    have he : scalarOperator W (0 : (X → ℝ) → ℝ) = 0 := by
      funext z
      have hz (i : X) : sitePartial i (0 : (X → ℝ) → ℝ) = 0 := by
        funext x
        simp [sitePartial]
      simp only [scalarOperator, adjPartial, hz, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero]
    simp only [he, MemLp.toLp_zero]
  add_mem' := by
    rintro u v ⟨q, hq, hqc, rfl⟩ ⟨r, hr, hrc, rfl⟩
    refine ⟨q + r, hq.add hr, hqc.add hrc, ?_⟩
    have h₁ := scalar_memLp hW hq hqc
    have h₂ := scalar_memLp hW hr hrc
    simp only [scalar_add hq hr]
    exact MemLp.toLp_add h₁ h₂
  smul_mem' := by
    rintro t u ⟨q, hq, hqc, rfl⟩
    refine ⟨t • q, hq.const_smul t, hqc.smul_left (f := fun _ => t), ?_⟩
    simp only [scalar_smul]
    exact MemLp.toLp_const_smul t (scalar_memLp hW hq hqc)

theorem scalarRange_approximation {W : (X → ℝ) → ℝ} [IsProbabilityMeasure (gibbsMeasure W)]
    (hW : ContDiff ℝ 2 W) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (gibbsMeasure W))
    (hmean : ∫ z, F z ∂gibbsMeasure W = 0) :
    ∃ (q : ℕ → (X → ℝ) → ℝ) (hq : ∀ n, ContDiff ℝ ∞ (q n))
      (hqc : ∀ n, HasCompactSupport (q n)),
          Tendsto (fun n => (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n)))
        atTop (𝓝 (hF.toLp F)) := by
  let S := scalarRange W hW
  have hm : hF.toLp F ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro w hw
    have hw' : ∀ q : (X → ℝ) → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
        ∫ z, w z * scalarOperator W q z ∂gibbsMeasure W = 0 := by
      intro q hq hqc
      have hqL := scalar_memLp hW hq hqc
      have hs : hqL.toLp _ ∈ S := ⟨q, hq, hqc, rfl⟩
      have horth := (Submodule.mem_orthogonal' S w).mp hw _ hs
      rw [l2_inner_eq_integral (ae_eq_refl (w : (X → ℝ) → ℝ)) hqL.coeFn_toLp] at horth
      exact horth
    obtain ⟨k, hk⟩ := weakHarmonic_eq_const hW (Lp.memLp w) hw'
    rw [l2_inner_eq_integral hk hF.coeFn_toLp, integral_const_mul, hmean, mul_zero]
  have hmem : hF.toLp F ∈ closure (S : Set (Lp ℝ 2 (gibbsMeasure W))) := hm
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hex (n : ℕ) : ∃ q, ∃ hq : ContDiff ℝ ∞ q, ∃ hqc : HasCompactSupport q,
      (scalar_memLp hW hq hqc).toLp (scalarOperator W q) = v n := hv n
  choose q hq hqc he using hex
  exact ⟨q, hq, hqc, hlim.congr fun n => (he n).symm⟩

end Phi44Eps.Proofs.BrascampLieb
