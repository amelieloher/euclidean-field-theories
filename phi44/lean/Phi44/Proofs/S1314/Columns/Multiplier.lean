module

public import Phi44.Proofs.S1314.Columns.Energy
import Phi44.Proofs.S1314.HRes.Hessian
import Phi44.Proofs.S12.Lift.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Multiplication by a differentiable field observable

The form-domain product rule for the multiplier at paper lines 5172–5176.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Columns

section Bounded

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

public theorem memLp_bounded_mul {b f : X → ℂ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ z, ‖b z‖ ≤ B) (hf : MemLp f 2 μ) : MemLp (fun z => b z * f z) 2 μ :=
  (hf.const_mul (B : ℂ)).of_le (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hB z).trans (le_abs_self B)) (norm_nonneg _))

private def mulLp {b : X → ℂ} {B : ℝ} (hb : Measurable b) (hB : ∀ z, ‖b z‖ ≤ B) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_bounded_mul hb hB (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add f g] with z hz
        rw [hz, Pi.add_apply, mul_add, Pi.add_apply]
      map_smul' := fun c f => by
        change _ = c • _
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c f] with z hz
        simp only [hz, Pi.smul_apply, smul_eq_mul, mul_left_comm (b z)] }
    B fun f => by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_bounded_mul hb hB (Lp.memLp f)).coeFn_toLp] with z hz
      change ‖(memLp_bounded_mul hb hB (Lp.memLp f)).toLp _ z‖ ≤ _
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

private theorem mulLp_apply {b : X → ℂ} {B : ℝ} (hb : Measurable b) (hB : ∀ z, ‖b z‖ ≤ B)
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    mulLp hb hB (hf.toLp f) = (memLp_bounded_mul hb hB hf).toLp _ := by
  change (memLp_bounded_mul hb hB (Lp.memLp (hf.toLp f))).toLp _ = _
  apply MemLp.toLp_congr
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

end Bounded

section Weak

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem weakGrad_bounded_mul {H : (I → ℝ) → ℝ}
    (hH : Continuous H) (hD : HasGibbsDensity H)
    {b f : (I → ℝ) → ℂ} {G : (I → ℝ) → I → ℂ}
    (hb : Differentiable ℝ b) {B C : ℝ} (hB : ∀ z, ‖b z‖ ≤ B)
    (hC : ∀ z i, ‖partialAt b i z‖ ≤ C) (hf : IsWeakGrad (gibbsLaw H) f G) :
    IsWeakGrad (gibbsLaw H) (fun z => b z * f z)
      (fun z i => b z * G z i + partialAt b i z * f z) := by
  let μ := gibbsLaw H
  have hbM := hb.continuous.measurable
  have hdM (i : I) : Measurable (partialAt b i) :=
    measurable_fderiv_apply_const (𝕜 := ℝ) (f := b) (Pi.single i (1 : ℝ))
  let P (f : (I → ℝ) → ℂ) (V : (I → ℝ) → I → ℂ) :=
    IsWeakGrad μ (fun z => b z * f z) (fun z i => b z * V z i + partialAt b i z * f z)
  have hL {w : (I → ℝ) → ℂ} (hw : MemLp w 2 μ) := memLp_bounded_mul hbM hB hw
  have hD' (i : I) {w : (I → ℝ) → ℂ} (hw : MemLp w 2 μ) :=
    memLp_bounded_mul (hdM i) (fun z => hC z i) hw
  have hG {w : (I → ℝ) → ℂ} {V : (I → ℝ) → I → ℂ} (hw : MemLp w 2 μ)
      (hv : ∀ i, MemLp (fun z => V z i) 2 μ) (i : I) :
      MemLp (fun z => b z * V z i + partialAt b i z * w z) 2 μ :=
    (hL (hv i)).add (hD' i hw)
  refine Lift.weakGradDensity hH hD P ?_ ?_ hf
  · intro w hw hc
    let _ := hD.isProbabilityMeasure
    have hwL : MemLp w 2 μ := hw.continuous.memLp_of_hasCompactSupport hc
    have hv (i : I) : MemLp (partialAt w i) 2 μ :=
      (OneForm.smoothPartial hw i).continuous.memLp_of_hasCompactSupport (OneForm.compactPartial hc i)
    have he : classicalGrad (fun z => b z * w z) =
        fun z i => b z * partialAt w i z + partialAt b i z * w z := by
      funext z i
      change fderiv ℝ (b * w) z (Pi.single i 1) = _
      rw [fderiv_mul (hb z) (hw.differentiable (by simp) z), add_apply, smul_apply, smul_apply]
      simp only [partialAt, smul_eq_mul, mul_comm]
    have h := Lift.weakGradOfDifferentiable hH hD (hb.mul (hw.differentiable (by simp))) (hL hwL)
      (fun i => by
        change MemLp (fun z => classicalGrad (fun z => b z * w z) z i) 2 μ
        rw [he]
        exact hG hwL hv i)
    change IsWeakGrad μ (fun z => b z * w z) (classicalGrad (fun z => b z * w z)) at h
    rw [he] at h
    exact h

  · intro a G f V ha hGa hf hV hta htG hP
    have ht {a : ℕ → (I → ℝ) → ℂ} {f : (I → ℝ) → ℂ} (ha : ∀ n, MemLp (a n) 2 μ)
        (hf : MemLp f 2 μ) (ht : Tendsto (fun n => (ha n).toLp _) atTop (𝓝 (hf.toLp _))) :
        Tendsto (fun n => (hL (ha n)).toLp _) atTop (𝓝 ((hL hf).toLp _)) := by
      simpa only [Function.comp_def, mulLp_apply] using
        (mulLp (μ := μ) hbM hB).continuous.continuousAt.tendsto.comp ht
    have ht' (i : I) : Tendsto (fun n => (hD' i (ha n)).toLp _) atTop
        (𝓝 ((hD' i hf).toLp _)) := by
      simpa only [Function.comp_def, mulLp_apply] using
        (mulLp (μ := μ) (hdM i) (fun z => hC z i)).continuous.continuousAt.tendsto.comp hta
    refine Lift.weakGradClosed (a := fun n z => b z * a n z)
      (G := fun n z i => b z * G n z i + partialAt b i z * a n z)
      hH hD hP (hL hf) (hG hf hV) (ht ha hf hta) fun i => ?_
    have he {w : (I → ℝ) → ℂ} {V : (I → ℝ) → I → ℂ}
        (hw : MemLp w 2 μ) (hv : ∀ i, MemLp (fun z => V z i) 2 μ) :
        (hG hw hv i).toLp _ = (hL (hv i)).toLp _ + (hD' i hw).toLp _ :=
      MemLp.toLp_add _ _
    change Tendsto (fun n => (hG (ha n) (hGa n) i).toLp _) atTop
      (𝓝 ((hG hf hV i).toLp _))
    rw [show (fun n => (hG (ha n) (hGa n) i).toLp _) = fun n =>
      (hL (hGa n i)).toLp _ + (hD' i (ha n)).toLp _ from funext fun n => he (ha n) (hGa n)]
    rw [he hf hV]
    exact (ht (fun n => hGa n i) (hV i) (htG i)).add (ht' i)

end Weak

variable {L : ℕ} [NeZero L]

@[expose] public def fieldMul (θ : TorusField L → ℝ) (u : SiteField L) : SiteField L :=
  fun φ x => (θ φ : ℂ) * u φ x

@[expose] public def fieldMulGrad (θ : TorusField L → ℝ) (u : SiteField L) (Gu : SiteGrad L) :
    SiteGrad L :=
  fun x φ y => (θ φ : ℂ) * Gu x φ y + Complex.ofReal (partialAt θ y φ) * u φ x

public theorem domain_fieldMul (mass g : ℝ) (hg : 0 < g) {θ : TorusField L → ℝ}
    (hθ : Differentiable ℝ θ) {a a' : ℝ} (hA : ∀ φ, |θ φ| ≤ a)
    (hA' : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2) (ha' : 0 ≤ a')
    {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    HVecDomain (torusGibbs L mass g) (fieldMul θ u) (fieldMulGrad θ u Gu) := by
  let b (φ : TorusField L) : ℂ := θ φ
  have hb := Complex.ofRealCLM.differentiable.comp hθ
  have hB (φ : TorusField L) : ‖b φ‖ ≤ a := by
    simpa only [b, Complex.norm_real, Real.norm_eq_abs] using hA φ
  have he (φ : TorusField L) (i : TorusSite L) : partialAt b i φ = Complex.ofReal (partialAt θ i φ) :=
    congrArg (fun T : TorusField L →L[ℝ] ℂ => T (Pi.single i 1))
      (Complex.ofRealCLM.hasFDerivAt.comp φ (hθ φ).hasFDerivAt).fderiv
  have hC (φ : TorusField L) (i : TorusSite L) : ‖partialAt b i φ‖ ≤ a' := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) ha', sq_abs]
    exact (Finset.single_le_sum (f := fun x => partialAt θ x φ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hA' φ)
  have hD := (hasGibbsDensity_iff_integrable (gibbsEnergy L mass g)).mpr
    (HRes.hres_integrable_exp mass g hg)
  intro x
  refine ⟨?_, ?_⟩
  · have hh := weakGrad_bounded_mul (HRes.hres_smoothGibbsEnergy mass g).continuous hD
      (b := b) hb hB hC (hu x).1
    change IsWeakGrad (gibbsLaw (gibbsEnergy L mass g)) (fun φ => b φ * u φ x)
      (fun φ y => b φ * Gu x φ y + Complex.ofReal (partialAt θ y φ) * u φ x)
    simpa only [he] using hh
  · have he (φ : TorusField L) : (φ x : ℂ) * fieldMul θ u φ x =
        b φ * ((φ x : ℂ) * u φ x) := mul_left_comm _ _ _
    simp_rw [he]
    exact memLp_bounded_mul hb.continuous.measurable hB (hu x).2

end Phi44.Proofs.Columns
