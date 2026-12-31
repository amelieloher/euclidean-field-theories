module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # The static cancellation covariance

Paper lines 7458–7461. The conditional covariance decomposition at the
zero source expresses the static error through the change of covariance
and the covariance of the nonlinear part of the mean with a spin test.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem memLp_spin (ha : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) :
    MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw R h) := by
  rw [← MeanDeriv.map_fst_fieldEtaLaw ha]
  exact (memLp_map_measure_iff (continuous_apply x).aestronglyMeasurable measurable_fst.aemeasurable).2 (MeanDeriv.memLp_fst ha R h x)

private theorem memLp_pairing (ha : M.IsAdmissible) (R : ℝ≥0∞) (h a : M.Fld) :
    MemLp (fun φ : M.Fld => a ⬝ᵥ φ) 2 (M.spinLaw R h) :=
  memLp_finsetSum _ fun x _ => (memLp_spin ha R h x).const_mul (a x)

private theorem cov_pairing (ha : M.IsAdmissible) (R : ℝ≥0∞) (h a : M.Fld) (x : TorusSite M.N) :
    cov[fun φ : M.Fld => φ x, fun φ => a ⬝ᵥ φ; M.spinLaw R h] = (M.covAt R h *ᵥ a) x := by
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw ha R h
  simp only [dotProduct, Matrix.mulVec]
  rw [covariance_fun_sum_right (X := fun y φ => a y * φ y) (fun y => (memLp_spin ha R h y).const_mul (a y)) (memLp_spin ha R h x)]
  exact sum_congr rfl fun y _ => by rw [covariance_const_mul_right, mul_comm]; rfl

private theorem map_fst_pairLaw (ha : M.IsAdmissible) (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) :
    (M.pairLaw s R h).map Prod.fst = M.spinLaw R h := by
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw ha R h
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window s R)
  change (((M.spinLaw R h).prod (centredGaussian (M.window s R))).map _).map Prod.fst = _
  rw [Measure.map_map measurable_fst (by fun_prop)]
  change ((M.spinLaw R h).prod (centredGaussian (M.window s R))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem cov_cross {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} [IsProbabilityMeasure μ] {κ : Kernel E F} [IsMarkovKernel κ]
    {H : E → ℝ} {f : F → ℝ} (hH : MemLp H 2 μ) (hf : MemLp f 2 (κ ∘ₘ μ)) :
    cov[fun p : E × F => H p.1, fun p => f p.2; μ ⊗ₘ κ] =
      cov[H, fun q => ∫ φ, f φ ∂κ q; μ] := by
  have efst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  have esnd : (μ ⊗ₘ κ).map Prod.snd = κ ∘ₘ μ := Measure.snd_compProd μ κ
  have hH' : MemLp H 2 ((μ ⊗ₘ κ).map Prod.fst) := efst.symm ▸ hH
  have hf' : MemLp f 2 ((μ ⊗ₘ κ).map Prod.snd) := esnd.symm ▸ hf
  have h1 : MemLp (fun p : E × F => H p.1) 2 (μ ⊗ₘ κ) :=
    (memLp_map_measure_iff hH'.aestronglyMeasurable measurable_fst.aemeasurable).1 hH'
  have h2 : MemLp (fun p : E × F => f p.2) 2 (μ ⊗ₘ κ) :=
    (memLp_map_measure_iff hf'.aestronglyMeasurable measurable_snd.aemeasurable).1 hf'
  have hfm := ObsResponse.memLp_mean hf
  rw [covariance_eq_sub h1 h2, covariance_eq_sub hH hfm]
  have e1 : ∫ p : E × F, (fun p => H p.1) p ∂(μ ⊗ₘ κ) = ∫ q, H q ∂μ := by
    have e : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
    exact (integral_map measurable_fst.aemeasurable (e.symm ▸ hH.aestronglyMeasurable)).symm.trans (by rw [e])
  have e2 : ∫ p : E × F, f p.2 ∂(μ ⊗ₘ κ) = ∫ q, ∫ φ, f φ ∂κ q ∂μ := by
    rw [Measure.integral_compProd (h2.integrable one_le_two)]
  have e3 : ∫ p : E × F, ((fun p : E × F => H p.1) * (fun p : E × F => f p.2)) p ∂(μ ⊗ₘ κ) =
      ∫ q, (H * fun q => ∫ φ, f φ ∂κ q) q ∂μ := by
    rw [Measure.integral_compProd (h1.integrable_mul h2)]
    exact integral_congr_ae (.of_forall fun q => by simpa only [Pi.mul_apply] using (integral_const_mul (μ := κ q) (H q) f))
  rw [e1, e2, e3]

/-- The covariance of the coarse observation against a linear spin
observable is `D_{s,R} G_R(h)` applied to the test. -/
theorem covariance_obs_spin (ha : M.IsAdmissible) {s R : ℝ} (_hs : 0 < s) (_hsR : s ≤ R)
    (h a : M.Fld) (x : TorusSite M.N) :
    cov[fun p : M.Fld × M.Fld => p.2 x, fun p => a ⬝ᵥ p.1; M.pairLaw s (.ofReal R) h] =
      ((M.window s (.ofReal R) * M.covAt (.ofReal R) h) *ᵥ a) x := by
  let S := M.window s (.ofReal R)
  let μ := M.spinLaw (.ofReal R) h
  let ν := centredGaussian S
  let ψ : M.Fld × M.Fld → M.Fld × M.Fld := fun p => (p.1, h + S *ᵥ p.1 + p.2)
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw ha (.ofReal R) h
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hψ : Measurable ψ := by fun_prop
  have e : M.pairLaw s (.ofReal R) h = (μ.prod ν).map ψ := rfl
  rw [e, covariance_map_fun (X := fun p : M.Fld × M.Fld => p.2 x) (Y := fun p : M.Fld × M.Fld => a ⬝ᵥ p.1) (by fun_prop) (by fun_prop) hψ.aemeasurable]
  change cov[fun p : M.Fld × M.Fld => (h + S *ᵥ p.1 + p.2) x, fun p => a ⬝ᵥ p.1; μ.prod ν] = _
  let A : M.Fld → ℝ := fun φ => (S *ᵥ φ) x
  let f : M.Fld → ℝ := fun φ => a ⬝ᵥ φ
  have hA : MemLp A 2 μ := memLp_finsetSum _ fun y _ => (memLp_spin ha (.ofReal R) h y).const_mul (S x y)
  have hf : MemLp f 2 μ := memLp_pairing ha (.ofReal R) h a
  have hZ : MemLp (fun z : M.Fld => z x) 2 ν := (memLp_pi_iff.1 (IsGaussian.memLp_id ν 2 (by simp))) x
  let A1 : M.Fld × M.Fld → ℝ := fun p => A p.1
  let A2 : M.Fld × M.Fld → ℝ := fun p => p.2 x
  have hlin : (fun p : M.Fld × M.Fld => (h + S *ᵥ p.1 + p.2) x) = fun p => h x + (A1 + A2) p := by
    funext p
    simp only [Pi.add_apply, add_assoc, A, A1, A2]
  rw [hlin, covariance_const_add_left (((hA.comp_fst ν).add (hZ.comp_snd μ)).integrable one_le_two),
    covariance_add_left (hA.comp_fst ν) (hZ.comp_snd μ) (hf.comp_fst ν)]
  have hz : cov[fun p : M.Fld × M.Fld => p.2 x, fun p => f p.1; μ.prod ν] = 0 :=
    (covariance_comm _ _).trans (covariance_fst_snd_prod hf hZ)
  rw [hz, add_zero]
  have hh := covariance_map_fun (μ := μ.prod ν) (Z := Prod.fst) (X := A) (Y := f) (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at hh
  rw [← hh]
  rw [← Matrix.mulVec_mulVec]
  simp only [A, Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_left (fun y => (memLp_spin ha (.ofReal R) h y).const_mul (S x y)) hf]
  simp only [covariance_const_mul_left]
  exact sum_congr rfl fun y _ => by rw [cov_pairing ha]; rfl

/-- The static covariance identity (7461), tested on a fixed spin vector.
The base source is zero, since `G_R` denotes the zero-source covariance. -/
theorem static_covariance_identity (ha : M.IsAdmissible) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    (a : M.Fld) (x : TorusSite M.N) :
    let G := M.cov (.ofReal s)
    let GR := M.cov (.ofReal R)
    let D := M.window s (.ofReal R)
    let μ := M.obsLaw s (.ofReal R) 0
    ((G * (1 + D * GR) - GR) *ᵥ a) x =
      (G *ᵥ a) x - (∫ q, (M.covAt (.ofReal s) q *ᵥ a) x ∂μ) -
      cov[fun q => M.mean (.ofReal s) q x - (G *ᵥ q) x,
        fun q => ∫ φ, a ⬝ᵥ φ ∂M.spinLaw (.ofReal s) q; μ] ∧
      Integrable (fun q => (M.covAt (.ofReal s) q *ᵥ a) x) μ ∧
      MemLp (fun q => M.mean (.ofReal s) q x - (G *ᵥ q) x) 2 μ ∧
      MemLp (fun q => ∫ φ, a ⬝ᵥ φ ∂M.spinLaw (.ofReal s) q) 2 μ ∧
      Var[fun q => ∫ φ, a ⬝ᵥ φ ∂M.spinLaw (.ofReal s) q; μ] ≤ Var[fun φ => a ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] := by
  dsimp only
  let G := M.cov (.ofReal s)
  let GR := M.cov (.ofReal R)
  let D := M.window s (.ofReal R)
  let μ := M.obsLaw s (.ofReal R) 0
  let ν := M.spinLaw (.ofReal R) 0
  let κ := Chain.fieldKernel M.N M.ε M.g M.lam s
  let P := M.pairLaw s (.ofReal R) 0
  let f : M.Fld → ℝ := fun φ => a ⬝ᵥ φ
  let g : M.Fld → ℝ := fun φ => φ x
  let m : M.Fld → ℝ := fun q => M.mean (.ofReal s) q x
  let ma : M.Fld → ℝ := fun q => ∫ φ, f φ ∂M.spinLaw (.ofReal s) q
  let H : M.Fld → ℝ := fun q => (G *ᵥ q) x
  have hμ : IsProbabilityMeasure μ := ObsLaws.isProbabilityMeasure_obsLaw (N := M.N) (ε := M.ε) (lam := M.lam) ha.param.1 s (.ofReal R) 0
  have hν : IsProbabilityMeasure ν := MeanDeriv.isProbabilityMeasure_spinLaw ha (.ofReal R) 0
  have hκ : IsMarkovKernel κ := Chain.isMarkovKernel_fieldKernel (N := M.N) M.ε ha.param.1 M.lam s
  have hswap : P.map Prod.swap = μ ⊗ₘ κ := Chain.pairLaw_swap ha.ε_nonneg ha.ε_le ha.param.1 M.lam ⟨hs, ENNReal.ofReal_le_ofReal hsR⟩ 0
  have hmix : ν = κ ∘ₘ μ := by
    rw [← Measure.snd_compProd, ← hswap, Measure.snd, Measure.map_map measurable_snd measurable_swap]
    exact (map_fst_pairLaw ha s (.ofReal R) 0).symm
  have he (q : M.Fld) : κ q = M.spinLaw (.ofReal s) q := by
    rw [ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs]
    rfl
  have hg : MemLp g 2 (κ ∘ₘ μ) := hmix ▸ memLp_spin ha (.ofReal R) 0 x
  have hf : MemLp f 2 (κ ∘ₘ μ) := hmix ▸ memLp_pairing ha (.ofReal R) 0 a
  have hm : MemLp m 2 μ := by
    simpa only [he, m, g, ObsModel.mean, fieldMean] using ObsResponse.memLp_mean hg
  have hma : MemLp ma 2 μ := by
    simpa only [he, ma] using ObsResponse.memLp_mean hf
  have hobs : MemLp (fun q : M.Fld => q) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2 ?_
    exact ObsEnergy.integrable_norm_pow_torusObsLaw (N := M.N) ha.param.1 M.ε M.lam s (.ofReal R) 0 2
  have hH : MemLp H 2 μ := memLp_finsetSum _ fun y _ => ((memLp_pi_iff.1 hobs) y).const_mul (G x y)
  obtain ⟨hi, hcov⟩ := ObsResponse.total_covariance hg hf
  rw [← hmix] at hcov
  have hcov' : (GR *ᵥ a) x = (∫ q, (M.covAt (.ofReal s) q *ᵥ a) x ∂μ) + cov[m, ma; μ] := by
    have e1 (q : M.Fld) : cov[g, f; κ q] = (M.covAt (.ofReal s) q *ᵥ a) x := by rw [he]; exact cov_pairing ha _ q a x
    rw [show cov[g, f; ν] = (GR *ᵥ a) x from cov_pairing ha _ 0 a x] at hcov
    simp_rw [e1] at hcov
    simpa only [he, m, ma, g, ObsModel.mean, fieldMean] using hcov
  have hcross : cov[H, ma; μ] = cov[fun p : M.Fld × M.Fld => H p.2, fun p => f p.1; P] := by
    have h1 := cov_cross hH hf
    rw [← hswap] at h1
    have e1 := covariance_map_fun (μ := P) (Z := Prod.swap) (X := fun p : M.Fld × M.Fld => H p.1)
      (Y := fun p : M.Fld × M.Fld => f p.2) (by fun_prop) (by fun_prop) measurable_swap.aemeasurable
    rw [e1] at h1
    simpa only [he, ma, Prod.swap] using h1.symm
  have hlin : cov[H, ma; μ] = (G *ᵥ ((D * GR) *ᵥ a)) x := by
    rw [hcross]
    have hp : IsProbabilityMeasure P := ObsLaws.isProbabilityMeasure_pairLaw (N := M.N) (ε := M.ε) (lam := M.lam) ha.param.1 s (.ofReal R) 0
    have hμ' : P.map Prod.snd = μ := rfl
    have hν' : P.map Prod.fst = ν := map_fst_pairLaw ha s (.ofReal R) 0
    have hfp : MemLp (fun p : M.Fld × M.Fld => f p.1) 2 P := by
      have hf' : MemLp f 2 (P.map Prod.fst) := hν'.symm ▸ memLp_pairing ha (.ofReal R) 0 a
      exact (memLp_map_measure_iff hf'.aestronglyMeasurable measurable_fst.aemeasurable).1 hf'
    have hq (y : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => p.2 y) 2 P := by
      have hq' : MemLp (fun q : M.Fld => q y) 2 (P.map Prod.snd) := hμ'.symm ▸ (memLp_pi_iff.1 hobs) y
      exact (memLp_map_measure_iff hq'.aestronglyMeasurable measurable_snd.aemeasurable).1 hq'
    simp only [H, Matrix.mulVec, dotProduct]
    rw [covariance_fun_sum_left (fun y => (hq y).const_mul (G x y)) hfp]
    refine sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left]
    have h := covariance_obs_spin ha hs hsR 0 a y
    rw [show f = (fun φ => a ⬝ᵥ φ) from rfl, h]
    rfl
  have hi' : Integrable (fun q => (M.covAt (.ofReal s) q *ᵥ a) x) μ := hi.congr (.of_forall fun q => by
    change cov[g, f; κ q] = (M.covAt (.ofReal s) q *ᵥ a) x
    rw [he]; exact cov_pairing ha _ q a x)
  have hv : Var[ma; μ] ≤ Var[f; ν] := by
    obtain ⟨hiV, heV⟩ := ObsResponse.total_covariance hf hf
    simp_rw [covariance_self hf.aemeasurable] at heV
    have eV (q : M.Fld) : cov[f, f; κ q] = Var[f; κ q] := covariance_self (by fun_prop)
    have heM : (fun q => ∫ φ, f φ ∂κ q) = ma := by funext q; rw [he]
    rw [← hmix] at heV
    rw [heM, covariance_self hma.aemeasurable] at heV
    have hpos : 0 ≤ ∫ q, cov[f, f; κ q] ∂μ := integral_nonneg fun q => by rw [eV]; exact variance_nonneg _ _
    linarith only [heV, hpos]
  refine ⟨?_, hi', ?_, hma, hv⟩
  · change ((G * (1 + D * GR) - GR) *ᵥ a) x = _
    rw [Matrix.sub_mulVec, Matrix.mul_add, Matrix.mul_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply]
    have eDiff : (fun q => M.mean (.ofReal s) q x - (M.cov (.ofReal s) *ᵥ q) x) = m - H := by
      funext q; simp only [m, H, G, Pi.sub_apply]
    rw [eDiff]
    change _ = (G *ᵥ a) x - (∫ q, (M.covAt (.ofReal s) q *ᵥ a) x ∂μ) - cov[m - H, ma; μ]
    rw [covariance_sub_left hm hH hma, hlin, hcov']
    ring
  · exact (hm.sub hH).ae_eq (.of_forall fun q => by simp only [Pi.sub_apply, m, H, G])

end Phi44Eps.Proofs.Upper
