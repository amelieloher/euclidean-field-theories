module

public import SigmaModel.Statements.Bg.Paths.Isonormal
import SigmaModel.Proofs.Bg.Paths.Noise.GaussianIsometry
import SigmaModel.Proofs.Bg.Paths.Noise.NoiseOfCharFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Isonormal (L496–L504, L8148–L8153)
-/

public section

open MeasureTheory ProbabilityTheory Filter

namespace SigmaModel.Bg

private abbrev Profile := ℝ × Amb 2 → ℝ
private noncomputable abbrev ScalarL2 := Lp ℝ 2 (volume : Measure (ℝ × Amb 2))
private noncomputable abbrev VectorL2 (n : ℕ) := Lp (Amb n) 2 (volume : Measure (ℝ × Amb 2))

private noncomputable def liftProfile {n : ℕ} (a : ScalarL2) (v : Amb n) : VectorL2 n :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLpL 2 volume a

private theorem liftProfile_ae {n : ℕ} (a : ScalarL2) (v : Amb n) :
    ⇑(liftProfile a v) =ᵐ[volume] fun z => a z • v :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLpL a

private theorem liftProfile_coordinates {n : ℕ} (a : ScalarL2) (v : Amb n) :
    (∑ i : Fin n, v i • liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      liftProfile a v := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i : Fin n => v i • liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i)),
    ae_all_iff.mpr (fun i : Fin n =>
      (Lp.coeFn_smul (v i) (liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i))).trans
        ((liftProfile_ae a (EuclideanSpace.basisFun (Fin n) ℝ i)).const_smul (v i))),
    liftProfile_ae a v] with z hz hi hv
  rw [hz, hv, Finset.sum_apply]
  simp only [hi, Pi.smul_apply, ← smul_comm (a z), ← Finset.smul_sum]
  congr 1
  simpa only [EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

private theorem liftProfile_inner {n : ℕ} {a b : Profile}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) (v w : Amb n) :
    inner ℝ (liftProfile (ha.toLp a) v) (liftProfile (hb.toLp b) w) =
      inner ℝ v w * ∫ z, a z * b z := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [liftProfile_ae (ha.toLp a) v, liftProfile_ae (hb.toLp b) w,
    ha.coeFn_toLp, hb.coeFn_toLp] with z hz hw hza hzb
  rw [hz, hw, hza, hzb, real_inner_smul_left, real_inner_smul_right]
  ring


section Construction

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

private noncomputable def sample (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P) (a : ScalarL2) (o : Ω) : Amb n :=
  WithLp.toLp 2 fun i =>
    let f : Lp ℝ 2 P := U (liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i))
    (Lp.aestronglyMeasurable f).aemeasurable.mk f o

private theorem measurable_sample
    (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P) (a : ScalarL2) : Measurable (sample U a) :=
  (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
    (Measurable.of_eval fun i => (Lp.aestronglyMeasurable
      (U (liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i)))).aemeasurable.measurable_mk)

private theorem eval_sum {ι : Type*} [Fintype ι] (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i, f i) =ᵐ[P] fun o => ∑ i, f i o :=
  (Lp.coeFn_finsetSum Finset.univ f).trans
    (ae_of_all _ fun _ => Finset.sum_apply _ _ _)

private theorem inner_sample_ae
    (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P) (a : ScalarL2) (v : Amb n) :
    (fun o => inner ℝ v (sample U a o)) =ᵐ[P] ⇑(U (liftProfile a v)) := by
  classical
  let f (i : Fin n) := U (liftProfile a (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hsum : U (liftProfile a v) = ∑ i, v i • f i := by
    rw [← liftProfile_coordinates a v, map_sum]
    simp only [map_smul, f]
  rw [hsum]
  have hc : ∀ᵐ o ∂P, ∀ i : Fin n, sample U a o i = f i o :=
    ae_all_iff.mpr fun i => (Lp.aestronglyMeasurable (f i)).aemeasurable.ae_eq_mk.symm
  filter_upwards [hc, eval_sum (fun i : Fin n => v i • f i),
    ae_all_iff.mpr (fun i : Fin n => Lp.coeFn_smul (v i) (f i))] with o hcoord hsum hs
  rw [hsum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i]
  change sample U a o i * star (v i) = v i * f i o
  rw [hcoord i, star_trivial, mul_comm]

private theorem sum_inner_sample_ae
    (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (a : Fin m → ScalarL2) (ξ : Fin m → Amb n) :
    (fun o => ∑ j, inner ℝ (ξ j) (sample U (a j) o)) =ᵐ[P]
      ⇑(U (∑ j, liftProfile (a j) (ξ j))) := by
  rw [map_sum]
  filter_upwards [ae_all_iff.mpr (fun j => inner_sample_ae U (a j) (ξ j)),
    eval_sum (fun j => U (liftProfile (a j) (ξ j)))] with o hj hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ => hj j

private theorem gaussian_characteristic
    (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hG : IsGaussianProcess (fun (h : VectorL2 n) (o : Ω) => U h o) P)
    (hmean : ∀ h, ∫ o, U h o ∂P = 0)
    (hcov : ∀ h k, ∫ o, U h o * U k o ∂P = inner ℝ h k)
    (h : VectorL2 n) :
    (∫ o, Complex.exp (Complex.I * (U h o : ℂ)) ∂P) =
      Complex.exp ((-(1 / 2) * inner ℝ h h : ℝ) : ℂ) := by
  have hmeas := (Lp.aestronglyMeasurable (U h)).aemeasurable
  have hv : Var[⇑(U h); P] = inner ℝ h h := by
    rw [variance_of_integral_eq_zero hmeas (hmean h), ← hcov h h]
    simp only [pow_two]
  have hchar := (hG.hasGaussianLaw_eval h).charFun_map_eq (1 : ℝ)
  rw [charFun_apply_real, integral_map hmeas (by fun_prop)] at hchar
  have hi : ∀ x : ℝ, inner ℝ 1 x = x := by
    intro x
    simp [RCLike.inner_apply]
  simp only [Complex.ofReal_one, one_mul, hi, hmean,
    Complex.ofReal_zero, zero_mul, zero_sub, hv] at hchar
  rw [← show (∫ o, Complex.exp (Complex.I * (U h o : ℂ)) ∂P) =
      ∫ o, Complex.exp ((U h o : ℂ) * Complex.I) ∂P by
    simp only [mul_comm Complex.I]] at hchar
  rw [hchar]
  congr 1
  push_cast
  ring


/-- Choose measurable representatives on square-integrable profiles. -/
private noncomputable def profileSample (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P)
    (a : Profile) : Ω → Amb n := by
  classical
  exact if ha : MemLp a 2 volume then sample U (ha.toLp a) else 0

private theorem measurable_profileSample (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P)
    (a : Profile) (ha : MemLp a 2 volume) : Measurable (profileSample U a) := by
  classical
  simpa only [profileSample, dite_eq_left ha] using measurable_sample U (ha.toLp a)

private theorem profile_characteristic
    (U : VectorL2 n →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hG : IsGaussianProcess (fun h o => U h o) P)
    (hmean : ∀ h, ∫ o, U h o ∂P = 0)
    (hcov : ∀ h k, ∫ o, U h o * U k o ∂P = inner ℝ h k)
    {m : ℕ} (a : Fin m → Profile) (ξ : Fin m → Amb n)
    (ha : ∀ j, MemLp (a j) 2 volume) :
    (∫ o, Complex.exp (Complex.I *
      ((∑ j, inner ℝ (ξ j) (profileSample U (a j) o) : ℝ) : ℂ)) ∂P) =
      Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
        inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ) := by
  classical
  let h j := liftProfile ((ha j).toLp (a j)) (ξ j)
  have hs := sum_inner_sample_ae U (fun j => (ha j).toLp (a j)) ξ
  calc
    _ = ∫ o, Complex.exp (Complex.I * (U (∑ j, h j) o : ℂ)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hs] with o ho
      simp only [profileSample, dite_eq_left (ha _)]
      rw [ho]
    _ = _ := by
      rw [gaussian_characteristic U hG hmean hcov, sum_inner]
      simp only [inner_sum, h, liftProfile_inner]

end Construction


theorem Isonormal.proof : Isonormal.Stmt := by
  intro n hn
  obtain ⟨Ω, mΩ, P, U, hP, hG, hmean, hcov⟩ :=
    GaussianIsometry.proof (VectorL2 n)
  let R := (sphUnif n).prod P
  let E (o : Sph n × Ω) : Amb n := o.1.val
  let W (a : Profile) (o : Sph n × Ω) := profileSample U a o.2
  have hSphere := isProbabilityMeasure_sphUnif hn
  have hR : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure ((sphUnif n).prod P))
  have hE : Measurable E := measurable_subtype_coe.comp measurable_fst
  have hW : ∀ a : Profile, MemLp a 2 volume → Measurable (W a) :=
    fun a ha => (measurable_profileSample U a ha).comp measurable_snd
  have hmap : R.map E = (sphUnif n).map Subtype.val := by
    change R.map (Subtype.val ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_subtype_coe measurable_fst, measurePreserving_fst.map_eq]
  have hCF (m : ℕ) (a : Fin m → Profile) (ξ : Fin m → Amb n) (φ : Amb n → ℂ)
      (ha : ∀ j, MemLp (a j) 2 volume) (hφ : Measurable φ)
      (_ : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) :
      (∫ o, φ (E o) * Complex.exp (Complex.I *
        ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂R) =
        (∫ o, φ (E o) ∂R) *
        Complex.exp ((-(1 / 2) * ∑ j, ∑ k,
          inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ) := by
    have hφE : (∫ o, φ (E o) ∂R) = ∫ e : Sph n, φ e.val ∂sphUnif n := by
      rw [← integral_map hE.aemeasurable hφ.aestronglyMeasurable, hmap,
        integral_map measurable_subtype_coe.aemeasurable hφ.aestronglyMeasurable]
    calc
      _ = (∫ e : Sph n, φ e.val ∂sphUnif n) *
          ∫ o, Complex.exp (Complex.I *
            ((∑ j, inner ℝ (ξ j) (profileSample U (a j) o) : ℝ) : ℂ)) ∂P :=
        integral_prod_mul _ _
      _ = _ := by rw [profile_characteristic U hG hmean hcov a ξ ha, hφE]
  obtain ⟨hGauss, hIndep, hMoments, hCov, _, _⟩ :=
    NoiseOfCharFun.proof R n E W hE hW hCF
  refine ⟨Sph n × Ω, inferInstance, R, E, W, hR, hE, hmap, ?_⟩
  intro Test
  exact ⟨fun a ha => ⟨hW a ha, hMoments ⟨a, ha⟩⟩, hGauss, hIndep, hCov, hCF⟩

end SigmaModel.Bg
