module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.Columns.Screened
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Analytic.TorusSolutions
import Phi44.Proofs.P1.Linear.Isonormal
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Resolvent sector comparison on a torus

The mean resolvent is a Fourier multiplier by reciprocity and the
sector response bridge. See paper lines 5166–5170.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

private def phase (j x : TorusSite L) : ℂ := Complex.exp (wavePhase j x * Complex.I)

omit [NeZero L] in
private theorem phase_conj (j x : TorusSite L) :
    conj (phase j x) = Complex.exp (-(wavePhase j x * Complex.I)) := by
  rw [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem mean_test {μ : Measure (TorusField L)} [IsFiniteMeasure μ]
    {u : SiteField L} (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) (k : TorusSite L → ℂ) :
    l2InnerField μ (fun _ => k) u = ∑ x, conj (k x) * meanField μ u x := by
  rw [l2InnerField, integral_finsetSum]
  · simp only [integral_const_mul, meanField]
  · exact fun x _ => ((hu x).integrable (by norm_num)).const_mul _

private theorem mean_test_right {μ : Measure (TorusField L)} [IsFiniteMeasure μ]
    {u : SiteField L} (hu : ∀ x, MemLp (fun φ => u φ x) 2 μ) (k : TorusSite L → ℂ) :
    l2InnerField μ u (fun _ => k) = ∑ x, conj (meanField μ u x) * k x := by
  rw [S12Testing.field_symm, mean_test hu, map_sum]
  simp only [map_mul, Complex.conj_conj, mul_comm]

private theorem mean_phase_resolvent (h4 : TorusSectorResponseBridge.Stmt)
    (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    {j : TorusSite L} {A : ℝ} {Z G} {v : SiteField L} {Gv : SiteGrad L}
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G)
    (hv : IsHResolvent (torusGibbs L mass g) mass g R (fun _ => phase j) v Gv)
    (x : TorusSite L) :
    meanField (torusGibbs L mass g) v x = phase j x * ((R ^ 2 * A)⁻¹ : ℝ) := by
  obtain ⟨_, hs, hm⟩ := h4 L mass g hg R hR j A Z G hZ v Gv hv
  rw [meanField, integral_congr_ae (hs x), integral_const_mul]
  let e := DynExist.torusShift L x
  have heq : (e : TorusField L → TorusField L) = fun φ y => φ (y + x) :=
    funext fun _ => funext (DynExist.torusShift_apply L x _)
  have hpres : MeasurePreserving e (torusGibbs L mass g) (torusGibbs L mass g) := by
    rw [heq]
    exact measurePreserving_torusGibbs_shift mass g x
  rw [show (fun ψ => torusShift L x (fun ψ => v ψ 0) ψ) =
    (fun φ => v φ 0) ∘ e from by rw [heq]; rfl]
  simp only [Function.comp_def, MeasurePreserving.integral_comp' hpres (fun φ => v φ 0), hm, phase]

private theorem fourier_resolvent_mean (h2 : HResolventExistsUnique.Stmt)
    (h4 : TorusSectorResponseBridge.Stmt) (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    {j : TorusSite L} {A : ℝ} {Z G} {u : SiteField L} {Gu : SiteGrad L}
    (hZ : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R A Z G)
    (f : TorusSite L → ℂ)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ => f) u Gu) :
    Phi44.torusFourier (meanField (torusGibbs L mass g) u) j =
      ((R ^ 2 * A)⁻¹ : ℝ) * Phi44.torusFourier f j := by
  let μ := torusGibbs L mass g
  let _ : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  obtain ⟨v, Gv, hv⟩ := (h2 L mass g hg R hR (fun _ => phase j) fun _ => memLp_const _).1
  have he := resolvent_pair mass g R hu hv
  rw [mean_test (fun x => (hu.2.2.1 x).1.1), mean_test_right (fun x => (hv.2.2.1 x).1.1)] at he
  simp_rw [mean_phase_resolvent h4 mass g R hg hR hZ hv, map_mul, Complex.conj_ofReal,
    phase_conj, mul_comm (Complex.exp (-(_ * Complex.I))), mul_assoc, ← Finset.mul_sum] at he
  simpa only [Phi44.torusFourier, mul_comm (Complex.exp (-(_ * Complex.I)))] using he

private theorem Fourier_quad (h : TorusSite L → ℂ) (A : TorusSite L → ℝ)
    (R : ℝ) {v : TorusSite L → ℂ}
    (hv : ∀ j, Phi44.torusFourier v j = ((R ^ 2 * A j)⁻¹ : ℝ) * Phi44.torusFourier h j) :
    (∑ x, conj (h x) * v x).re =
      ((L : ℝ) ^ 4)⁻¹ * ∑ j, (R ^ 2 * A j)⁻¹ * ‖Phi44.torusFourier h j‖ ^ 2 := by
  have hinv := (Phi44.Proofs.torusFourier L).2.1 v
  have hp (x : TorusSite L) : v x = ((L : ℂ) ^ 4)⁻¹ *
      ∑ j, Phi44.torusFourier v j * phase j x := hinv x
  have hsum (j : TorusSite L) : ∑ x, conj (h x) * phase j x = conj (Phi44.torusFourier h j) := by
    simp only [Phi44.torusFourier, map_sum, map_mul, ← phase_conj, Complex.conj_conj]
  have hEq : ∑ x, conj (h x) * v x = ((L : ℂ) ^ 4)⁻¹ *
      ∑ j, Phi44.torusFourier v j * conj (Phi44.torusFourier h j) := by
    simp_rw [hp, mul_left_comm (conj (h _)), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum, mul_left_comm (conj (h _))]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum]
  rw [hEq]
  simp_rw [hv, mul_assoc, Complex.mul_conj']
  have he : ((L : ℂ) ^ 4)⁻¹ = ((((L : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, ← Complex.ofReal_pow]

/-- Comparison of the mean form of the resolvent with its zero-mode response. -/
public theorem corrector_sector_bound (h2 : HResolventExistsUnique.Stmt)
    (h4 : TorusSectorResponseBridge.Stmt) (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    (A : TorusSite L → ℝ) (hA : ∀ j, 0 < A j) (hAmin : ∀ j, A 0 ≤ A j)
    (hresp : ∀ j, ∃ Z G, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R (A j) Z G)
    (h : TorusSite L → ℝ) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => (h x : ℂ)) u Gu) :
    (l2InnerField (torusGibbs L mass g) u (fun _ x => (h x : ℂ))).re ≤
      (R ^ 2 * A 0)⁻¹ * normSqSites h := by
  let μ := torusGibbs L mass g
  let _ : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  let f (x : TorusSite L) : ℂ := h x
  have hf (j : TorusSite L) : Phi44.torusFourier (meanField μ u) j =
      ((R ^ 2 * A j)⁻¹ : ℝ) * Phi44.torusFourier f j := by
    obtain ⟨Z, G, hZ⟩ := hresp j
    exact fourier_resolvent_mean h2 h4 mass g R hg hR hZ f hu
  rw [S12Testing.field_symm, Complex.conj_re, mean_test (fun x => (hu.2.2.1 x).1.1),
    Fourier_quad f A R hf]
  have hparse := (Phi44.Proofs.torusFourier L).2.2.1 f
  have hn : normSqSites h = ∑ x, ‖f x‖ ^ 2 := by
    simp only [normSqSites, f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn, hparse]
  have hc (j : TorusSite L) : (R ^ 2 * A j)⁻¹ ≤ (R ^ 2 * A 0)⁻¹ := by
    exact inv_anti₀ (mul_pos (sq_pos_of_pos hR) (hA 0))
      (mul_le_mul_of_nonneg_left (hAmin j) (sq_nonneg _))
  rw [mul_left_comm ((R ^ 2 * A 0)⁻¹), Finset.mul_sum (a := (R ^ 2 * A 0)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) (by positivity)

private theorem exists_gibbs_torus_solution (h6 : TorusLangevinExists.Stmt)
    (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L), IsTorusLangevinSolution L mass g (torusGibbs L mass g) ξ φ P := by
  let μ := torusGibbs L mass g
  let _ : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp ℝ 2 (torusNoiseIntensity L)) := by
    let _ : MeasurableSpace.CountablyGenerated (TorusSite L) := inferInstance
    let _ : SigmaFinite (Measure.count : Measure (TorusSite L)) := inferInstance
    unfold torusNoiseIntensity
    infer_instance
  obtain ⟨Ω, mΩ, P, A, hP, hA⟩ := Linear.exists_isonormal (Lp ℝ 2 (torusNoiseIntensity L))
  let η := Linear.noiseFromIsonormal A
  have hη := Linear.isWhiteNoise_noiseFromIsonormal A hA
  let ξ (f : ℝ × TorusSite L → ℝ) (ω : Ω × TorusField L) := η f ω.1
  have hf := measurePreserving_fst (μ := P) (ν := μ)
  have he : IsWhiteNoise (torusNoiseIntensity L) ξ (P.prod μ) := by
    constructor
    · intro f h
      exact ((hη.hasLaw f h).comp hf.hasLaw)
    · intro a f k hf' hk
      exact hf.quasiMeasurePreserving.ae_eq_comp (hη.linear a f k hf' hk)
  have hindep : IndepFun Prod.snd (noiseLpCoordinates (torusNoiseIntensity L) ξ) (P.prod μ) :=
    (indepFun_prod (X := noiseLpCoordinates (torusNoiseIntensity L) η) (Y := id)
      (Linear.measurable_noiseFromIsonormal A) measurable_id).symm
  obtain ⟨φ, _, hφ⟩ := h6 L mass g hg _ (P.prod μ) ξ Prod.snd μ he
    (measurePreserving_snd (μ := P) (ν := μ)).hasLaw hindep
  exact ⟨Ω × TorusField L, inferInstance, P.prod μ, inferInstance, ξ, φ, hφ⟩

/-- At each positive length, choose response numbers with the positivity
and momentum comparison of Lemma 13.3. -/
public theorem corrector_response_numbers (h5 : KernelTorus.Stmt) (h6 : TorusLangevinExists.Stmt)
    (L : ℕ) [NeZero L] (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R) :
    ∃ A : TorusSite L → ℝ, (∀ j, 0 < A j) ∧ (∀ j, A 0 ≤ A j) ∧
      ∀ j, ∃ Z G, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R (A j) Z G := by
  obtain ⟨Ω, mΩ, P, hP, ξ, φ, hφ⟩ := exists_gibbs_torus_solution h6 L mass g hg
  have hk := (h5 L mass g hg Ω P ξ φ hφ).2.2.2.2.2 R hR
  refine ⟨fun j => (torusDynSymbol φ P R j).re, fun j => ?_,
    fun j => (hk j).2.2.2.2.2.1, fun j => (hk j).2.2.2.2.2.2.2⟩
  exact (inv_pos.mpr (sq_pos_of_pos hR)).trans_le (hk j).2.2.2.1

end Phi44.Proofs.Columns
