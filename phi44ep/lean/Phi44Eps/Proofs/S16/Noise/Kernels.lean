module

public import Phi44Eps.Statements.S16.Facts
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Tower

/-!
# The kernels of the observations

Paper `paper/phi44eps.tex`, lines 5992–5997. The laws of `h_s` under `E_{t,k}` form a Markov kernel `obsKernel M s t`. The law of `h_s` under `E_{R,h}` is the mixture of these laws over `h_t` (`obsLaw_eq_comp`), and by
e.obs.backward the pair `(h_t,h_s)` is `(h + D_{t,R}D_{s,R}⁻¹(h_s-h) + ζ_{t|s}, h_s)` with an independent Gaussian noise (`compProd_backward`). So the mean of `⟨Bζ_{t|s}, b(h_s)⟩²` with a weight that depends on `h_s`
is a quadratic form of `b(h_s)` (`lintegral_noise`): this replaces Bessel's inequality in the proof of Lemma 16.6 (lines 6426 and 6432).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NoiseLayer

/-- The kernel `k ↦` law of `h_s` under `E_{t,k}`. -/
noncomputable def obsKernel (M : ObsModel) (s t : ℝ) : Kernel M.Fld M.Fld :=
  open Classical in if h : Measurable fun k => M.obsLaw s (.ofReal t) k then ⟨fun k => M.obsLaw s (.ofReal t) k, h⟩ else 0

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

theorem obsKernel_apply (hM : M.IsAdmissible) (s : ℝ) {t : ℝ} (ht : 0 < t) (k : M.Fld) : obsKernel M s t k = M.obsLaw s (.ofReal t) k := by
  have h1 : Measurable fun k => M.obsLaw s (.ofReal t) k := (Measure.measurable_map _ measurable_snd).comp (ObsLaws.measurable_pairLaw (N := M.N) (ε := M.ε) (lam := M.lam) hM.param.1 s ht)
  rw [obsKernel, dite_eq_left h1]
  rfl

theorem isProbabilityMeasure_obsLaw (hM : M.IsAdmissible) (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.obsLaw s R h) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 s R h

theorem isMarkovKernel_obsKernel (hM : M.IsAdmissible) (s : ℝ) {t : ℝ} (ht : 0 < t) : IsMarkovKernel (obsKernel M s t) :=
  ⟨fun k => by
    rw [obsKernel_apply hM s ht]
    exact isProbabilityMeasure_obsLaw hM s _ k⟩

/-- **The tower formula for the observations** (line 5992). -/
theorem obsLaw_eq_comp (hM : M.IsAdmissible) (hb : IsChainBase R h) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htR : .ofReal t ≤ R) : M.obsLaw s R h = obsKernel M s t ∘ₘ M.obsLaw t R h := by
  have ht := hs.trans_le hst
  obtain ⟨κ, hκ, e⟩ := ObsLaws.exists_pairKernel (N := M.N) (ε := M.ε) (lam := M.lam) hM.param.1 s ht
  have h1 := ((observationTower M hM R h hb s hs ((ENNReal.ofReal_le_ofReal hst).trans htR)).2.2.2.1 t hst htR).2
  have h2 : (fun k => M.pairLaw s (.ofReal t) k) = κ := (funext e).symm
  rw [h2] at h1
  have h3 : obsKernel M s t = κ.map Prod.snd := Kernel.ext fun k => by
    rw [obsKernel_apply hM s ht, Kernel.map_apply _ measurable_snd, e]
    rfl
  change (M.pairLaw s R h).map Prod.snd = _
  rw [h1, h3]
  exact Measure.map_comp _ _ measurable_snd

/-- The noise `ζ_{t|s} = h_t - h - D_{t,R}D_{s,R}⁻¹(h_s - h)` (e.obs.backward, line 5994), as a function of `h_t = k` and `h_s = q`. -/
@[expose] noncomputable def noiseAt (M : ObsModel) (s t : ℝ) (R : ℝ≥0∞) (h k q : M.Fld) : M.Fld := k - h - (M.window t R * (M.window s R)⁻¹) *ᵥ (q - h)

/-- The covariance of `ζ_{t|s}`. -/
@[expose] noncomputable def backCov (M : ObsModel) (s t : ℝ) (R : ℝ≥0∞) : M.Mat := M.window t R * (1 - M.window t R * (M.window s R)⁻¹)

theorem backCov_posSemidef (hM : M.IsAdmissible) (hb : IsChainBase R h) {s t : ℝ} (hs : 0 < s) (hst : s < t) (htR : .ofReal t ≤ R) : (backCov M s t R).PosSemidef :=
  ((backwardObservation M hM R h hb).1 s t hs hst htR).2.1

/-- **The pair `(h_t,h_s)` as the image of `h_s` and an independent noise** (e.obs.backward, line 5994). -/
theorem compProd_backward (hM : M.IsAdmissible) (hb : IsChainBase R h) {s t : ℝ} (hs : 0 < s) (hst : s < t) (htR : .ofReal t ≤ R) :
    M.obsLaw t R h ⊗ₘ obsKernel M s t = ((M.obsLaw s R h).prod (centredGaussian (backCov M s t R))).map fun p => (h + (M.window t R * (M.window s R)⁻¹) *ᵥ (p.1 - h) + p.2, p.1) := by
  have ht := hs.trans hst
  have hP := isProbabilityMeasure_obsLaw hM t R h
  have hK := isMarkovKernel_obsKernel hM s ht
  have hP' : IsProbabilityMeasure (M.pairLaw s R h) := ObsLaws.isProbabilityMeasure_pairLaw hM.param.1 s R h
  have key := ((backwardObservation M hM R h hb).1 s t hs hst htR).2.2
  have hm : Measurable fun k : M.Fld => (M.pairLaw s (.ofReal t) k).map fun q => (k, q) := ObsLaws.measurable_pairLaw_mk hM.param.1 s ht
  let π : M.Fld × (M.Fld × M.Fld) → M.Fld × M.Fld := fun p => (p.1, p.2.2)
  have hπ : Measurable π := by fun_prop
  have e1 : M.obsLaw t R h ⊗ₘ obsKernel M s t = ((M.obsLaw t R h).bind fun k => (M.pairLaw s (.ofReal t) k).map fun q => (k, q)).map π := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, lintegral_map hf hπ, Measure.lintegral_bind (f := fun p => f (π p)) hm.aemeasurable (hf.comp hπ).aemeasurable]
    refine lintegral_congr fun k => ?_
    have hk : Measurable fun q : M.Fld × M.Fld => (k, q) := by fun_prop
    rw [lintegral_map (f := fun p => f (π p)) (hf.comp hπ) hk, obsKernel_apply hM s ht]
    change ∫⁻ η, f (k, η) ∂(M.pairLaw s (.ofReal t) k).map Prod.snd = _
    rw [lintegral_map (f := fun η => f (k, η)) (hf.comp (measurable_const.prodMk measurable_id)) measurable_snd]
  rw [e1, key, Measure.map_map hπ (by fun_prop)]
  have e2 : M.obsLaw s R h = (M.pairLaw s R h).map Prod.snd := rfl
  have e3 : ((M.pairLaw s R h).map Prod.snd).prod (centredGaussian (backCov M s t R)) = ((M.pairLaw s R h).prod (centredGaussian (backCov M s t R))).map (Prod.map Prod.snd id) := by
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
  rw [e2, e3, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- `E[⟨a,ζ⟩²] = ⟨a, S a⟩` (the private lemma of `S16/Identity/Noise`). -/
private theorem integral_dotProduct_sq {X : Type} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (a : X → ℝ) : ∫ z, (a ⬝ᵥ z) ^ 2 ∂centredGaussian S = a ⬝ᵥ (S *ᵥ a) := by
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, a x • ContinuousLinearMap.proj x
  have hL : (L : (X → ℝ) → ℝ) = fun z => a ⬝ᵥ z := by
    funext z
    simp [L, dotProduct]
  have hd (z : X → ℝ) : (S *ᵥ a) ⬝ᵥ spinGradient (fun z => a ⬝ᵥ z) z = a ⬝ᵥ (S *ᵥ a) := by
    rw [GaussianParts.dotProduct_spinGradient, ← hL, L.fderiv, hL]
  have h := (gaussianByParts X S a (fun z => a ⬝ᵥ z) hS (hL ▸ L.contDiff) (GaussianParts.memLp_dotProduct S a) (by simp only [hd]; exact memLp_const _)).2
  simp only [hd, integral_const, probReal_univ, one_smul] at h
  simpa only [sq] using h

theorem measurable_noiseAt (M : ObsModel) (s t : ℝ) (R : ℝ≥0∞) (h : M.Fld) : Measurable fun p : M.Fld × M.Fld => noiseAt M s t R h p.1 p.2 := by
  unfold noiseAt
  fun_prop

theorem measurable_dotProduct_pair {E : Type*} [MeasurableSpace E] {X : Type*} [Fintype X] {f g : E → X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun p => f p ⬝ᵥ g p :=
  Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp hf).mul ((measurable_pi_apply x).comp hg)

/-- **The second moment of the noise with a weight and a vector that depend on the finer observation.** -/
theorem lintegral_noise (hM : M.IsAdmissible) (hb : IsChainBase R h) {s t : ℝ} (hs : 0 < s) (hst : s < t) (htR : .ofReal t ≤ R) (B : M.Mat) {b : M.Fld → M.Fld} (hbm : Measurable b) {u : M.Fld → ℝ}
    (hu : Measurable u) (hu0 : ∀ q, 0 ≤ u q) :
    ∫⁻ k, ∫⁻ q, .ofReal (u q * ((B *ᵥ noiseAt M s t R h k q) ⬝ᵥ b q) ^ 2) ∂obsKernel M s t k ∂M.obsLaw t R h =
      ∫⁻ q, .ofReal (u q * (b q ⬝ᵥ ((B * backCov M s t R * Bᵀ) *ᵥ b q))) ∂M.obsLaw s R h := by
  have ht := hs.trans hst
  have hP := isProbabilityMeasure_obsLaw hM t R h
  have hP' := isProbabilityMeasure_obsLaw hM s R h
  have hK := isMarkovKernel_obsKernel hM s ht
  have hC := backCov_posSemidef hM hb hs hst htR
  have hF : Measurable fun p : M.Fld × M.Fld => ENNReal.ofReal (u p.2 * ((B *ᵥ noiseAt M s t R h p.1 p.2) ⬝ᵥ b p.2) ^ 2) :=
    ((hu.comp measurable_snd).mul ((measurable_dotProduct_pair ((GaussianParts.measurable_mulVec B).comp (measurable_noiseAt M s t R h)) (hbm.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  have hΨ : Measurable fun p : M.Fld × M.Fld => (h + (M.window t R * (M.window s R)⁻¹) *ᵥ (p.1 - h) + p.2, p.1) := by fun_prop
  have h1 := Measure.lintegral_compProd (μ := M.obsLaw t R h) (κ := obsKernel M s t) hF
  rw [← h1, compProd_backward hM hb hs hst htR, lintegral_map hF hΨ]
  refine (lintegral_prod _ (hF.comp hΨ).aemeasurable).trans (lintegral_congr fun q => ?_)
  have e (z : M.Fld) : (B *ᵥ noiseAt M s t R h (h + (M.window t R * (M.window s R)⁻¹) *ᵥ (q - h) + z) q) ⬝ᵥ b q = (Bᵀ *ᵥ b q) ⬝ᵥ z := by
    have h2 : noiseAt M s t R h (h + (M.window t R * (M.window s R)⁻¹) *ᵥ (q - h) + z) q = z := by
      unfold noiseAt
      abel
    rw [h2, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [Function.comp_apply, e]
  have e2 : (Bᵀ *ᵥ b q) ⬝ᵥ (backCov M s t R *ᵥ (Bᵀ *ᵥ b q)) = b q ⬝ᵥ ((B * backCov M s t R * Bᵀ) *ᵥ b q) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (b q) B, ← Matrix.mulVec_transpose]
  rw [← ofReal_integral_eq_lintegral_ofReal ((GaussianParts.memLp_dotProduct _ _).integrable_sq.const_mul _) (.of_forall fun z => mul_nonneg (hu0 q) (sq_nonneg _)), integral_const_mul,
    integral_dotProduct_sq hC, e2]

end Phi44Eps.Proofs.NoiseLayer
