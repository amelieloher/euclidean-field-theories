module

public import SigmaModel.Proofs.Point.Positive.Harmonic
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Zonal and phase positivity on finite graphs, PointPositive (L7811) -/

public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace SigmaModel.PointPositive

noncomputable section

open Bg DriftTorus

variable {n l : ℕ} {X B : Type} [Fintype X] [DecidableEq X] [Fintype B]

private theorem pinnedTensor_fixed (x y : X) (e : Sph n)
    (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) (h : IsSpinHarmonic P c)
    (W : Config X n → ℝ) (hW : Continuous W)
    (hr : ∀ g q, W (rotConfig g q) = W q) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : g e = (e : Amb n)) :
    let F (q : Config (FreeSites x) n) :=
      W (insertPin x e q) • spinHarmonic P c (insertPin x e q y)
    tensorRot g (∫ q, F q ∂productUnif (FreeSites x) n) =
      ∫ q, F q ∂productUnif (FreeSites x) n := by
  intro F
  let μ := productUnif (FreeSites x) n
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  have hF : Continuous F :=
    (hW.comp (continuous_insertPin x e)).smul
      ((continuous_spinHarmonic P c).comp (continuous_subtype_val.comp
        ((continuous_apply y).comp (continuous_insertPin x e))))
  have hFi := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hge : rotSpin g e = e := Subtype.ext hg
  have hcomm (q : Config (FreeSites x) n) :
      tensorRotCLM g (F q) = F (rotConfig g q) := by
    have hpin := insertPin_rotate x e g q
    rw [hge] at hpin
    change tensorRotCLM g (W (insertPin x e q) • spinHarmonic P c (insertPin x e q y)) =
      W (insertPin x e (rotConfig g q)) • spinHarmonic P c (insertPin x e (rotConfig g q) y)
    rw [hpin, hr, map_smul, tensorRotCLM_apply]
    exact congrArg (W (insertPin x e q) • ·) (Harmonics.harmonic_rotate P c h g _).symm
  have hmp : MeasurePreserving (rotConfig (ι := FreeSites x) g) μ μ :=
    measurePreserving_pi _ _ (fun _ => SphereUniform.proof n g)
  change tensorRotCLM g (∫ q, F q ∂μ) = _
  rw [← (tensorRotCLM g).integral_comp_comm hFi]
  simp_rw [hcomm]
  rw [← integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]

private theorem pinned_zonal_nonneg (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (x y : X)
    (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) (h : IsSpinHarmonic P c)
    (W : Config X n → ℝ) (hW : Continuous W) (hr : ∀ g q, W (rotConfig g q) = W q)
    (hp : 0 ≤ ∫ q : Config (FreeSites x) n, W (insertPin x (axisSpin a) q) *
      (phase a b (insertPin x (axisSpin a) q y) ^ l).re ∂productUnif (FreeSites x) n) :
    0 ≤ ∫ q : Config (FreeSites x) n, W (insertPin x (axisSpin a) q) *
      inner ℝ (spinHarmonic P c (axisSpin a)) (spinHarmonic P c
        (insertPin x (axisSpin a) q y)) ∂productUnif (FreeSites x) n := by
  let e := axisSpin a
  let μ := productUnif (FreeSites x) n
  let F (q : Config (FreeSites x) n) :=
    W (insertPin x e q) • spinHarmonic P c (insertPin x e q y)
  let T := ∫ q, F q ∂μ
  let H := spinHarmonic P c e
  let V := phaseTensor l a b
  let : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  have hF : Continuous F := (hW.comp (continuous_insertPin x e)).smul
    ((continuous_spinHarmonic P c).comp (continuous_subtype_val.comp
      ((continuous_apply y).comp (continuous_insertPin x e))))
  have hi := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hT : IsSymmetricTraceless T := integral_spinHarmonic_mem μ P c h
    (fun q => W (insertPin x e q)) (fun q => (insertPin x e q y : Amb n)) hi
  have hfix (g : Amb n ≃ₗᵢ[ℝ] Amb n) (hg : g e = (e : Amb n)) : tensorRot g T = T :=
    pinnedTensor_fixed x y e P c h W hW hr g hg
  have hz : T = inner ℝ H T • H := HarmonicZonal.proof n l hn P c h e T hT hfix
  have hev : inner ℝ H V = c := by
    rw [show H = spinHarmonic P c (axisSpin a) from rfl, show V = phaseTensor l a b from rfl,
      inner_harmonic_phaseTensor a b hab P c h, phase_axisSpin a b hab, one_pow]
    simp
  have htest : 0 ≤ inner ℝ T V := by
    rw [real_inner_comm]
    change 0 ≤ inner ℝ V (∫ q, F q ∂μ)
    rw [← integral_inner hi]
    have heq (q : Config (FreeSites x) n) : inner ℝ V (F q) =
        c * (W (insertPin x e q) * (phase a b (insertPin x e q y) ^ l).re) := by
      rw [real_inner_comm, show F q = W (insertPin x e q) •
        spinHarmonic P c (insertPin x e q y) from rfl, real_inner_smul_left]
      rw [show V = phaseTensor l a b from rfl, inner_harmonic_phaseTensor a b hab P c h]
      ring
    simp_rw [heq, integral_const_mul]
    exact mul_nonneg h.1.le hp
  have hscale : 0 ≤ inner ℝ H T := by
    have h' : inner ℝ T V = inner ℝ H T * c := by
      conv_lhs => rw [hz, real_inner_smul_left, hev]
    rw [h'] at htest
    exact nonneg_of_mul_nonneg_left htest h.1
  change 0 ≤ ∫ q, W (insertPin x e q) *
    inner ℝ H (spinHarmonic P c (insertPin x e q y)) ∂μ
  have hres (q : Config (FreeSites x) n) : W (insertPin x e q) *
      inner ℝ H (spinHarmonic P c (insertPin x e q y)) = inner ℝ H (F q) :=
    (real_inner_smul_right _ _ _).symm
  simp_rw [hres]
  rw [integral_inner hi H]
  exact hscale

/-- For any finite graph with nonnegative edge couplings, the unnormalized
harmonic correlation is nonnegative. -/
theorem graph_harmonic_nonneg (hn : 2 ≤ n) (x y : X) (l : ℕ)
    (s t : B → X) (c : B → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∫ q : Config X n, Real.exp (interaction s t c q) *
      inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n)) ∂productUnif X n := by
  obtain ⟨P, d, hd⟩ := Harmonics.proof n l hn
  let H := spinHarmonic P d
  let W (q : Config X n) := Real.exp (interaction s t c q)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hW : Continuous W := (continuous_interaction s t c).rexp
  have hr (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config X n) :
      W (rotConfig g q) = W q := by simp [W, interaction, rotConfig, rotSpin, g.inner_map_map]
  simp_rw [← (HarmonicDefs.proof n l P d hd).2]
  change 0 ≤ ∫ q, W q * inner ℝ (H (q x)) (H (q y)) ∂productUnif X n
  have hcont : Continuous (fun q : Config X n => W q * inner ℝ (H (q x)) (H (q y))) :=
    hW.mul (((continuous_spinHarmonic P d).comp
      (continuous_subtype_val.comp (continuous_apply x))).inner
      ((continuous_spinHarmonic P d).comp (continuous_subtype_val.comp (continuous_apply y))))
  rw [integral_pin (by omega : 0 < n) x (axisSpin a) hcont]
  · have hx (q : Config (FreeSites x) n) : insertPin x (axisSpin a) q x = axisSpin a := by
      simp [insertPin]
    simp_rw [hx]
    exact pinned_zonal_nonneg hn a b hab x y P d hd W hW hr
      (pinned_phase_nonneg a b hab x y l s t c hc)
  · intro g q
    change W (rotConfig g q) * inner ℝ (H (g (q x))) (H (g (q y))) = _
    rw [hr, show H (g (q x)) = tensorRot g (H (q x)) from
      Harmonics.harmonic_rotate P d hd g _, show H (g (q y)) = tensorRot g (H (q y)) from
      Harmonics.harmonic_rotate P d hd g _, tensorRot_inner]

end

end SigmaModel.PointPositive
