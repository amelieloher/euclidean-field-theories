module

public import SigmaModel.Proofs.Spin.Harmonic.Taylor
public import SigmaModel.Proofs.Spin.Harmonic.Chart
public import SigmaModel.Proofs.Spin.Harmonic.Coordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# SpinHarmonicExpansion

The harmonic expansion in L3472–L3475, in the graph chart of L3293–L3295.
The remainder uses the fifth derivative of the charted harmonic and a
separate bound for the derivative of the clipped coordinate map.
-/

public section

noncomputable section

namespace SigmaModel

open Set Metric Filter
open scoped RealInnerProductSpace Topology

namespace SpinHarmonic

private theorem graph_mem {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e) (hv : ‖v‖ ≤ 1) :
    Bg.spinGraphChart e v ∈ sphere (0 : Amb n) 1 := by
  have he : inner ℝ (e : Amb n) (v : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hs : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Bg.spinGraphChart, norm_add_sq_real]
  have hvnorm : ‖(v : Amb n)‖ = ‖v‖ := rfl
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show ‖(e : Amb n)‖ = 1 by simp, mul_one, real_inner_smul_left, he,
    mul_zero, add_zero, hvnorm, Real.sq_sqrt hs, sub_add_cancel, one_pow]

private theorem readout_eq {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (p : X → ℝ)
    (σ t : ℝ) (z : X × Fin n → ℝ) (ht : ‖t • clipped e σ z‖ ≤ 1)
    (hm : 3 / 4 ≤ ‖chartMean e p (t • clipped e σ z)‖) :
    spinLinear l p (fun x => (spinChartReadAmbient e t σ z x : Amb n)) =
      chartHarmonic l e p (t • clipped e σ z) := by
  classical
  have hread (x : X) :
      (spinChartReadAmbient e t σ z x : Amb n) = graph ((e : Amb n), (t • clipped e σ z) x) := by
    let v := t • spinChartClip σ (spinChartProject e z x)
    have hv : ‖v‖ ≤ 1 := (norm_le_pi_norm (t • clipped e σ z) x).trans ht
    exact congrArg Subtype.val (dite_eq_left (graph_mem e v hv))
  have hmean : (∑ x, p x • (spinChartReadAmbient e t σ z x : Amb n)) =
      chartMean e p (t • clipped e σ z) := by simp [hread, chartMean]
  unfold spinLinear chartHarmonic
  rw [hmean]
  have hm' : ¬ ‖chartMean e p (t • clipped e σ z)‖ ≤ 1 / 2 := by linarith
  have hs : selector ‖chartMean e p (t • clipped e σ z)‖ = 1 := by
    unfold selector
    rw [ite_eq_right hm', ite_eq_left hm]
  dsimp only
  rw [hs, one_smul]

private theorem diagonalTaylor_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (m : ℕ) (t : ℝ) (v : E) :
    diagonalTaylor f m (t • v) = t ^ m • diagonalTaylor f m v := by
  simp only [diagonalTaylor]
  have h := (iteratedFDeriv ℝ m f 0).map_smul_univ (fun _ => t) (fun _ => v)
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_comm]

private theorem jet_eq {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (p : X → ℝ)
    (σ δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hF : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (chartHarmonic l e p) (ball 0 δ))
    (hm : ∀ v ∈ ball 0 δ, 3 / 4 ≤ ‖chartMean e p v‖)
    (m : ℕ) (z : X × Fin n → ℝ) :
    spinHarmonicJet (l := l) e σ p m z =
      diagonalTaylor (chartHarmonic l e p) m (clipped e σ z) := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, t • clipped e σ z ∈ ball (0 : X → Amb n) δ := by
    have hc : Continuous (fun t : ℝ => t • clipped e σ z) := continuous_id.smul continuous_const
    exact hc.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hδ))
  have he : (fun t : ℝ => spinLinear l p (fun x => (spinChartReadAmbient e t σ z x : Amb n)))
      =ᶠ[𝓝 0] fun t => chartHarmonic l e p (t • clipped e σ z) := by
    filter_upwards [hnear] with t ht
    apply readout_eq e p σ t z _ (hm _ ht)
    have hh : ‖t • clipped e σ z‖ < δ := by simpa [mem_ball, dist_zero_right] using ht
    exact hh.le.trans hδ'
  rw [spinHarmonicJet, diagonalTaylor, he.iteratedDeriv_eq,
    ray_iteratedDeriv _ isOpen_ball (hF.of_le le_top) _ _ _
      (by simpa using hδ), zero_smul]

private theorem error_bound {X : Type} [Fintype X] {n l : ℕ} (e : Sph n) (p : X → ℝ)
    (σ g M D δ : ℝ) (hσ : 1 ≤ σ) (hg : 0 < g) (hM : 0 < M) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hsmall : g * σ ^ 18 ≤ δ / 2)
    (hF : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (chartHarmonic l e p) (ball 0 δ))
    (hm : ∀ v ∈ ball 0 δ, 3 / 4 ≤ ‖chartMean e p v‖ ∧
      ‖iteratedFDeriv ℝ 5 (chartHarmonic l e p) v‖ ≤ M)
    (z : X × Fin n → ℝ) (hz : ‖clipped e σ z‖ ≤ σ ^ 18)
    (hZ : DifferentiableAt ℝ (clipped e σ) z) (hZ' : ‖fderiv ℝ (clipped e σ) z‖ ≤ D) :
    let err := fun v : X × Fin n → ℝ =>
      spinLinear l p (fun x => (spinChartReadAmbient e g σ v x : Amb n)) -
        ∑ m ∈ Finset.range 5, g ^ m • spinHarmonicJet (l := l) e σ p m v
    ‖err z‖ + ‖fderiv ℝ err z‖ ≤ (M * (1 + D)) * g ^ 5 * σ ^ 90 := by
  intro err
  let Z := fun v : X × Fin n → ℝ => g • clipped e σ v
  let f := chartHarmonic l e p
  have hsize : ‖Z z‖ ≤ g * σ ^ 18 := by
    rw [show Z z = g • clipped e σ z from rfl, norm_smul, Real.norm_of_nonneg hg.le]
    gcongr
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, t • Z z ∈ ball (0 : X → Amb n) δ := by
    intro t ht
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      _ ≤ ‖Z z‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ ≤ δ / 2 := hsize.trans hsmall
      _ < δ := by linarith
  have hnear : ∀ᶠ v in 𝓝 z, Z v ∈ ball (0 : X → Amb n) δ :=
    (hZ.continuousAt.const_smul g).preimage_mem_nhds (isOpen_ball.mem_nhds (by
      simpa using hw 1 (by simp)))
  have hlocal : err =ᶠ[𝓝 z] taylorError f ∘ Z := by
    filter_upwards [hnear] with v hv
    have hvnorm : ‖Z v‖ ≤ 1 := (by
      simpa [mem_ball, dist_zero_right] using hv : ‖Z v‖ < δ).le.trans hδ'
    have hread := readout_eq (l := l) e p σ g v hvnorm (hm _ hv).1
    have hj (m : ℕ) := jet_eq e p σ δ hδ hδ' hF (fun w hw' => (hm w hw').1) m v
    simp only [err, taylorError, Function.comp_apply, hread, hj, Z, f, diagonalTaylor_smul]
  have h := taylorError_bounds f isOpen_ball hF (Z z) hw M (fun t ht => (hm _ (hw t ht)).2)
  have hder := h.1.hasFDerivAt.comp z (hZ.hasFDerivAt.const_smul g)
  rw [hlocal.eq_of_nhds, hlocal.fderiv_eq, hder.fderiv]
  have hb₁ : ‖taylorError f (Z z)‖ ≤ M * (g * σ ^ 18) ^ 5 :=
    h.2.1.trans (by gcongr)
  have hb₂ : ‖(fderiv ℝ (taylorError f) (Z z)).comp
      (g • fderiv ℝ (clipped e σ) z)‖ ≤ M * (g * σ ^ 18) ^ 4 * (g * D) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hg.le]
    exact mul_le_mul (h.2.2.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  have hp : σ ^ (72 : ℕ) ≤ σ ^ (90 : ℕ) :=
    pow_le_pow_right₀ hσ (show (72 : ℕ) ≤ 90 by omega)
  have hcoeff : 0 ≤ M * D * g ^ 5 := by positivity
  refine (add_le_add hb₁ hb₂).trans ?_
  calc
    _ = M * g ^ 5 * σ ^ 90 + M * D * g ^ 5 * σ ^ 72 := by ring
    _ ≤ M * g ^ 5 * σ ^ 90 + M * D * g ^ 5 * σ ^ 90 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hcoeff)
    _ = _ := by ring

private theorem choose_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 0 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      spinNoise b * σ ^ 18 ≤ ε := by
  let η := ε / 4 ^ 18
  have hη : 0 < η := by dsimp [η]; positivity
  have hlim := (isLittleO_log_rpow_rpow_atTop (18 : ℕ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hη
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hlim.and (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨max 2 B, (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hlog
  obtain ⟨h, hb₁⟩ := hB b ((le_max_right 2 B).trans hb)
  have hb₂ : 0 < b := (by norm_num : (0 : ℝ) < 2).trans_le ((le_max_left 2 B).trans hb)
  have hlog₀ : 0 ≤ Real.log b := zero_le_one.trans hb₁
  have hp : Real.log b ^ 18 ≤ η * Real.sqrt b := by
    simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg hlog₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hb₂.le _)] using h
  rw [spinNoise, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos_of_pos hb₂)]
  calc
    σ ^ 18 ≤ (4 * Real.log b) ^ 18 := pow_le_pow_left₀ hσ (by linarith) _
    _ = 4 ^ 18 * Real.log b ^ 18 := mul_pow _ _ _
    _ ≤ 4 ^ 18 * (η * Real.sqrt b) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ε * Real.sqrt b := by dsimp [η]; ring

end SpinHarmonic

open SpinHarmonic in
theorem SpinHarmonicExpansion.proof : SpinHarmonicExpansion.Stmt := by
  intro n l hn _ K hK
  obtain ⟨M, δ, hM, hδ, hδ', hbound⟩ := chartHarmonic_bounds n l (by omega) K hK
  obtain ⟨D, hD, hclip⟩ := clipped_derivative_bound n
  obtain ⟨b₀, hb₀, hscale⟩ := SpinHarmonic.choose_threshold
    (show 0 < δ / 2 by positivity)
  refine ⟨M * (1 + D), b₀, 90, by positivity, hb₀, ?_⟩
  intro b σ hb hσ hlog X _ e p hp hp' G g err z hz
  have hg : 0 < spinNoise b := inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith))
  have hsmall := hscale b σ hb (zero_le_one.trans hσ) hlog
  obtain ⟨hF, hm⟩ := hbound e p hp hp'
  obtain ⟨hZ, hZ'⟩ := hclip e hσ z hz
  exact SpinHarmonic.error_bound e p σ g M D δ hσ hg hM hD hδ
    (hδ'.trans (by norm_num)) hsmall hF hm z (clipped_norm e hσ z hz) hZ hZ'

end SigmaModel
