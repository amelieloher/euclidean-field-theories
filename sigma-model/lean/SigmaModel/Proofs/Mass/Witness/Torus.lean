module

public import SigmaModel.Proofs.Mass.Witness.Moments
public import SigmaModel.Proofs.Mass.Witness.Geometry

/-! The uniform torus angle estimates at zero shift, L6288–L6295, L6629. -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.FormCalc

namespace SigmaModel.MassPlaneWitness

noncomputable section

private theorem raw_centered {n L R : ℕ} [NeZero L] [NeZero R]
    (ρ : ℝ → ℝ) (smoothing β : ℝ) (B : ℕ → ℝ) (j h a : ℕ) :
    let y := mobDirection (n := n) (L := L) ρ smoothing B j
    let α := Real.sqrt (B j / h)
    let U := rawTest (R := R) y α (L ^ h) a
    let μ := torusLaw β R R n
    let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
      (0, (a : ZMod R))
    F ∘ ambient = fun q => U q - ∫ q', U q' ∂μ := by
  dsimp only
  funext q
  simp only [massAngleFunction, massAngleCentred, Function.comp_apply, rawTest_eq]

theorem torus_data {n L R : ℕ} [NeZero L] [NeZero R]
    (hn : 0 < n) (ρ : ℝ → ℝ) (smoothing β : ℝ) (B : ℕ → ℝ) (j h : ℕ)
    {C η : ℝ} (hC : 0 < C) (hh : 1 ≤ h)
    (hangles :
      let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h (0 : Site R R)
      let G := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
        ((0 : Site R R) + massAngleAcross (L ^ j))
      let μ := torusLaw β R R n
      MassAngleNorms β C (L ^ j) h (0 : Site R R) (massAngleLong (L ^ j) (L ^ h)) F G ∧
        η ≤ (massPairing μ 0 (funCls μ fun q => (G (ambient q) : ℂ))
          (funCls μ fun q => (F (ambient q) : ℂ))).re) :
    let μ := torusLaw β R R n
    let y := mobDirection (n := n) (L := L) ρ smoothing B j
    let α := Real.sqrt (B j / h)
    let U := rawTest (R := R) y α (L ^ h) 0
    let V := rawTest (R := R) y α (L ^ h) (2 * L ^ j)
    Continuous U ∧ Continuous V ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, U (rotConfig g q) = U q) ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q, V (rotConfig g q) = V q) ∧
      η ≤ covariance U V μ ∧ variance U μ ≤ C ^ 2 ∧ variance V μ ≤ (2 * C) ^ 2 := by
  let := isProbabilityMeasure_torusLaw hn β R R
  let μ := torusLaw β R R n
  let y := mobDirection (n := n) (L := L) ρ smoothing B j
  let α := Real.sqrt (B j / h)
  let U := rawTest (R := R) y α (L ^ h) 0
  let V := rawTest (R := R) y α (L ^ h) (2 * L ^ j)
  let F := massAngleFunction (n := n) (L := L) ρ smoothing β B j h (0 : Site R R)
  let G := massAngleFunction (n := n) (L := L) ρ smoothing β B j h
    ((0 : Site R R) + massAngleAcross (L ^ j))
  obtain ⟨⟨hF, hG, hI, hF₀, hG₀, _, _, _, hFn, _, _, hdiff⟩, hp⟩ := hangles
  have hFu : F ∘ ambient = fun q => U q - ∫ z, U z ∂μ := by
    simpa [F, U, μ, y, α, Prod.zero_eq_mk] using raw_centered (R := R) ρ smoothing β B j h 0
  have hGv : G ∘ ambient = fun q => V q - ∫ z, V z ∂μ := by
    simpa [G, V, μ, y, α, massAngleAcross] using
      raw_centered (R := R) ρ smoothing β B j h (2 * L ^ j)
  have hFa : Continuous (F ∘ ambient) :=
    hF.continuous.comp (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
  have hGa : Continuous (G ∘ ambient) :=
    hG.continuous.comp (continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _))
  have hU : Continuous U := by
    have e : U = fun q => F (ambient q) + ∫ z, U z ∂μ := by
      funext q
      have he := congrFun hFu q
      simp only [Function.comp_apply] at he
      linarith
    rw [e]
    exact hFa.add continuous_const
  have hV : Continuous V := by
    have e : V = fun q => G (ambient q) + ∫ z, V z ∂μ := by
      funext q
      have he := congrFun hGv q
      simp only [Function.comp_apply] at he
      linarith
    rw [e]
    exact hGa.add continuous_const
  have hiU (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
      U (rotConfig g q) = U q := by
    have e := (hI g q).1
    change (F ∘ ambient) (rotConfig g q) = (F ∘ ambient) q at e
    rw [hFu] at e
    linarith
  have hiV (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
      V (rotConfig g q) = V q := by
    have e := (hI g q).2
    change (G ∘ ambient) (rotConfig g q) = (G ∘ ambient) q at e
    rw [hGv] at e
    linarith
  have hUm := hU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := μ)
  have hVm := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := μ)
  have hcov := centred_pairing (μ := μ) hF hG hF₀ hG₀
  rw [hFu, hGv, covariance_sub_const_left hUm, covariance_sub_const_right hVm] at hcov
  have hvU := centred_variance (μ := μ) hF hF₀
  have hvV := centred_variance (μ := μ) hG hG₀
  rw [hFu, variance_sub_const hU.aestronglyMeasurable] at hvU
  rw [hGv, variance_sub_const hV.aestronglyMeasurable] at hvV
  have hGs : ‖funCls (𝕜 := ℂ) μ (fun q => (G (ambient q) : ℂ))‖ ≤ 2 * C := by
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hs : 1 ≤ Real.sqrt (h : ℝ) := by simpa using Real.sqrt_le_sqrt hh'
    have hdiv : C / Real.sqrt (h : ℝ) ≤ C := div_le_self hC.le hs
    let f := funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
    let g := funCls (𝕜 := ℂ) μ (fun q => (G (ambient q) : ℂ))
    have hf : ‖f‖ ≤ C := hFn
    have hg : ‖g - f‖ ≤ C / Real.sqrt (h : ℝ) := hdiff
    change ‖g‖ ≤ 2 * C
    calc
      ‖g‖ = ‖g - f + f‖ := by rw [sub_add_cancel]
      _ ≤ ‖g - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ 2 * C := by linarith
  refine ⟨hU, hV, hiU, hiV, hcov ▸ hp, ?_, ?_⟩
  · rw [hvU]
    gcongr
    exact hFn
  · rw [hvV]
    exact pow_le_pow_left₀ (norm_nonneg _) hGs _

end

end SigmaModel.MassPlaneWitness

