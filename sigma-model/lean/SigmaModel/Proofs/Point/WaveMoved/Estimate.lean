module

public import SigmaModel.Proofs.Point.WaveMoved.Commutator
public import SigmaModel.Proofs.Point.WaveMoved.Duhamel

/-! Duhamel for a one-site exterior turn with the time scaling of L7404 and L7431. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Interval Topology

namespace SigmaModel.WaveMoved

open Bg FormCalc

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "V" => RangeState μ
local notation "pair" => WithLp.toLp 2

/-- Square-integral Cauchy–Schwarz on an unoriented time interval. -/
theorem time_cauchy {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ s, 0 ≤ f s) (u : ℝ) :
    (∫ s in Set.uIoc 0 u, f s) ^ 2 ≤ |u| * ∫ s in Set.uIoc 0 u, f s ^ 2 := by
  let ν := volume.restrict (Set.uIoc 0 u)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_uIoc]⟩
  have hfL : MemLp f 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    have he : Integrable (fun s => f s ^ (2 : ℕ)) ν :=
      (hf.pow 2).integrableOn_uIoc
    simpa only [Real.norm_eq_abs, sq_abs] using he
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hn) (.of_forall fun _ => show 0 ≤ (1 : ℝ) by norm_num)
    (by simpa using hfL) (by simpa using (memLp_const (μ := ν) (p := 2) (1 : ℝ)))
  have hvol : ν.real Set.univ = |u| := by simp [ν, Measure.real, Real.volume_uIoc]
  have hnorm : 0 ≤ ∫ s, f s ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hh : (∫ s, f s ∂ν) ≤ Real.sqrt (∫ s, f s ^ (2 : ℕ) ∂ν) * Real.sqrt |u| := by
    simpa only [mul_one, Real.rpow_two, Real.one_rpow, one_pow, integral_const,
      smul_eq_mul, mul_one, hvol, ← Real.sqrt_eq_rpow] using h
  have h' := pow_le_pow_left₀ (integral_nonneg hn) hh 2
  rw [mul_pow, Real.sq_sqrt hnorm, Real.sq_sqrt (abs_nonneg u)] at h'
  simpa [ν, mul_comm] using h'

private theorem initial_pull {β : ℝ} (L : GibbsData β μ)
    (I : Finset (Site t w)) {y : Site t w} (hy : y ∉ I)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (f : FunL2 μ) (hf : RangeSupported I f) :
    pairMap (pullScalar L y g) (pullForm L y g) (pair (f, (0 : FormL2 μ))) =
      pair (f, (0 : FormL2 μ)) := by
  obtain ⟨F, _, hF⟩ := hf
  rw [pairMap_apply]
  change pair (pullScalar L y g f, pullForm L y g 0) = pair (f, 0)
  rw [map_zero]
  apply congrArg (fun s : FunL2 μ => pair (s, (0 : FormL2 μ)))
  apply Lp.ext
  filter_upwards [pullScalar_ae L y g f, (turn_quasi L y g).ae_eq_comp hF, hF]
    with q h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃]
  congr 1
  funext x
  exact turn_off g q (fun he => hy (he ▸ x.property))

def blockDrift {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) : V →L[ℂ] V :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).symm.toContinuousLinearMap.comp
    ((((pullScalar L y g).comp (driftChange β I y g)).comp
      (WithLp.sndL 2 ℂ (FunL2 μ) (FormL2 μ))).prod (0 : V →L[ℂ] FormL2 μ))

private theorem blockDrift_apply {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (p : V) :
    blockDrift L I y g p = pair (pullScalar L y g (driftChange β I y g p.snd), 0) := by
  unfold blockDrift
  rfl

private theorem block_comm {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (x z v w : V)
    (hx : pair (x.fst, z.snd) ∈ partialGraph μ (I : Set _) ∧
      GraphAdjoint (partialGraph μ (I : Set _)) x.snd z.fst)
    (hv : pair (v.fst, w.snd) ∈ partialGraph μ (I : Set _) ∧
      GraphAdjoint (partialGraph μ (I : Set _)) v.snd w.fst) :
    ⟪v, pairMap (pullScalar L y g) (pullForm L y g) z⟫_ℂ -
      ⟪w, pairMap (pullScalar L y g) (pullForm L y g) x⟫_ℂ =
      ⟪v, blockDrift L I y g x⟫_ℂ := by
  have h₁ := adjoint_turn L I hy g hx.2 _ hv.1
  have h₂ := hv.2 _ (pullGraph L I hy g _ hx.1)
  rw [pairMap_apply] at h₂
  change ⟪w.fst, pullScalar L y g x.fst⟫_ℂ = ⟪v.snd, pullForm L y g z.snd⟫_ℂ at h₂
  simp only [pairMap_apply, blockDrift_apply, WithLp.prod_inner_apply, WithLp.fst,
    WithLp.snd, inner_zero_right, add_zero] at *
  linear_combination h₁ - h₂

/-- Duhamel's formula for an exterior turn of the regional wave. -/
theorem turn_wave_identity {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {W : ℝ → V →L[ℂ] V} (hW : IsWaveGroup (partialGraph μ (I : Set _)) W)
    (hG : Spectrum.IsClosedGraph (partialGraph μ (I : Set _)))
    (f : FunL2 μ) (hf : RangeSupported I f) (u : ℝ) :
    let v := pair (f, (0 : FormL2 μ))
    let z s := W (s / Real.sqrt β) v
    pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u =
      Complex.I • (Real.sqrt β)⁻¹ •
        ∫ s in 0..u, W ((u - s) / Real.sqrt β) (blockDrift L I y g (z s)) := by
  dsimp only
  obtain ⟨K, hK, hblock, hself⟩ := SpectrumWaveGraph.proof _ _ _ hG
  have hd (x z : V) (hx : pair (x, z) ∈ K) (s : ℝ) :
      HasDerivAt (fun t => W t x) (Complex.I • W s z) s := by
    obtain ⟨hx₁, hx₂⟩ := (hblock x.fst z.fst x.snd z.snd).mp hx
    exact hW.deriv _ _ _ _ hx₁ hx₂ s
  have hc (x z v w : V) (hx : pair (x, z) ∈ K) (hv : pair (v, w) ∈ K) :=
    block_comm L I hy g x z v w ((hblock _ _ _ _).mp hx) ((hblock _ _ _ _).mp hv)
  have h := weak_duhamel hK.dense_domain hself hW.zero hW.add hW.isometry
    hW.continuous hd _ _ hc (pair (f, (0 : FormL2 μ))) (u / Real.sqrt β)
  rw [initial_pull L I hy g f hf] at h
  rw [h]
  congr 1
  have he := intervalIntegral.inv_smul_integral_comp_div (a := 0) (b := u)
    (fun s => W (u / Real.sqrt β - s) (blockDrift L I y g (W s (pair (f, 0)))))
    (Real.sqrt β)
  rw [zero_div] at he
  refine he.symm.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [sub_div]


/-- The squared norm of the moved wave is bounded by the time-integrated mixed drift. -/
theorem turn_wave_bound {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {W : ℝ → V →L[ℂ] V} (hW : IsWaveGroup (partialGraph μ (I : Set _)) W)
    (hG : Spectrum.IsClosedGraph (partialGraph μ (I : Set _)))
    (f : FunL2 μ) (hf : RangeSupported I f) (u : ℝ) :
    let v := pair (f, (0 : FormL2 μ))
    let z s := W (s / Real.sqrt β) v
    ‖pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u‖ ^ 2 ≤
      Real.exp (turnCost β g) * β * |u| *
        ∫ s in Set.uIoc 0 u, ‖sourceMap I y (reverseDelta g) (z s).snd‖ ^ 2 := by
  dsimp only
  let v := pair (f, (0 : FormL2 μ))
  let z (s : ℝ) := W (s / Real.sqrt β) v
  let b (s : ℝ) := ‖sourceMap I y (reverseDelta g) (z s).snd‖
  let C := Real.sqrt (Real.exp (turnCost β g))
  have hβ := L.beta_pos
  have hroot := Real.sqrt_pos.2 hβ
  have hz : Continuous z := (hW.continuous v).comp (continuous_id.div_const _)
  have hb : Continuous b := ((sourceMap I y (reverseDelta g)).continuous.comp
    ((WithLp.sndL 2 ℂ _ _).continuous.comp hz)).norm
  have hD (p : V) : ‖blockDrift L I y g p‖ ≤
      C * β * ‖sourceMap I y (reverseDelta g) p.snd‖ := by
    have he : ‖blockDrift L I y g p‖ =
        ‖pullScalar L y g (driftChange β I y g p.snd)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [blockDrift_apply, WithLp.prod_norm_sq_eq_of_L2]
      simp
    rw [he]
    have h := pullScalar_norm L y g (driftChange β I y g p.snd)
    unfold driftChange at h
    simp only [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le] at h
    simpa [C, driftChange, mul_assoc] using h
  let F (s : ℝ) := W ((u - s) / Real.sqrt β) (blockDrift L I y g (z s))
  have hnorm (s : ℝ) : ‖F s‖ ≤ C * β * b s := by
    dsimp [F, b]
    rw [(hW.isometry _).norm_map_of_map_zero (map_zero _)]
    exact hD _
  have hbase : ‖∫ s in 0..u, F s‖ ≤ C * β * ∫ s in Set.uIoc 0 u, b s := by
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (hb.const_mul (C * β)).integrableOn_uIoc (.of_forall hnorm)
  have hbound : ‖pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u‖ ≤
      (Real.sqrt β)⁻¹ * (C * β * ∫ s in Set.uIoc 0 u, b s) := by
    rw [turn_wave_identity L I hy g hW hG f hf u]
    simp only [norm_smul, Complex.norm_I, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hroot.le)]
    exact mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr hroot.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have htime := time_cauchy hb (fun _ => norm_nonneg _) u
  have hc : ((Real.sqrt β)⁻¹ * (C * β)) ^ 2 =
      Real.exp (turnCost β g) * β := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hβ.le]
    unfold C
    rw [Real.sq_sqrt (Real.exp_nonneg _)]
    field_simp
  change ‖pairMap (pullScalar L y g) (pullForm L y g) (z u) - z u‖ ^ 2 ≤
    Real.exp (turnCost β g) * β * |u| * ∫ s in Set.uIoc 0 u, b s ^ 2
  calc
    _ ≤ ((Real.sqrt β)⁻¹ * (C * β)) ^ 2 * (∫ s in Set.uIoc 0 u, b s) ^ 2 := by
      convert hsq using 1
      ring
    _ ≤ _ := by
      rw [hc]
      convert mul_le_mul_of_nonneg_left htime
        (mul_nonneg (Real.exp_nonneg (turnCost β g)) hβ.le) using 1
      ring

end

end SigmaModel.WaveMoved
