module

public import SigmaModel.Statements.JoinCont.Escape
import SigmaModel.Proofs.Geom.Mobius.Kernel
import SigmaModel.Proofs.Geom.Mobius.Mass
import SigmaModel.Proofs.JoinCont.Poisson.ParamIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Regular

/-! # `JoinContPoissonTest` (C3, P2:L4094–4127)

A smooth test with values in `[0, 1]`, compactly supported off a closed null set `Z`, whose
Poisson extension is harmonic on the half-space, takes values in `[0, 1]` and is at least `1 - ε`
at `(0, 1)`.

The test is a bump equal to `1` on a compact set of almost full Poisson mass at `(0, 1)`. The
kernel `η² / (η² + ‖y - x‖²)²` is a translate of the Möbius dilation at the south pole, so it
solves the half-space equation; the integral is then differentiated under the sign.
-/

public section

open MeasureTheory Set Metric Function
open scoped Topology Manifold ContDiff

namespace SigmaModel

namespace JoinContPoissonTest

private theorem isOpen_halfSpace : IsOpen joinHalfSpace :=
  isOpen_lt continuous_const continuous_snd

/-! ### The kernel -/

/-- The Poisson kernel with pole at the origin. -/
private noncomputable def kernel (z : E2 × ℝ) : ℝ := z.2 ^ 2 / (z.2 ^ 2 + ‖z.1‖ ^ 2) ^ 2

private noncomputable def south : Sph 3 :=
  ⟨-EuclideanSpace.single 2 1, by simp⟩

private theorem kernel_eq_dilation :
    kernel = fun z : E2 × ℝ => halfSpaceMobiusDilation z.1 z.2 south := by
  funext z
  have h : halfSpaceMobiusDenom z.1 z.2 south = 2 * (z.2 ^ 2 + ‖z.1‖ ^ 2) := by
    have h0 : (WithLp.toLp 2 ![(south : Amb 3) 0, (south : Amb 3) 1] : E2) = 0 := by
      ext i
      fin_cases i <;> simp [south]
    have h2 : (south : Amb 3) 2 = -1 := by simp [south]
    simp only [halfSpaceMobiusDenom, h0, h2, inner_zero_left]
    ring
  rw [halfSpaceMobiusDilation, h, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rfl

private theorem contDiffOn_kernel : ContDiffOn ℝ 2 kernel joinHalfSpace := by
  rw [kernel_eq_dilation]
  exact (HalfSpaceMobiusKernel.proof south).1.of_le (WithTop.coe_le_coe.2 le_top)

private theorem laplace_kernel {z : E2 × ℝ} (hz : 0 < z.2) :
    joinHyperbolicLaplace kernel z = 0 := by
  rw [kernel_eq_dilation]
  exact (HalfSpaceMobiusKernel.proof south).2 z hz

/-- The equation is invariant under translations along the boundary plane. -/
private theorem laplace_translate (y : E2) (c : ℝ) {p : E2 × ℝ} (hp : 0 < p.2) :
    joinHyperbolicLaplace (fun q => c • kernel (q - (y, 0))) p = 0 := by
  have hp' : 0 < (p - (y, 0)).2 := by simpa using hp
  have h2 : ContDiffAt ℝ 2 (fun q => kernel (q - (y, 0))) p :=
    (contDiffOn_kernel.contDiffAt (isOpen_halfSpace.mem_nhds hp')).comp p
      (contDiffAt_id.sub contDiffAt_const)
  have hf : (fun q => c • kernel (q - (y, 0))) = c • fun q => kernel (q - (y, 0)) := rfl
  have e2 : iteratedFDeriv ℝ 2 (fun q => c • kernel (q - (y, 0))) p =
      c • iteratedFDeriv ℝ 2 kernel (p - (y, 0)) := by
    rw [hf, iteratedFDeriv_const_smul_apply h2, iteratedFDeriv_comp_sub]
  have e1 : fderiv ℝ (fun q => c • kernel (q - (y, 0))) p =
      c • fderiv ℝ kernel (p - (y, 0)) := by
    rw [hf, fderiv_const_smul (h2.differentiableAt two_ne_zero), fderiv_comp_sub]
  have h := laplace_kernel hp'
  have hs : (p - (y, 0)).2 = p.2 := by simp
  simp only [joinHyperbolicLaplace, Fin.sum_univ_two, hs] at h ⊢
  rw [e1, e2]
  simp only [smul_apply, smul_eq_mul]
  linear_combination c * h

/-! ### Differentiation under the integral -/

/-- The integrand of the Poisson extension. -/
private noncomputable def integrand (ψ : E2 → ℝ) (p : E2 × ℝ) (y : E2) : ℝ :=
  (ψ y / Real.pi) * kernel (p - (y, 0))

private theorem extension_eq (ψ : E2 → ℝ) :
    joinPoissonExtension ψ = fun p => ∫ y, integrand ψ p y := by
  funext p
  rw [joinPoissonExtension, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [integrand, kernel, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_sub_rev p.1 y]
  ring

private theorem contDiffOn_integrand {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiffOn ℝ 2 (uncurry (integrand ψ)) (joinHalfSpace ×ˢ univ) := by
  have h1 : ContDiff ℝ 2 fun q : (E2 × ℝ) × E2 => ψ q.2 / Real.pi :=
    (hψ.comp contDiff_snd).div_const _
  have h2 : ContDiff ℝ 2 fun q : (E2 × ℝ) × E2 => q.1 - (q.2, (0 : ℝ)) :=
    contDiff_fst.sub (contDiff_snd.prodMk contDiff_const)
  refine h1.contDiffOn.mul (contDiffOn_kernel.comp h2.contDiffOn fun q hq => ?_)
  have h : 0 < q.1.2 := hq.1
  change 0 < q.1.2 - 0
  rwa [sub_zero]

private theorem harmonic {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : IsCompact (tsupport ψ)) :
    JoinHalfSpaceHarmonic (joinPoissonExtension ψ) := by
  have h0 : ∀ p ∈ joinHalfSpace, ∀ y ∉ tsupport ψ, integrand ψ p y = 0 := fun p _ y hy => by
    simp [integrand, image_eq_zero_of_notMem_tsupport hy]
  have hF := contDiffOn_integrand hψ
  have hF1 : ContDiffOn ℝ 1 (uncurry (integrand ψ)) (joinHalfSpace ×ˢ univ) :=
    hF.of_le one_le_two
  -- the first derivative in the parameter
  set D : E2 × ℝ → E2 → E2 × ℝ →L[ℝ] ℝ := fun p y => fderiv ℝ (fun q => integrand ψ q y) p
    with hD
  have hDF : ContDiffOn ℝ 1 (uncurry D) (joinHalfSpace ×ˢ univ) := by
    have ho : IsOpen (joinHalfSpace ×ˢ (univ : Set E2)) := isOpen_halfSpace.prod isOpen_univ
    refine ((hF.fderiv_of_isOpen ho (m := 1) (by norm_num)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inl ℝ (E2 × ℝ) E2))).congr fun q hq => ?_
    have hd : DifferentiableAt ℝ (uncurry (integrand ψ)) (q.1, q.2) :=
      (hF.contDiffAt (ho.mem_nhds hq)).differentiableAt two_ne_zero
    exact (hd.hasFDerivAt.comp (f := fun p : E2 × ℝ => (p, q.2)) q.1
      (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have hD0 : ∀ p ∈ joinHalfSpace, ∀ y ∉ tsupport ψ, D p y = 0 := by
    intro p _ y hy
    have he : (fun q => integrand ψ q y) = fun _ => (0 : ℝ) := by
      funext q
      simp [integrand, image_eq_zero_of_notMem_tsupport hy]
    simp [hD, he]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [extension_eq]
    exact CompactParamIntegral.contDiffOn_integral isOpen_halfSpace hc 2 h0 hF
  have hG : ∀ q ∈ joinHalfSpace, HasFDerivAt (joinPoissonExtension ψ) (∫ y, D q y) q := by
    intro q hq
    rw [extension_eq]
    exact (CompactParamIntegral.hasFDerivAt_integral isOpen_halfSpace hc h0 hF1 hq).1
  have hDi : Integrable (D p) :=
    (CompactParamIntegral.hasFDerivAt_integral isOpen_halfSpace hc h0 hF1 hp).2
  have h2 := CompactParamIntegral.hasFDerivAt_integral (μ := volume) isOpen_halfSpace hc hD0
    hDF hp
  set D2 : E2 → E2 × ℝ →L[ℝ] E2 × ℝ →L[ℝ] ℝ := fun y => fderiv ℝ (fun q => D q y) p with hD2
  have hfd : fderiv ℝ (joinPoissonExtension ψ) p = ∫ y, D p y := (hG p hp).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (joinPoissonExtension ψ)) p = ∫ y, D2 y := by
    have he : fderiv ℝ (joinPoissonExtension ψ) =ᶠ[𝓝 p] fun q => ∫ y, D q y := by
      filter_upwards [isOpen_halfSpace.mem_nhds hp] with q hq using (hG q hq).fderiv
    rw [he.fderiv_eq]
    exact h2.1.fderiv
  have hD2i := h2.2
  have happ (v : E2 × ℝ) : iteratedFDeriv ℝ 2 (joinPoissonExtension ψ) p ![v, v] =
      ∫ y, D2 y v v := by
    rw [iteratedFDeriv_two_apply, hfd2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [ContinuousLinearMap.integral_apply hD2i,
      ContinuousLinearMap.integral_apply (hD2i.apply_continuousLinearMap v)]
  have hi2 (v : E2 × ℝ) : Integrable fun y => D2 y v v :=
    (hD2i.apply_continuousLinearMap v).apply_continuousLinearMap v
  have hpt (y : E2) : (∑ i : Fin 2, D2 y (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0)) + D2 y (0, 1) (0, 1) - D p y (0, 1) / p.2 = 0 := by
    have h := laplace_translate y (ψ y / Real.pi) (show 0 < p.2 from hp)
    have he : (fun q => (ψ y / Real.pi) • kernel (q - (y, 0))) = fun q => integrand ψ q y := rfl
    rw [he] at h
    simpa only [joinHyperbolicLaplace, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
  have hi1 : Integrable fun y => D p y (0, 1) := hDi.apply_continuousLinearMap _
  unfold joinHyperbolicLaplace
  simp only [Fin.sum_univ_two] at hpt ⊢
  rw [happ, happ, happ, hfd, ContinuousLinearMap.integral_apply hDi, ← integral_div,
    ← integral_add (hi2 _) (hi2 _), ← integral_add, ← integral_sub]
  · exact integral_eq_zero_of_ae (ae_of_all _ hpt)
  · exact ((hi2 _).add (hi2 _)).add (hi2 _)
  · exact hi1.div_const _
  · exact (hi2 _).add (hi2 _)
  · exact hi2 _

/-! ### The bounds -/

private theorem values {ψ : E2 → ℝ} (hψ : Continuous ψ) (hψI : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    {p : E2 × ℝ} (hp : 0 < p.2) : joinPoissonExtension ψ p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hki, hke⟩ := HalfSpacePoissonMass.proof p.1 p.2 hp
  set k : E2 → ℝ := fun y => p.2 ^ 2 / (p.2 ^ 2 + ‖y - p.1‖ ^ 2) ^ 2 with hk
  have hk0 (y : E2) : 0 ≤ k y := by positivity
  have he : joinPoissonExtension ψ p = (∫ y, ψ y * k y) / Real.pi := by
    simp only [joinPoissonExtension, hk, mul_div_assoc]
  have h0 (y : E2) : 0 ≤ ψ y * k y := mul_nonneg (hψI y).1 (hk0 y)
  have h1 (y : E2) : ψ y * k y ≤ k y := mul_le_of_le_one_left (hk0 y) (hψI y).2
  have hi : Integrable fun y => ψ y * k y :=
    hki.mono' (hψ.aestronglyMeasurable.mul hki.aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)
  rw [he]
  refine ⟨div_nonneg (integral_nonneg h0) Real.pi_pos.le, ?_⟩
  rw [div_le_one Real.pi_pos, ← hke]
  exact integral_mono hi hki h1

/-- A compact set off a closed null set which carries all but `δ` of a finite integral. -/
private theorem exists_compact_integral {k : E2 → ℝ} (hk : Integrable k) (hk0 : ∀ y, 0 ≤ k y)
    (hpos : 0 < ∫ y, k y) {Z : Set E2} (hZ : IsClosed Z) (hZ0 : volume Z = 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ K ⊆ Zᶜ, IsCompact K ∧ (∫ y, k y) - δ < ∫ y in K, k y := by
  set μ : Measure E2 := volume.withDensity fun y => ENNReal.ofReal (k y) with hμ
  have hμs (s : Set E2) (hs : MeasurableSet s) : μ s = ENNReal.ofReal (∫ y in s, k y) := by
    rw [hμ, withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal hk.integrableOn (ae_of_all _ hk0)]
  have : IsFiniteMeasure μ := ⟨by
    rw [hμs _ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩
  have hfull : μ Zᶜ = ENNReal.ofReal (∫ y, k y) := by
    have hz : μ Z = 0 := withDensity_absolutelyContinuous _ _ hZ0
    rw [measure_compl hZ.measurableSet (measure_ne_top _ _), hz, tsub_zero,
      hμs _ MeasurableSet.univ, setIntegral_univ]
  obtain ⟨K, hKZ, hK, hlt⟩ := hZ.isOpen_compl.exists_lt_isCompact (μ := μ)
    (r := ENNReal.ofReal ((∫ y, k y) - δ))
    (by rw [hfull, ENNReal.ofReal_lt_ofReal_iff hpos]; linarith)
  refine ⟨K, hKZ, hK, ?_⟩
  rw [hμs K hK.measurableSet] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1

/-- **`JoinContPoissonTest`** (P2:L4094–4127). -/
theorem proof : JoinContPoissonTest.Stmt := by
  intro Z hZ hZ0 ε hε
  obtain ⟨hki, hke⟩ := HalfSpacePoissonMass.proof 0 1 one_pos
  set k : E2 → ℝ := fun y => 1 ^ 2 / (1 ^ 2 + ‖y - 0‖ ^ 2) ^ 2 with hk
  have hk0 (y : E2) : 0 ≤ k y := by positivity
  obtain ⟨K, hKZ, hK, hKm⟩ := exists_compact_integral hki hk0 (hke ▸ Real.pi_pos) hZ hZ0
    (mul_pos Real.pi_pos hε)
  obtain ⟨L, hL, hKL, hLZ⟩ := exists_compact_between hK hZ.isOpen_compl hKZ
  obtain ⟨f, hf1, hf0, hfI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E2) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  set ψ : E2 → ℝ := ⇑f with hψ
  have hψs : ContDiff ℝ ∞ ψ := f.contMDiff.contDiff
  have hsub : tsupport ψ ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hf0 x h)) hL.isClosed
  have hψc : IsCompact (tsupport ψ) := hL.of_isClosed_subset (isClosed_tsupport _) hsub
  refine ⟨ψ, hψs, hψc, hsub.trans hLZ, hfI,
    harmonic (hψs.of_le (WithTop.coe_le_coe.2 le_top)) hψc, ?_,
    fun p hp => values hψs.continuous hfI hp⟩
  have he : joinPoissonExtension ψ (0, 1) = (∫ y, ψ y * k y) / Real.pi := by
    simp only [joinPoissonExtension, hk, mul_div_assoc]
  have h0 (y : E2) : 0 ≤ ψ y * k y := mul_nonneg (hfI y).1 (hk0 y)
  have hi : Integrable fun y => ψ y * k y :=
    hki.mono' (hψs.continuous.aestronglyMeasurable.mul hki.aestronglyMeasurable)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (h0 y)]
        exact mul_le_of_le_one_left (hk0 y) (hfI y).2)
  have hone : ∀ y ∈ K, ψ y = 1 := fun y hy => hf1.self_of_nhdsSet y hy
  have hle : (∫ y in K, k y) ≤ ∫ y, ψ y * k y := by
    have h : (∫ y in K, k y) = ∫ y in K, ψ y * k y :=
      setIntegral_congr_fun hK.measurableSet fun y hy => by simp only [hone y hy, one_mul]
    rw [h]
    exact setIntegral_le_integral hi (ae_of_all _ h0)
  rw [he, le_div_iff₀ Real.pi_pos]
  rw [hke] at hKm
  linarith

end JoinContPoissonTest

end SigmaModel
