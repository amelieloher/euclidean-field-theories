module

public import KPZ.Statements.Foundations.Kernel
public import KPZ.Statements.Foundations.NoiseCalculus
import KPZ.Proofs.Foundations.Flow.KernelBound.SmoothKernel
import KPZ.Proofs.Foundations.Flow.KernelBound.Envelope
import KPZ.Proofs.Foundations.Flow.KernelBound.Physical
import KPZ.Proofs.Foundations.Flow.KernelBound.Lower

/-!
# Smoothness, positivity and moments of the periodised kernel

Use the weight and bridge representation in Section 8.2. The two
signed kernels control the reciprocal by Cauchy–Schwarz. The derivative and
reciprocal envelope is measurable for the interval noise.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open KernelProof

public theorem kernelBound_of (h1 : RegularDeriv.Stmt) (h2 : SmoothVersion.Stmt)
    (h3 : ProfileDerivBound.Stmt) : KernelBound.Stmt := by
  intro η d l hd hdl hlt j τ₀ V hτ₀
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  let R := coordRadius l
  let L := 2 * R
  let off : Fin 4 → ℝ := fun _ => R
  let S := coordScale j
  have hR : 0 < R := by dsimp only [R, coordRadius]; positivity
  have hL' : 0 < L := by dsimp only [L]; positivity
  have hS : 0 < S := by dsimp only [S, coordScale]; positivity
  obtain ⟨b, hb, hheat⟩ := exists_heat_weight_lower η d V
    (2 * ‖endpoints.toContinuousLinearMap‖ * R) hτ₀
  obtain ⟨D, _, hD⟩ := exists_smooth_kernel h1 h2 h3 η hd hL j hτ₀ V hL' off
  let C (p : ℕ) := 1 + (S * Fintype.card (JetIndices 4 j)) ^ p * max 0 (D p) +
    (b ^ 2)⁻¹ ^ p * max 0 (D p)
  refine ⟨C, ?_⟩
  intro v hv hV Ω mΩ P _ ξ hξ s t hτ hτ₁
  obtain ⟨F, hF, hf, hfs, hfm⟩ := hD hv hV P ξ hξ s t hτ hτ₁
  let ξneg (h : NoiseSpace l) (ω : Ω) := -ξ h ω
  obtain ⟨G, _, hg, _, hgm⟩ := hD hv hV P ξneg (regularWhiteNoise_neg hξ) s t hτ hτ₁
  have hfg (z : Fin 4 → ℝ) (hz : z ∈ Icc (0 : Fin 4 → ℝ) (fun _ => L)) :
      ∀ᵐ ω ∂P, 0 ≤ F ω z ∧ 0 ≤ G ω z ∧ b ^ 2 ≤ F ω z * G ω z := by
    let x := (endpoints (z - off)).1
    let y := (endpoints (z - off)).2
    have hh := hheat hv hV hτ hτ₁ (y - x) (displacement_le_of_mem_box hR.le hz)
    have hpos : 0 ≤ heatKernel (t - s) (y - x) := by
      unfold heatKernel
      have ht := hτ₀.trans_le hτ
      positivity
    filter_upwards [hf z, hg z] with ω h₁ h₂
    refine ⟨h₁.1, h₂.1, ?_⟩
    have hp := torusKernel_mul_neg_ge (η := η) hd hv hl hξ.measurable_uncurry s t x y ω
    change _ ≤ torusKernel η d v ξ s t (endpoints (z - off)) ω *
      torusKernel η d v ξneg s t (endpoints (z - off)) ω at hp
    rw [← h₁.2, ← h₂.2, ← ENNReal.ofReal_mul h₁.1] at hp
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h₁.1 h₂.1)).mp
    rw [ENNReal.ofReal_pow hb.le]
    exact (pow_le_pow_left' ((ENNReal.ofReal_le_ofReal hh).trans_eq
      (ENNReal.ofReal_mul hpos)) 2).trans hp
  let strip := Icc s t ×ˢ (univ : Set Plane)
  have hmR : noiseSigma ξ strip ≤ mΩ := Regional.noiseSigma_le hξ.toIsWhiteNoise
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) strip
  let raw (q : (Fin 4 → ℝ) × Ω) :=
    (torusKernel η d v (E.series ξ) s t (endpoints (q.1 - off)) q.2).toReal
  have hmRaw : Measurable[(inferInstance : MeasurableSpace (Fin 4 → ℝ)).prod (noiseSigma ξ strip)] raw := by
    let : MeasurableSpace Ω := noiseSigma ξ strip
    have hm := measurable_torusKernel (η := η) hd hv hl (E.measurable_series (ξ := ξ)) s t
    exact (hm.comp (measurable_snd.prodMk
      (endpoints.continuous.measurable.comp (measurable_fst.sub_const off)))).ennreal_toReal
  have heq (z : Fin 4 → ℝ) : ∀ᵐ ω ∂P, raw (z, ω) = F ω z := by
    filter_upwards [ae_torusKernel_series (η := η) hd hv hl hξ.toIsWhiteNoise s t E
      (endpoints (z - off)), hf z] with ω he hfω
    dsimp only [raw]
    rw [he, ← hfω.2, ENNReal.toReal_ofReal hfω.1]
  obtain ⟨A, hA, hA₁, hAm, hAb⟩ := exists_regional_box_envelope hmR hL'.le j
    (sq_pos_of_pos hb) hS F G D hfs hfm hgm raw hmRaw heq hfg
  let K (ω : Ω) (z : Plane × Plane) := F ω (boxCoords R z)
  have hc : Continuous (boxCoords R) := endpoints.symm.continuous.add continuous_const
  have hmK : Measurable (Function.uncurry K) :=
    hF.comp (measurable_fst.prodMk (hc.measurable.comp measurable_snd))
  have hs : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (K ω) :=
    hfs.mono fun ω hω => hω.comp (endpoints.symm.contDiff.add contDiff_const)
  have hk (z : Plane × Plane) : ∀ᵐ ω ∂P, 0 ≤ K ω z ∧
      ENNReal.ofReal (K ω z) = torusKernel η d v ξ s t z ω := by
    simpa only [K, boxCoords, off, add_sub_cancel_right, ContinuousLinearEquiv.apply_symm_apply]
      using hf (boxCoords R z)
  have hperiod := ae_periodic_kernel_version η hd hv hl hξ.measurable_uncurry s t
    (hs.mono fun _ h => h.continuous) hk
  refine ⟨K, A, hmK, hA, hA₁, ?_, fun z => (hk z).mono (fun _ h => h.2.symm), ?_⟩
  · intro p
    cases p with
    | zero =>
      simp only [pow_zero, lintegral_one, measure_univ]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [C, pow_zero, one_mul]
      linarith [le_max_left 0 (D 0)]
    | succ p => exact hAm _ (Nat.succ_le_succ (Nat.zero_le _))
  · filter_upwards [hs, hfs, hAb, hperiod] with ω hKω hFω hab hper
    refine ⟨hKω, global_bounds_of_centered hper fun z => ?_⟩
    let w := (torusRep l z.1, torusRep l z.2)
    have hAw := hab (boxCoords R w) (centered_mem_box hL z)
    refine ⟨hAw.1, fun i hi => ?_⟩
    exact (norm_iteratedFDeriv_boxCoords_le j hFω R w hi).trans (hAw.2 i hi)
