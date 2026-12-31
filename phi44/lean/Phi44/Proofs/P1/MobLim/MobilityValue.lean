module

public import Phi44.Proofs.P1.MobLim.KernelFourier
public import Phi44.Proofs.P1.MobLim.Static
public import Phi44.Defs.S1314.Symbol
import Phi44.Proofs.P1.MobLim.MultiplierNorm
import Phi44.Proofs.S1011.Cov.TorusDensity

/-!
# From the multiplier to the optimal mobility

The uniform bound on the multiplier and the values near zero momentum
give the two bounds on the static infimum (paper lines 5042–5054).
-/

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Topology

namespace Phi44.Proofs.MobLim

private noncomputable def conjugateFourier (A : ComplexEll2 →L[ℂ] ComplexEll2) :
    FourierL2 (Fin 4) →L[ℂ] FourierL2 (Fin 4) :=
  latticeFourierIso.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp latticeFourierIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem norm_conjugateFourier (A : ComplexEll2 →L[ℂ] ComplexEll2) :
    ‖conjugateFourier A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro w
    change ‖latticeFourierIso (A (latticeFourierIso.symm w))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (latticeFourierIso.symm w)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have hu := (conjugateFourier A).le_opNorm (latticeFourierIso u)
    change ‖latticeFourierIso (A (latticeFourierIso.symm (latticeFourierIso u)))‖ ≤ _ at hu
    simpa only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply] using hu

private theorem zero_mem_nhds_brillouin : brillouinZone ∈ 𝓝 (0 : Fin 4 → ℝ) := by
  have hh (i : Fin 4) : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), p i ∈ Icc (-Real.pi) Real.pi :=
    (continuous_apply i).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  exact (eventually_all.2 hh).mono fun _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩

private theorem value_zero_le_of_ae {f : (Fin 4 → ℝ) → ℝ} (hf : Continuous f) {L : ℝ}
    (h : ∀ᵐ p ∂volume.restrict brillouinZone, f p ≤ L) : f 0 ≤ L := by
  by_contra! h0
  have hn : {p | L < f p} ∩ brillouinZone ∈ 𝓝 (0 : Fin 4 → ℝ) :=
    inter_mem ((isOpen_lt continuous_const hf).mem_nhds h0) zero_mem_nhds_brillouin
  obtain ⟨O, hO, ho, hz⟩ := mem_nhds_iff.1 hn
  have hnull : (volume.restrict brillouinZone) {p | L < f p} = 0 := by
    simpa only [not_le] using (ae_iff.mp h)
  have he : volume O = (volume.restrict brillouinZone) O := by
    rw [Measure.restrict_apply ho.measurableSet, inter_eq_left.mpr (hO.trans inter_subset_right)]
  have hp : 0 < volume O := ho.measure_pos volume ⟨0, hz⟩
  rw [he] at hp
  exact hp.not_ge ((measure_mono (hO.trans inter_subset_left)).trans_eq hnull)

variable {μ : Measure Field} [IsProbabilityMeasure μ]

private theorem response_norm_bounds {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (a : FourierL2 (Fin 4))
    (ha : ∀ u : ComplexEll2, latticeFourierIso (complexify (slowCompression hs hC) u) =ᵐ[fourierHaar (Fin 4)]
      fun p => a p * latticeFourierIso u p)
    {α : (Fin 4 → ℝ) → ℝ} (hα : Continuous α)
    (hM : ∀ᵐ p ∂volume.restrict brillouinZone, a (covariance_momentumQuotient p) = ((α p - 1 : ℝ) : ℂ))
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ p ∈ brillouinZone, 0 ≤ α p ∧ α p ≤ L) :
    α 0 ≤ ‖spinEnergyResponse hs hC‖ ∧ ‖spinEnergyResponse hs hC‖ ≤ L := by
  let A := spinEnergyResponse hs hC
  let B := conjugateFourier (complexify A)
  let m (q : UnitAddTorus (Fin 4)) := 1 + a q
  let : IsFiniteMeasure (fourierHaar (Fin 4)) := by rw [fourierHaar_eq_volume]; infer_instance
  have hm : Measurable m := measurable_const.add (Lp.stronglyMeasurable a).measurable
  have he : A = ContinuousLinearMap.id ℝ Ell2 + slowCompression hs hC :=
    ContinuousLinearMap.ext (spinEnergyResponse_apply hs hC)
  have hB (w : FourierL2 (Fin 4)) : B w =ᵐ[fourierHaar (Fin 4)] fun q => m q * w q := by
    let u := latticeFourierIso.symm w
    change latticeFourierIso (complexify A u) =ᵐ[fourierHaar (Fin 4)] _
    rw [he, complexify_id_add, map_add]
    have hu : latticeFourierIso u = w := LinearIsometryEquiv.apply_symm_apply _ _
    rw [hu]
    have h := ha u
    rw [hu] at h
    filter_upwards [h, Lp.coeFn_add w (latticeFourierIso (complexify (slowCompression hs hC) u))]
      with q hq hsum
    rw [hsum, Pi.add_apply, hq, show m q = 1 + a q from rfl, add_mul, one_mul]
  have hnorm : ‖B‖ = ‖A‖ := (norm_conjugateFourier _).trans (norm_complexify _)
  have hme : ∀ᵐ p ∂volume.restrict brillouinZone, m (covariance_momentumQuotient p) = (α p : ℂ) := by
    filter_upwards [hM] with p hp
    rw [show m _ = 1 + a (covariance_momentumQuotient p) from rfl, hp, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hmem : ∀ᵐ p ∂volume.restrict brillouinZone, p ∈ brillouinZone :=
    ae_restrict_mem measurableSet_Icc
  have hu : ∀ᵐ q ∂fourierHaar (Fin 4), ‖m q‖ ≤ L := by
    rw [fourierHaar_eq_volume]
    apply (covariance_ae_quotient_iff (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [hme, hmem] with p hp hzone
    rw [hp, Complex.norm_of_nonneg (hb p hzone).1]
    exact (hb p hzone).2
  have hlo : ∀ᵐ p ∂volume.restrict brillouinZone, α p ≤ ‖A‖ := by
    filter_upwards [ae_from_momentum_quotient (multiplier_ae_le_opNorm B m hm hB), hme, hmem]
      with p hp ha' hzone
    rwa [ha', Complex.norm_of_nonneg (hb p hzone).1, hnorm] at hp
  exact ⟨value_zero_le_of_ae hα hlo, hnorm ▸ multiplier_opNorm_le B m hB hL hu⟩

/-- Bounded symbols with zero-mode limit (L) identify the static infimum
as (L^{-1}). -/
public theorem mobility_of_critical_multipliers {C : ℝ} (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ)
    {α : ℝ → (Fin 4 → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun R => α R 0) atTop (𝓝 L))
    (hcont : ∀ R > 0, Continuous (α R))
    (hbound : ∀ R > 0, ∀ p ∈ brillouinZone, 0 ≤ α R p ∧ α R p ≤ L)
    (hmult : ∀ (R : ℝ) (hR : 0 < R), let hs : 0 < (R ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hR)
      ∃ a : FourierL2 (Fin 4),
        (∀ u : ComplexEll2, latticeFourierIso (complexify (slowCompression hs hC) u) =ᵐ[fourierHaar (Fin 4)]
          fun p => a p * latticeFourierIso u p) ∧
        ∀ᵐ p ∂volume.restrict brillouinZone, a (covariance_momentumQuotient p) = ((α R p - 1 : ℝ) : ℂ)) :
    mobility μ = L⁻¹ := by
  apply mobility_eq_inv_of_response_norm_lub hC hc hspin hL
  have hnorm (R : ℝ) (hR : 0 < R) :
      let hs : 0 < (R ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hR)
      α R 0 ≤ ‖spinEnergyResponse hs hC‖ ∧ ‖spinEnergyResponse hs hC‖ ≤ L := by
    intro hs
    obtain ⟨a, ha, haq⟩ := hmult R hR
    exact response_norm_bounds hs hC a ha (hcont R hR) haq hL.le (hbound R hR)
  constructor
  · rintro _ ⟨s, rfl⟩
    let R := Real.sqrt (s.val)⁻¹
    have hR : 0 < R := Real.sqrt_pos.2 (inv_pos.mpr s.property)
    have he : (R ^ 2)⁻¹ = s.val := by rw [Real.sq_sqrt (inv_nonneg.mpr s.property.le), inv_inv]
    let t : Ioi (0 : ℝ) := ⟨(R ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hR)⟩
    have he' : t = s := Subtype.ext he
    have hh : (fun r : Ioi (0 : ℝ) => ‖spinEnergyResponse r.property hC‖) t ≤ L := (hnorm R hR).2
    rwa [he'] at hh
  · intro y hy
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hnorm R hR).1.trans (hy ⟨⟨(R ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hR)⟩, rfl⟩)

end Phi44.Proofs.MobLim
