module

public import Phi44.Proofs.P1.MobLim.KernelFourier
public import Phi44.Proofs.P1.MobLim.ComplexSequence
import Phi44.Proofs.P1.MobLim.MultiplierNorm
import Phi44.Proofs.S1011.Cov.TorusDensity
import Mathlib.Analysis.Convex.Topology

/-!
# Norms of differences of Fourier multipliers

On the compact Brillouin zone a continuous representative of a multiplier
has maximum absolute value equal to the operator norm.
-/

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Topology

namespace Phi44.Proofs.BL

private theorem eq_of_complexSequence {A B : MobLim.ComplexEll2 →L[ℂ] MobLim.ComplexEll2}
    (h : ∀ u : Ell2, A (MobLim.complexSequence u) = B (MobLim.complexSequence u)) : A = B := by
  ext u : 1
  let r : Ell2 := ⟨fun x => (u x).re, u.property.mono' fun _ => Complex.abs_re_le_norm _⟩
  let i : Ell2 := ⟨fun x => (u x).im, u.property.mono' fun _ => Complex.abs_im_le_norm _⟩
  have he : u = MobLim.complexSequence r + Complex.I • MobLim.complexSequence i := by
    ext x
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MobLim.complexSequence_apply, mul_comm Complex.I] using (Complex.re_add_im (u x)).symm
  rw [he, map_add, map_add, map_smul, map_smul, h, h]

private theorem complexify_sub_smul (A B : Ell2 →L[ℝ] Ell2) (c : ℝ) :
    MobLim.complexify (c • (A - B)) =
      (c : ℂ) • (MobLim.complexify A - MobLim.complexify B) := by
  apply eq_of_complexSequence
  intro u
  rw [MobLim.complexify_real, smul_apply, sub_apply,
    smul_apply, sub_apply, MobLim.complexify_real, MobLim.complexify_real]
  simp only [← MobLim.complexSequenceMap_apply, map_smul, map_sub]
  rfl

private noncomputable def conjugateFourier (A : MobLim.ComplexEll2 →L[ℂ] MobLim.ComplexEll2) :
    MobLim.FourierL2 (Fin 4) →L[ℂ] MobLim.FourierL2 (Fin 4) :=
  MobLim.latticeFourierIso.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp MobLim.latticeFourierIso.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem norm_conjugateFourier (A : MobLim.ComplexEll2 →L[ℂ] MobLim.ComplexEll2) :
    ‖conjugateFourier A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro w
    change ‖MobLim.latticeFourierIso (A (MobLim.latticeFourierIso.symm w))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (MobLim.latticeFourierIso.symm w)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have hu := (conjugateFourier A).le_opNorm (MobLim.latticeFourierIso u)
    change ‖MobLim.latticeFourierIso (A (MobLim.latticeFourierIso.symm (MobLim.latticeFourierIso u)))‖ ≤ _ at hu
    simpa only [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply] using hu

private theorem zone_nonempty_interior : (interior brillouinZone).Nonempty := by
  refine ⟨0, ?_⟩
  apply mem_interior_iff_mem_nhds.2
  have hh (i : Fin 4) : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), p i ∈ Icc (-Real.pi) Real.pi :=
    (continuous_apply i).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
  exact (eventually_all.2 hh).mono fun _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩

private theorem le_on_zone_of_ae {f : (Fin 4 → ℝ) → ℝ} (hf : Continuous f) {L : ℝ}
    (h : ∀ᵐ p ∂volume.restrict brillouinZone, f p ≤ L) :
    ∀ p ∈ brillouinZone, f p ≤ L := by
  have hclosed : IsClosed {p | f p ≤ L} := isClosed_le hf continuous_const
  have hin : interior brillouinZone ⊆ {p | f p ≤ L} := by
    intro p hp
    by_contra! hbad
    let O := {q | L < f q} ∩ interior brillouinZone
    have ho : IsOpen O := (isOpen_lt continuous_const hf).inter isOpen_interior
    have hnull : (volume.restrict brillouinZone) {q | L < f q} = 0 := by
      simpa only [not_le] using (ae_iff.mp h)
    have hsub : O ⊆ brillouinZone := inter_subset_right.trans interior_subset
    have he : volume O = (volume.restrict brillouinZone) O := by
      rw [Measure.restrict_apply ho.measurableSet, inter_eq_left.mpr hsub]
    have hpos : 0 < volume O := ho.measure_pos volume ⟨p, show L < f p from lt_of_not_ge hbad, hp⟩
    rw [he] at hpos
    exact hpos.not_ge ((measure_mono (inter_subset_left : O ⊆ {q | L < f q})).trans_eq hnull)
  have hc : Convex ℝ brillouinZone := convex_Icc _ _
  have hz : IsClosed brillouinZone := isClosed_Icc
  have he := hc.closure_interior_eq_closure_of_nonempty_interior zone_nonempty_interior
  rw [hz.closure_eq] at he
  exact he ▸ closure_minimal hin hclosed

public theorem difference_norm_bounds
    (A B : Ell2 →L[ℝ] Ell2) (a b : MobLim.FourierL2 (Fin 4))
    (ha : ∀ u : MobLim.ComplexEll2,
      MobLim.latticeFourierIso (MobLim.complexify A u) =ᵐ[MobLim.fourierHaar (Fin 4)]
        fun p => a p * MobLim.latticeFourierIso u p)
    (hb : ∀ u : MobLim.ComplexEll2,
      MobLim.latticeFourierIso (MobLim.complexify B u) =ᵐ[MobLim.fourierHaar (Fin 4)]
        fun p => b p * MobLim.latticeFourierIso u p)
    {α β : (Fin 4 → ℝ) → ℝ}
    (hα : ∀ᵐ p ∂volume.restrict brillouinZone,
      a (covariance_momentumQuotient p) = (α p : ℂ))
    (hβ : ∀ᵐ p ∂volume.restrict brillouinZone,
      b (covariance_momentumQuotient p) = (β p : ℂ))
    (c : ℝ) (hf : Continuous fun p => c * (α p - β p)) :
    (∀ p ∈ brillouinZone, |c * (α p - β p)| ≤ ‖c • (A - B)‖) ∧
    ∀ L ≥ 0, (∀ p ∈ brillouinZone, |c * (α p - β p)| ≤ L) → ‖c • (A - B)‖ ≤ L := by
  let F := conjugateFourier (MobLim.complexify (c • (A - B)))
  let m (q : UnitAddTorus (Fin 4)) := (c : ℂ) * (a q - b q)
  let instBLFourierFinite : IsFiniteMeasure (MobLim.fourierHaar (Fin 4)) := by
    rw [MobLim.fourierHaar_eq_volume]
    infer_instance
  have hm : Measurable m := measurable_const.mul
    ((Lp.stronglyMeasurable a).measurable.sub (Lp.stronglyMeasurable b).measurable)
  have hF (w : MobLim.FourierL2 (Fin 4)) : F w =ᵐ[MobLim.fourierHaar (Fin 4)] fun q => m q * w q := by
    let u := MobLim.latticeFourierIso.symm w
    let U := MobLim.latticeFourierIso (MobLim.complexify A u)
    let V := MobLim.latticeFourierIso (MobLim.complexify B u)
    change MobLim.latticeFourierIso (MobLim.complexify (c • (A - B)) u) =ᵐ[_] _
    rw [complexify_sub_smul, smul_apply, sub_apply, map_smul, map_sub]
    change (↑↑((c : ℂ) • (U - V))) =ᵐ[_] _
    have hu : MobLim.latticeFourierIso u = w := LinearIsometryEquiv.apply_symm_apply _ _
    filter_upwards [ha u, hb u, Lp.coeFn_smul (c : ℂ) (U - V), Lp.coeFn_sub U V] with q hqa hqb hqs hqd
    rw [hu] at hqa hqb
    rw [hqs, Pi.smul_apply, hqd, Pi.sub_apply, show U q = _ from hqa, show V q = _ from hqb,
      smul_eq_mul, show m q = (c : ℂ) * (a q - b q) from rfl, mul_assoc, sub_mul]
  have hnorm : ‖F‖ = ‖c • (A - B)‖ :=
    (norm_conjugateFourier _).trans (MobLim.norm_complexify _)
  have hme : ∀ᵐ p ∂volume.restrict brillouinZone,
      ‖m (covariance_momentumQuotient p)‖ = |c * (α p - β p)| := by
    filter_upwards [hα, hβ] with p hp hq
    rw [show m _ = (c : ℂ) * (a (covariance_momentumQuotient p) - b (covariance_momentumQuotient p)) from rfl,
      hp, hq, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · apply le_on_zone_of_ae hf.abs
    filter_upwards [MobLim.ae_from_momentum_quotient (MobLim.multiplier_ae_le_opNorm F m hm hF), hme]
      with p hp he
    rwa [he, hnorm] at hp
  · intro L hL h
    rw [← hnorm]
    apply MobLim.multiplier_opNorm_le F m hF hL
    rw [MobLim.fourierHaar_eq_volume]
    apply (covariance_ae_quotient_iff (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [hme, ae_restrict_mem (μ := volume) (measurableSet_Icc (α := Fin 4 → ℝ))] with p hp hzone
    rw [hp]
    exact h p hzone

end Phi44.Proofs.BL
