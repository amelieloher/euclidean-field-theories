module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
import Phi44Eps.Proofs.Foundations.ItoMean.Formula
import Phi44Eps.Proofs.Foundations.ItoMean.Gaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Itô's formula for means

Proof of `ItoMean.Stmt` (paper e.src.transfer, line 3198). The process `Z` is replaced by a version that is continuous for every sample; its increments and moments are those
required by `ItoData`, and `ItoData.formula` applies. No stochastic integral is used.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Phi44Eps.Proofs

namespace MeanIto

variable {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem of_normalised {J : Set ι} {X : ι → Ω → E} {c : ι → ℝ} {B : ℝ} (h : BddMoments P J fun i ω => (c i)⁻¹ • X i ω) (hc : ∀ i ∈ J, 0 < c i ∧ c i ≤ B)
    (mX : ∀ i ∈ J, AEStronglyMeasurable (X i) P) : BddMoments P J X := by
  refine ((h.npow 1).const_mul B).mono mX fun i hi => ae_of_all _ fun ω => ?_
  obtain ⟨h0, h1⟩ := hc i hi
  have hB : 0 ≤ B := h0.le.trans h1
  rw [pow_one, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← div_eq_mul_inv]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div h0).2 h1)

omit [NormedSpace ℝ E] in
private theorem extend_zero [IsProbabilityMeasure P] {T : ℝ} {X : ℝ → Ω → E} (h : BddMoments P (Ioc 0 T) X) (h0 : ∀ ω, X 0 ω = 0) : BddMoments P (Icc 0 T) X := by
  intro p
  obtain ⟨K, hK⟩ := h p
  refine ⟨max K 1, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp only [h0, norm_zero]
    refine ⟨integrable_const _, ?_⟩
    simpa using Or.inr (pow_le_one₀ (n := p) le_rfl zero_le_one)
  · exact ⟨(hK t ⟨ht0, ht.2⟩).1, (hK t ⟨ht0, ht.2⟩).2.trans (le_max_left _ _)⟩

end MeanIto

open MeanIto

/-- **Itô's formula for means.** -/
public theorem itoMean : Phi44Eps.ItoMean.Stmt := by
  intro X _ _ Ω m P _ 𝓕 T S M Z β G Gt G₁ G₂ hT hS hM hmeas mβ hmom hpath hder hcT hc₁ hc₂ hgr
  obtain ⟨C, p, hgr⟩ := hgr
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hgr 0 h0 0).1
  have mZ (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (Z t) := (hmeas t ht).1.mono (𝓕.le t) le_rfl
  have mM (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (M t) := noise_measurable hM ht
  -- the exceptional set
  obtain ⟨N, hBN, mN, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 hpath)
  have hgood (ω : Ω) (hω : ω ∉ N) : IntervalIntegrable (fun s => β s ω) volume 0 T ∧ ∀ t ∈ Icc 0 T, Z t ω = Z 0 ω + (∫ s in (0 : ℝ)..t, β s ω) + M t ω := by
    by_contra h
    exact hω (hBN h)
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  let Z' : ℝ → Ω → X → ℝ := fun t => Nᶜ.indicator (Z (projIcc 0 T hT t))
  have hZ' (t : ℝ) (ht : t ∈ Icc 0 T) (ω : Ω) (hω : ω ∉ N) : Z' t ω = Z t ω := by
    simp only [Z', indicator_of_mem (mem_compl hω), projIcc_of_mem hT ht]
  have hZae (t : ℝ) (ht : t ∈ Icc 0 T) : Z' t =ᵐ[P] Z t := hNae.mono fun ω hω => hZ' t ht ω hω
  have mZ' (t : ℝ) : Measurable (Z' t) := (mZ _ (projIcc 0 T hT t).2).indicator mN.compl
  have cZ' (ω : Ω) : Continuous fun t => Z' t ω := by
    by_cases hω : ω ∈ N
    · have : (fun t => Z' t ω) = fun _ => 0 := funext fun t => indicator_of_notMem (notMem_compl_iff.2 hω) _
      rw [this]
      exact continuous_const
    · obtain ⟨hi, hz⟩ := hgood ω hω
      have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, β s ω) (Icc 0 T) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
        rwa [uIcc_of_le hT] at h
      have hc : ContinuousOn (fun t => Z t ω) (Icc 0 T) := ((continuousOn_const.add hprim).add (hM.continuous ω)).congr hz
      have : (fun t => Z' t ω) = fun t => Z (projIcc 0 T hT t) ω := funext fun t => indicator_of_mem (mem_compl hω) _
      rw [this]
      exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 T hT t).2
  have hintβ : ∀ᵐ ω ∂P, IntervalIntegrable (fun s => β s ω) volume 0 T := hpath.mono fun _ h => h.1
  have momβ : BddMoments P (Icc 0 T) β := fun q => (hmom q).2
  have momZ' : BddMoments P (Icc 0 T) Z' := by
    have hpair (t : ℝ) (ht : t ∈ Ioc 0 T) : ((0 : ℝ), t) ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T} := ⟨le_rfl, ht.1, ht.2⟩
    have mr (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ω => ∫ s in (0 : ℝ)..t, β s ω) P := by
      simp only [intervalIntegral.integral_of_le ht.1]
      exact (mβ.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).aestronglyMeasurable
    have mg (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ω => M t ω - M 0 ω) P := ((mM t ht).sub (mM 0 h0)).aestronglyMeasurable
    have b0 : BddMoments P (Icc 0 T) fun _ : ℝ => Z 0 := fun q => ⟨_, fun _ _ => ⟨(hmom q).1, le_rfl⟩⟩
    have br : BddMoments P (Icc 0 T) fun t ω => ∫ s in (0 : ℝ)..t, β s ω :=
      extend_zero (of_normalised (c := fun t : ℝ => t - 0) (B := T) ((bddMoments_integral mβ momβ hintβ).comp (f := fun t : ℝ => ((0 : ℝ), t)) hpair)
        (fun t ht => ⟨by simpa using ht.1, by simpa using ht.2⟩) fun t ht => mr t ⟨ht.1.le, ht.2⟩) fun ω => intervalIntegral.integral_same
    have bg : BddMoments P (Icc 0 T) fun t ω => M t ω - M 0 ω :=
      extend_zero (of_normalised (c := fun t : ℝ => √(t - 0)) (B := √T) ((noise_moments hS hM).comp (f := fun t : ℝ => ((0 : ℝ), t)) hpair)
        (fun t ht => ⟨Real.sqrt_pos.2 (by simpa using ht.1), Real.sqrt_le_sqrt (by simpa using ht.2)⟩) fun t ht => mg t ⟨ht.1.le, ht.2⟩) fun ω => sub_self _
    refine ((b0.add br (fun _ _ => (mZ 0 h0).aestronglyMeasurable) mr).add bg (fun t ht => (mZ 0 h0).aestronglyMeasurable.add (mr t ht)) mg).mono
      (fun t _ => (mZ' t).aestronglyMeasurable) fun t ht => hNae.mono fun ω hω => ?_
    rw [hZ' t ht ω hω, (hgood ω hω).2 t ht, hM.zero ω, sub_zero]
  have D : ItoData P T S M Z' β G Gt G₁ G₂ C p :=
    { hT := hT
      contS := hS
      measM := mM
      contM := hM.continuous
      measZ := mZ'
      contZ := cZ'
      measβ := mβ
      intβ := hintβ
      path := hNae.mono fun ω hω s hs t ht => by
        obtain ⟨hi, hz⟩ := hgood ω hω
        have hsub (a : ℝ) (ha : a ∈ Icc 0 T) : IntervalIntegrable (fun s => β s ω) volume 0 a :=
          hi.mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc h0 ha)
        rw [hZ' s hs ω hω, hZ' t ht ω hω, hz s hs, hz t ht, ← intervalIntegral.integral_interval_sub_left (hsub t ht) (hsub s hs)]
        abel
      indep := fun s t hs hst ht => by
        have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
        have h : IndepFun (fun ω => M t ω - M s ω) (Z s) P := (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right (hM.indep s t hs hst ht) (hmeas s hs').1.comap_le)
        exact h.congr (ae_eq_refl _) (hZae s hs').symm
      mean := fun s t hs hst ht x => noise_mean hS hM hs hst ht x
      cov := fun s t hs hst ht x y => noise_cov hS hM hs hst ht x y
      momM := noise_moments hS hM
      momZ := momZ'
      momβ := momβ
      hC := hC
      derivT := fun t ht z => (hder t ht z).1
      deriv₁ := fun t ht z => (hder t ht z).2.1
      deriv₂ := fun t ht z => (hder t ht z).2.2
      contT := hcT
      cont₁ := hc₁
      cont₂ := hc₂
      growT := fun t ht z => (hgr t ht z).1
      grow₁ := fun t ht z => (hgr t ht z).2.1
      grow₂ := fun t ht z => (hgr t ht z).2.2 }
  obtain ⟨hG, hI, hII, hF⟩ := D.formula
  intro I
  have eG (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ω => G t (Z' t ω)) =ᵐ[P] fun ω => G t (Z t ω) := (hZae t ht).mono fun ω h => by simp only [h]
  have eI (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun ω => Gt t (Z' t ω) + G₁ t (Z' t ω) (β t ω) + (∑ x, ∑ y, S t x y * G₂ t (Z' t ω) (Pi.single x 1) (Pi.single y 1)) / 2) =ᵐ[P] I t :=
    (hZae t ht).mono fun ω h => by simp only [h, I]
  refine ⟨(hG T hTT).congr (eG T hTT), (hG 0 h0).congr (eG 0 h0), fun t ht => (hI t ht).congr (eI t ht), hII.congr fun t ht => integral_congr_ae (eI t ?_), ?_⟩
  · rw [uIoc_of_le hT] at ht
    exact ⟨ht.1.le, ht.2⟩
  · rw [← integral_congr_ae (eG T hTT), ← integral_congr_ae (eG 0 h0), hF]
    congr 1
    exact intervalIntegral.integral_congr fun t ht => integral_congr_ae (eI t (by rwa [uIcc_of_le hT] at ht))

end Phi44Eps.Proofs
