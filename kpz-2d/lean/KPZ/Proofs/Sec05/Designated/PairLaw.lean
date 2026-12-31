module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Designated.Profile
public import KPZ.Proofs.Sec05.Designated.Gaussian
import KPZ.Proofs.Sec05.ContactSquare.TorusVolume
import KPZ.Proofs.Sec05.Kernel.Coupling

/-!
# Marginals of one outgoing designated pair

The pair density from Step 3 of the proof of Proposition 5.10, before normalization,
has two marginal densities bounded by the doubled heat envelopes times the mass scale.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

/-- Lebesgue measure on one fundamental cell. -/
@[expose] public noncomputable def cellMeasure (l : ℝ≥0∞) : Measure Plane :=
  volume.restrict (cell l)

public instance (l : ℝ≥0∞) : SigmaFinite (cellMeasure l) := by unfold cellMeasure; infer_instance

/-- The factor (b_D) from Step 3 of the proof of Proposition 5.10, with (lambda^2=T). -/
@[expose] public noncomputable def pairScale (η : Mollifier) (d v T D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaFactor η d v D / (T * gammaFactor η d v (Real.sqrt T)))

/-- Unnormalized outgoing law after retaining the Gaussian factor of the
distance between the lifted means. -/
@[expose] public noncomputable def pairLawDensity (η : Mollifier) (l : ℝ≥0∞) (d v T D : ℝ)
    (m p : Plane × Plane) : ℝ≥0∞ :=
  rho η l D (p.1 - p.2) * weight η l d v (Real.sqrt T) (p.1 - p.2) *
    (moments_cellHeat l (2 * T) (p.1 - m.1) * moments_cellHeat l (2 * T) (p.2 - m.2))

public theorem measurable_pairLawDensity (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {d v T D : ℝ} (hD : 0 < D) (m : Plane × Plane) :
    Measurable (pairLawDensity η l d v T D m) := by
  let diff (p : Plane × Plane) := p.1 - p.2
  have hd : Measurable diff := measurable_fst.sub measurable_snd
  let p₁ (p : Plane × Plane) := p.1 - m.1
  let p₂ (p : Plane × Plane) := p.2 - m.2
  have h₁ : Measurable p₁ := measurable_fst.sub_const _
  have h₂ : Measurable p₂ := measurable_snd.sub_const _
  unfold pairLawDensity
  exact (((measurable_rho η hl hD).comp hd).mul ((measurable_weight η l d v _).comp hd)).mul
    (((measurable_cellHeat l _).comp h₁).mul ((measurable_cellHeat l _).comp h₂))

/-- The unnormalized outgoing pair measure. -/
@[expose] public noncomputable def pairLaw (η : Mollifier) (l : ℝ≥0∞) (d v T D : ℝ)
    (m : Plane × Plane) : Measure (Plane × Plane) :=
  ((cellMeasure l).prod (cellMeasure l)).withDensity (pairLawDensity η l d v T D m)

/-- Uniform size of both marginals of the outgoing law. -/
public theorem exists_pair_row_bounds (η : Mollifier) :
    ∃ B H : ℝ≥0∞, B < ⊤ ∧ H < ⊤ ∧ ∀ {l : ℝ≥0∞} {d v T D : ℝ},
      1 ≤ l → l < ⊤ → WeakCoupling η (2 * Real.pi) d v → d ≤ D → D ≤ Real.sqrt T → T ≤ 1 →
      ∀ (m : Plane × Plane) (x : Plane),
        (∫⁻ y, pairLawDensity η l d v T D m (x, y) ∂cellMeasure l) ≤
          B * pairScale η d v T D * moments_cellHeat l (2 * T) (x - m.1) ∧
        (∫⁻ y, pairLawDensity η l d v T D m (y, x) ∂cellMeasure l) ≤
          B * pairScale η d v T D * moments_cellHeat l (2 * T) (x - m.2) ∧
        ∀ z, moments_cellHeat l (2 * T) (x - z) ≤ H / ENNReal.ofReal T := by
  obtain ⟨B, hB, hprof⟩ := exists_profile_integral η
  obtain ⟨H, hH, hgauss⟩ := exists_envelope_bound
  refine ⟨ENNReal.ofReal H * B, ENNReal.ofReal H, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB,
    ENNReal.ofReal_lt_top, ?_⟩
  intro l d v T D hl hlt hw hdD hDT hT₁ m x
  let Γ := gammaFactor η d v
  let r := Real.sqrt T
  have hD := hw.d_pos.trans_le hdD
  have hT := Real.sqrt_pos.mp (hD.trans_le hDT)
  have hr := Real.sqrt_le_one.mpr hT₁
  have hΓ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hgl (z y : Plane) := hgauss hL hT hT₁ (y - z)
  have he : ENNReal.ofReal (H / T) * (B * ENNReal.ofReal (Γ D / Γ r)) =
      (ENNReal.ofReal H * B) * pairScale η d v T D := by
    rw [pairScale]
    change ENNReal.ofReal (H / T) * (B * ENNReal.ofReal (Γ D / Γ r)) =
      (ENNReal.ofReal H * B) * ENNReal.ofReal (Γ D / (T * Γ r))
    calc
      _ = (ENNReal.ofReal H * B) *
          (ENNReal.ofReal (Γ D / Γ r) * ENNReal.ofReal T⁻¹) := by
        rw [div_eq_mul_inv H, ENNReal.ofReal_mul hH.le]
        ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (div_nonneg
          (zero_le_one.trans (KPZ.one_le_gammaFactor hw (hDT.trans hr))) hΓ.le)]
        congr 2
        ring
  have hρL (rev : Bool) : Measurable (fun y =>
      rho η l D (if rev then x - y else y - x) *
        weight η l d v r (if rev then x - y else y - x)) := by
    let ψ (y : Plane) := if rev then x - y else y - x
    have hψ : Measurable ψ := by
      cases rev
      · exact measurable_id.sub_const x
      · exact measurable_const.sub measurable_id
    exact ((measurable_rho η (zero_lt_one.trans_le hl) hD).comp hψ).mul
      ((measurable_weight η l d v r).comp hψ)
  constructor
  · calc
      _ ≤ ∫⁻ y, (moments_cellHeat l (2 * T) (x - m.1) * ENNReal.ofReal (H / T)) *
          (rho η l D (x - y) * weight η l d v r (x - y)) ∂cellMeasure l := by
        apply lintegral_mono
        intro y
        dsimp only [pairLawDensity, Prod.fst, Prod.snd]
        rw [mul_comm (moments_cellHeat l (2 * T) (x - m.1) * ENNReal.ofReal (H / T))]
        gcongr
        exact hgl m.2 y
      _ ≤ _ := by
        have hm : Measurable (fun y => rho η l D (x - y) * weight η l d v r (x - y)) := hρL true
        rw [lintegral_const_mul _ hm]
        have h := mul_le_mul_right (hprof hl hw hdD hDT hr x true)
          (moments_cellHeat l (2 * T) (x - m.1) * ENNReal.ofReal (H / T))
        exact h.trans_eq (by rw [mul_assoc, he, mul_comm])
  constructor
  · calc
      _ ≤ ∫⁻ y, (moments_cellHeat l (2 * T) (x - m.2) * ENNReal.ofReal (H / T)) *
          (rho η l D (y - x) * weight η l d v r (y - x)) ∂cellMeasure l := by
        apply lintegral_mono
        intro y
        dsimp only [pairLawDensity, Prod.fst, Prod.snd]
        rw [mul_comm (moments_cellHeat l (2 * T) (x - m.2) * ENNReal.ofReal (H / T)),
          mul_comm (moments_cellHeat l (2 * T) (y - m.1) : ℝ≥0∞)]
        gcongr
        exact hgl m.1 y
      _ ≤ _ := by
        have hm : Measurable (fun y => rho η l D (y - x) * weight η l d v r (y - x)) := hρL false
        rw [lintegral_const_mul _ hm]
        have h := mul_le_mul_right (hprof hl hw hdD hDT hr x false)
          (moments_cellHeat l (2 * T) (x - m.2) * ENNReal.ofReal (H / T))
        exact h.trans_eq (by rw [mul_assoc, he, mul_comm])
  · intro z
    simpa only [ENNReal.ofReal_div_of_pos hT] using hgl z x

/-- With the row estimates, the pair law has finite mass and the
marginals obey the same bounds when integrated over measurable sets. -/
public theorem pairLaw_marginals {η : Mollifier} {l : ℝ≥0∞} (hl : 0 < l) {d v T D : ℝ}
    (hT : 0 < T) (hD : 0 < D) (m : Plane × Plane) {K : ℝ≥0∞}
    (hrow₁ : ∀ x, (∫⁻ y, pairLawDensity η l d v T D m (x, y) ∂cellMeasure l) ≤
      K * moments_cellHeat l (2 * T) (x - m.1))
    (hrow₂ : ∀ x, (∫⁻ y, pairLawDensity η l d v T D m (y, x) ∂cellMeasure l) ≤
      K * moments_cellHeat l (2 * T) (x - m.2)) :
    pairLaw η l d v T D m univ ≤ K ∧
      (pairLaw η l d v T D m).map Prod.fst ≤ K • (cellMeasure l).withDensity
        (fun x => moments_cellHeat l (2 * T) (x - m.1)) ∧
      (pairLaw η l d v T D m).map Prod.snd ≤ K • (cellMeasure l).withDensity
        (fun x => moments_cellHeat l (2 * T) (x - m.2)) := by
  let μ := cellMeasure l
  let ν := pairLaw η l d v T D m
  let F := pairLawDensity η l d v T D m
  let g (c x : Plane) := moments_cellHeat l (2 * T) (x - c)
  have hF : Measurable F := measurable_pairLawDensity η hl hD m
  have hg (c : Plane) : Measurable (g c) := (measurable_cellHeat l _).comp (measurable_id.sub_const c)
  have hmass (c : Plane) : (∫⁻ x, g c x ∂μ) = 1 :=
    moments_free_rowMass hl (by positivity) c
  have h₁ : ν.map Prod.fst ≤ K • μ.withDensity (g m.1) := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply measurable_fst hS]
    change (μ.prod μ).withDensity F (Prod.fst ⁻¹' S) ≤ (K • μ.withDensity (g m.1)) S
    rw [withDensity_apply _ (measurable_fst hS),
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS]
    rw [show (Prod.fst ⁻¹' S : Set (Plane × Plane)) = S ×ˢ univ by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hF.aemeasurable,
      ← lintegral_const_mul _ (hg m.1)]
    exact lintegral_mono hrow₁
  have h₂ : ν.map Prod.snd ≤ K • μ.withDensity (g m.2) := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply measurable_snd hS]
    change (μ.prod μ).withDensity F (Prod.snd ⁻¹' S) ≤ (K • μ.withDensity (g m.2)) S
    rw [withDensity_apply _ (measurable_snd hS),
      Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS]
    rw [show (Prod.snd ⁻¹' S : Set (Plane × Plane)) = univ ×ˢ S by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hF.aemeasurable,
      ← lintegral_const_mul _ (hg m.2)]
    exact lintegral_mono hrow₂
  have hm := h₁ univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hmass, mul_one] at hm
  exact ⟨hm, h₁, h₂⟩

end KPZ.Designated
