module

public import SigmaModel.Proofs.FieldLimit.WeightCovariance.CellCovariance
public import SigmaModel.Proofs.FieldLimit.WeightCovariance.ProfileBounds
public import SigmaModel.Proofs.FieldLimit.Weights.Localization

/-! # FieldWeightCovariance (L7942, L7964)

The cell mean covariance differs from the profile product by two first-order
cell errors. The mass-preserving localization contributes a tail of order m⁻².
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace FieldWeightCovariance

private theorem localized_jet_bound {C : ℝ} (hC : 0 < C) {f F : E2 → ℝ}
    (hf : fieldJet 1 f < ⊤)
    (hF : fieldJet 1 F ≤ ENNReal.ofReal C * fieldJet 1 f) :
    fieldJet 1 F < ⊤ ∧ (fieldJet 1 F).toReal ≤ C * (fieldJet 1 f).toReal := by
  have hfin : ENNReal.ofReal C * fieldJet 1 f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne
  exact ⟨hF.trans_lt hfin.lt_top, by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using
      ENNReal.toReal_mono hfin hF⟩

private theorem integral_product_difference {f g F G : E2 → ℝ} {A B : ℝ}
    (hfg : Integrable (fun x => f x * g x)) (hFG : Integrable (fun x => F x * G x))
    (hf : Integrable (fun x => F x - f x)) (hg : Integrable (fun x => G x - g x))
    (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |G x| ≤ B) :
    |(∫ x, F x * G x) - ∫ x, f x * g x| ≤
      B * (∫ x, |F x - f x|) + A * (∫ x, |G x - g x|) := by
  rw [← integral_sub hFG hfg]
  calc
    _ ≤ ∫ x, |F x * G x - f x * g x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, (B * |F x - f x| + A * |G x - g x|) := by
      refine integral_mono (hFG.sub hfg).abs
        ((hf.abs.const_mul B).add (hg.abs.const_mul A)) fun x => ?_
      have he : F x * G x - f x * g x =
          G x * (F x - f x) + f x * (G x - g x) := by ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hA x) (abs_nonneg _))
    _ = _ := by rw [integral_add (hf.abs.const_mul B) (hg.abs.const_mul A),
      integral_const_mul, integral_const_mul]

private theorem zero_profile {f : E2 → ℝ} (hj : fieldJet 1 f < ⊤)
    (h0 : (fieldJet 1 f).toReal = 0) : f = 0 := by
  ext x
  have h := (first_jet_bounds hj x).1
  rw [h0, zero_div] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end FieldWeightCovariance

open FieldWeightCovariance in
theorem FieldWeightCovariance.proof : FieldWeightCovariance.Stmt := by
  intro ζ h hζ hh
  obtain ⟨D, hD, hloc⟩ := FieldLocalization.proof ζ h hζ hh 1
  obtain ⟨K, hK, hcontrol⟩ := profile_controls
  obtain ⟨J, hJ, htail⟩ := localization_tail
  obtain ⟨P, hP, hgrid⟩ := Bg.Cell.grid_covariance_bilinear
  refine ⟨P * K * D ^ 2 + J * (D + 1), by positivity, ?_⟩
  intro m hm f g hf hg hjf hjg w v
  let A := (fieldJet 1 f).toReal
  let B := (fieldJet 1 g).toReal
  let F := fieldLocalize ζ h m f
  let G := fieldLocalize ζ h m g
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hm₀ : 0 < m := by linarith
  obtain ⟨hfi, hfb, _, _⟩ := hcontrol f hf hjf A le_rfl
  obtain ⟨_, hgb, _, _⟩ := hcontrol g hg hjg B le_rfl
  have hfg : Integrable (fun x => f x * g x) :=
    hfi.mul_bdd hg.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hgb x)
  refine ⟨hfg, ?_⟩
  change |m ^ 2 * (∑' z, w z * v z) - ∫ x, f x * g x| ≤
    (P * K * D ^ 2 + J * (D + 1)) * A * B / m ^ 2
  by_cases hAz : A = 0
  · have hz : f = 0 := zero_profile hjf hAz
    have hw : w = 0 := by
      funext z
      simp [w, hz, fieldWeight, Bg.cellMass, fieldLocalize]
    simp [hw, hz, hAz]
  by_cases hBz : B = 0
  · have hz : g = 0 := zero_profile hjg hBz
    have hv : v = 0 := by
      funext z
      simp [v, hz, fieldWeight, Bg.cellMass, fieldLocalize]
    simp [hv, hz, hBz]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
  obtain ⟨_, _, hF, _, _, _, hFj, _⟩ := hloc m hm f hf hjf
  obtain ⟨_, _, hG, _, _, _, hGj, _⟩ := hloc m hm g hg hjg
  obtain ⟨hFfin, hFA⟩ := localized_jet_bound hD hjf hFj
  obtain ⟨hGfin, hGB⟩ := localized_jet_bound hD hjg hGj
  obtain ⟨hFi, _, hFdi, hFde⟩ := hcontrol F hF hFfin (D * A) hFA
  obtain ⟨_, hGb, hGdi, hGde⟩ := hcontrol G hG hGfin (D * B) hGB
  have hFG : Integrable (fun x => F x * G x) :=
    hFi.mul_bdd hG.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hGb x)
  have hcell := hgrid F G hF hG hFG hFdi hGdi (D * A) (D * B) K
    (mul_pos hD hApos) (mul_pos hD hBpos) hK.le hFde hGde 0 m⁻¹ (inv_pos.mpr hm₀)
  have hcell' : |m ^ 2 * (∑' z, w z * v z) - ∫ x, F x * G x| ≤
      P * K * D ^ 2 * A * B / m ^ 2 := by
    change |m ^ 2 * (∑' z, Bg.cellMass F 0 m⁻¹ z * Bg.cellMass G 0 m⁻¹ z) -
      ∫ x, F x * G x| ≤ _
    rw [inv_pow, div_inv_eq_mul, mul_comm (∑' z, Bg.cellMass F 0 m⁻¹ z *
      Bg.cellMass G 0 m⁻¹ z)] at hcell
    refine hcell.trans_eq ?_
    ring
  obtain ⟨hfd, hft⟩ := htail ζ h hζ hh m hm f hf.continuous hjf
  obtain ⟨hgd, hgt⟩ := htail ζ h hζ hh m hm g hg.continuous hjg
  have hdiff : |(∫ x, F x * G x) - ∫ x, f x * g x| ≤ J * (D + 1) * A * B / m ^ 2 := by
    calc
      _ ≤ D * B * (∫ x, |F x - f x|) + A * (∫ x, |G x - g x|) :=
        integral_product_difference hfg hFG hfd hgd hfb hGb
      _ ≤ D * B * (J * A / m ^ 2) + A * (J * B / m ^ 2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |m ^ 2 * (∑' z, w z * v z) - ∫ x, F x * G x| +
        |(∫ x, F x * G x) - ∫ x, f x * g x| := by
      rw [← sub_add_sub_cancel (m ^ 2 * ∑' z, w z * v z)
        (∫ x, F x * G x) (∫ x, f x * g x)]
      exact abs_add_le _ _
    _ ≤ _ := (add_le_add hcell' hdiff).trans_eq (by ring)

end SigmaModel
