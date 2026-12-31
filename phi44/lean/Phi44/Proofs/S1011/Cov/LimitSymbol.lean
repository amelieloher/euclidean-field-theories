module

public import Phi44.Proofs.S1011.Cov.LocalizeAlias
public import Phi44.Proofs.S1011.Cov.CenteredAliases

/-! The almost-everywhere bound for the alias sum `e.limsym` at paper line 3088. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Filter Set
open scoped ENNReal

private theorem torusBlockWeight_real {s : ℕ} [NeZero s] (hs : Odd s) (p : Fin 4 → ℝ) :
    covariance_torusBlockWeight s (covariance_momentumQuotient p) =
      (∏ i, aliasFactor s (p i)) ^ 2 := by
  have he : aliasMomentum s (s • p) (0 : Fin 4 → Fin s) = p := by
    funext i
    have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    simp only [aliasMomentum, Pi.smul_apply, Pi.zero_apply, Fin.val_zero, Nat.cast_zero,
      mul_zero, add_zero, nsmul_eq_mul, mul_div_cancel_left₀ _ hs']
  rw [← he, covariance_torusBlockWeight_eval s hs, aliasF, he]

private theorem centeredAlias_fold {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → ZMod s) :
    s • covariance_momentumQuotient (covariance_centeredAlias s q k) =
      covariance_momentumQuotient q := by
  rw [← covariance_momentumQuotient_nsmul]
  funext i
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  let z := (k i).valMinAbs
  have he : ((s : ℝ) * ((q i + 2 * Real.pi * (z : ℝ)) / s)) / (2 * Real.pi) =
      q i / (2 * Real.pi) + (z : ℝ) := by
    rw [mul_div_cancel₀ _ hs]
    field_simp [Real.pi_ne_zero]
  simp only [covariance_momentumQuotient, Pi.smul_apply, nsmul_eq_mul]
  change (((s : ℝ) * ((q i + 2 * Real.pi * (z : ℝ)) / s) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
    ((q i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  rw [he, QuotientAddGroup.mk_add]
  have hz : (((z : ℝ)) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨z, by simp⟩
  rw [hz, add_zero]

/-- Pull the coarse alias estimate back to a real Brillouin zone, where the
aliases can be enumerated using centered residues. -/
public theorem covariance_centered_limit_symbol {s : ℕ} [NeZero s] (hs : Odd s) {δ ν A : ℝ}
    (_hδ : 0 < δ) (_hν : 0 < ν)
    {G : (Fin 4 → ℝ) → ℝ} {H : UnitAddTorus (Fin 4) → ℝ} (hHm : Measurable H)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p)
    (h : ∀ᵐ q, δ < covariance_torusDispersion q →
      |(s : ℝ) ^ 2 * covariance_aliasAverage s (covariance_fine_residual s δ ν H) q| ≤ A) :
    ∀ᵐ q ∂volume.restrict brillouinZone, δ < omegaSymbol q →
      |(s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → ZMod s,
        let p := covariance_centeredAlias s q k
        let B := 1 - omegaSymbol p / 64
        levelsAliasShape s q (covariance_centeredIndex k) ^ 2 *
          (B ^ 2 * G p + B / 64 - B / (ν * omegaSymbol p))| ≤ A := by
  let R := covariance_fine_residual s δ ν H
  have hRm : Measurable R := by
    have hω := covariance_torusDispersion.continuous.measurable
    have hB := covariance_torusSmoothing.continuous.measurable
    have hF := (covariance_torusBlockWeight s).continuous.measurable
    exact hF.mul ((((hB.pow_const 2).mul hHm).add (hB.div_const _)).sub
      ((measurable_const.mul hB).div (measurable_const.mul (measurable_const.max
        (measurable_const.mul hω)))))
  have hm : MeasurableSet {q | |(s : ℝ) ^ 2 * covariance_aliasAverage s R q| ≤ A} := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_const (a := (s : ℝ) ^ 2)).mul
      (covariance_aliasAverage_measurable s hRm))) (measurable_const (a := A))
  have hm' := measurableSet_lt (measurable_const (a := δ)) covariance_torusDispersion.continuous.measurable
  have hsmeas : MeasurableSet {q | δ < covariance_torusDispersion q →
      |(s : ℝ) ^ 2 * covariance_aliasAverage s R q| ≤ A} := by
    simpa only [Set.compl_ofPred, Set.ofPred_or, imp_iff_not_or] using hm'.compl.union hm
  have hp := (covariance_ae_quotient_iff hsmeas).mp h
  have hall : ∀ᵐ q ∂volume.restrict brillouinZone, ∀ k : Fin 4 → ZMod s,
      covariance_centeredAlias s q k ∈ brillouinZone →
      H (covariance_momentumQuotient (covariance_centeredAlias s q k)) = G (covariance_centeredAlias s q k) := by
    have he' := (ae_restrict_iff' (s := brillouinZone) measurableSet_Icc).mp he
    rw [ae_all_iff]
    intro k
    exact ae_restrict_of_ae ((covariance_centeredAlias_quasiMeasurePreserving k).ae he')
  filter_upwards [hp, hall, ae_restrict_mem (s := brillouinZone) measurableSet_Icc] with q hq hallq hmem hqδ
  replace hq := hq (by simpa only [covariance_torusDispersion_eval] using hqδ)
  have hs₀ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hscale : (s : ℝ) ^ 2 * (s : ℝ)⁻¹ ^ 4 = (s : ℝ)⁻¹ ^ 2 := by
    field_simp [hs₀]
  change |(s : ℝ) ^ 2 * covariance_aliasAverage s R (covariance_momentumQuotient q)| ≤ A at hq
  rw [covariance_aliasAverage_centered, ← mul_assoc, hscale] at hq
  refine le_trans (le_of_eq ?_) hq
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  let p := covariance_centeredAlias s q k
  let B := 1 - omegaSymbol p / 64
  have hd : δ ≤ (s : ℝ) ^ 2 * omegaSymbol p := by
    have hh := covariance_torusDispersion_fold_le s (covariance_momentumQuotient p)
    rw [centeredAlias_fold q k, covariance_torusDispersion_eval, covariance_torusDispersion_eval] at hh
    exact hqδ.le.trans hh
  have he' := hallq k (covariance_centeredAlias_mem_zone hs hmem k)
  change levelsAliasShape s q (covariance_centeredIndex k) ^ 2 *
    (B ^ 2 * G p + B / 64 - B / (ν * omegaSymbol p)) =
      covariance_fine_residual s δ ν H (covariance_momentumQuotient p)
  unfold covariance_fine_residual
  rw [covariance_torusSmoothing_eval, covariance_torusDispersion_eval, torusBlockWeight_real hs,
    max_eq_right hd, he']
  have heq : (s : ℝ) ^ 2 * B / (ν * ((s : ℝ) ^ 2 * omegaSymbol p)) = B / (ν * omegaSymbol p) := by
    rw [show ν * ((s : ℝ) ^ 2 * omegaSymbol p) = (s : ℝ) ^ 2 * (ν * omegaSymbol p) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hs₀)]
  change levelsAliasShape s q (covariance_centeredIndex k) ^ 2 *
    (B ^ 2 * G p + B / 64 - B / (ν * omegaSymbol p)) =
      (∏ i, aliasFactor s (p i)) ^ 2 * (B ^ 2 * G p + B / 64 -
        (s : ℝ) ^ 2 * B / (ν * ((s : ℝ) ^ 2 * omegaSymbol p)))
  rw [heq]
  rfl

end Phi44.Proofs
