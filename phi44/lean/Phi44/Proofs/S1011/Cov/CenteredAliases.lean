module

public import Phi44.Proofs.S1011.Cov.AliasHaar
public import Phi44.Proofs.S1011.Cov.TorusDensity
import Phi44.Proofs.S1011.Cov.TorusTests
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
public import Phi44.Proofs.S7.Levels.AliasIndex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The centered representatives of the fine aliases in paper lines 3103–3105. -/

namespace Phi44.Proofs

open MeasureTheory UnitAddTorus Filter Set
open scoped ENNReal

/-- An alias index on the fine torus in its centered integer representative. -/
@[expose] public def covariance_centeredIndex {s : ℕ} (k : Fin 4 → ZMod s) : Site :=
  fun i => (k i).valMinAbs

/-- The fine momentum in the centered Brillouin zone indexed by `k`. -/
@[expose] public noncomputable def covariance_centeredAlias (s : ℕ)
    (q : Fin 4 → ℝ) (k : Fin 4 → ZMod s) : Fin 4 → ℝ :=
  levelsAliasAngle s q (covariance_centeredIndex k)

private theorem centeredIndex_mem {s : ℕ} [NeZero s] (hs : Odd s) (k : Fin 4 → ZMod s) :
    covariance_centeredIndex k ∈ levelsCenteredAliases s := by
  simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc, covariance_centeredIndex]
  intro i
  obtain ⟨hl, hu⟩ := (k i).valMinAbs_mem_Ioc
  obtain ⟨r, hr⟩ := hs
  constructor <;> omega

/-- Centering each index keeps the fine momentum in the Brillouin zone. -/
public theorem covariance_centeredAlias_mem_zone {s : ℕ} [NeZero s] (hs : Odd s)
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinZone) (k : Fin 4 → ZMod s) :
    covariance_centeredAlias s q k ∈ brillouinZone := by
  have h (i : Fin 4) := levels_centeredAlias_angle hs (fun j => abs_le.mpr ⟨hq.1 j, hq.2 j⟩)
    (centeredIndex_mem hs k) i
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

private theorem centeredAlias_quotient {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) (k : Fin 4 → ZMod s) :
    covariance_momentumQuotient (covariance_centeredAlias s q k) =
      covariance_momentumQuotient ((s : ℝ)⁻¹ • q) + covariance_kernelPoint s k := by
  funext i
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have he : (k i).valMinAbs = (k i).val - (if (k i).val ≤ s / 2 then 0 else (s : ℤ)) := by
    have hh := ZMod.val_eq_ite_valMinAbs (k i)
    split_ifs at hh ⊢ <;> omega
  let z : ℤ := if (k i).val ≤ s / 2 then 0 else 1
  have hz : (k i).valMinAbs = (k i).val - (s : ℤ) * z := by
    rw [he]
    split_ifs with h
    · simp [z, h]
    · simp [z, h]
  change (((q i + 2 * Real.pi * ((k i).valMinAbs : ℝ)) / s / (2 * Real.pi) : ℝ) : UnitAddCircle) =
    (((s : ℝ)⁻¹ * q i / (2 * Real.pi) : ℝ) : UnitAddCircle) + (((k i).val / (s : ℝ) : ℝ) : UnitAddCircle)
  have hangle :
      (q i + 2 * Real.pi * ((k i).valMinAbs : ℝ)) / s / (2 * Real.pi) =
        (s : ℝ)⁻¹ * q i / (2 * Real.pi) + (k i).val / (s : ℝ) - (z : ℝ) := by
    rw [hz]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [hangle, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
  have hz0 : ((z : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨z, by simp⟩
  rw [hz0, sub_zero]

/-- The torus alias average written with the centered momentum representatives
used in paper line 3103. -/
public theorem covariance_aliasAverage_centered {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (F : UnitAddTorus (Fin 4) → ℝ) :
    covariance_aliasAverage s F (covariance_momentumQuotient q) =
      (s : ℝ)⁻¹ ^ 4 * ∑ k : Fin 4 → ZMod s,
        F (covariance_momentumQuotient (covariance_centeredAlias s q k)) := by
  have hsc : s • covariance_momentumQuotient ((s : ℝ)⁻¹ • q) = covariance_momentumQuotient q := by
    rw [← covariance_momentumQuotient_nsmul]
    congr 1
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s) : (s : ℝ) ≠ 0), one_mul]
  rw [← hsc, covariance_aliasAverage_fold]
  simp only [centeredAlias_quotient]

/-- A fixed alias sends Lebesgue null sets to null preimages. -/
public theorem covariance_centeredAlias_quasiMeasurePreserving {s : ℕ} [NeZero s]
    (k : Fin 4 → ZMod s) :
    Measure.QuasiMeasurePreserving (fun q => covariance_centeredAlias s q k) volume volume := by
  let w (i : Fin 4) := 2 * Real.pi * ((k i).valMinAbs : ℝ)
  let a := (s : ℝ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne s))
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin 4 → ℝ)) ha).comp
    (measurePreserving_add_right volume w).quasiMeasurePreserving
  have he : (fun q => covariance_centeredAlias s q k) = (fun q => a • q) ∘ (fun q => q + w) := by
    funext q i
    change (q i + w i) / s = (s : ℝ)⁻¹ * (q i + w i)
    rw [div_eq_inv_mul]
  rwa [he]

end Phi44.Proofs
