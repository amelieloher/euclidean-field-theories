module

public import SigmaModel.Proofs.Mass.One.Truncation
public import SigmaModel.Proofs.Bg.Oper.Reflection.Swap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# One-coordinate norm transfer for lifted tests (L6219–L6239)

The row estimate applies to a fixed lifted array, including arrays crossing a seam.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassSides

private theorem read_as_rows {I : Type*} {n t w k : ℕ}
    (pos : I → Site 0 0) (a : ℤ) (r : I → Fin k)
    (hr : ∀ i, coordInt (pos i).1 = a + (r i).val)
    (F : Config I n → ℝ) :
    massRead (t := t) (w := w) pos F =
      massReadRows a (fun q : Config (Fin k × ZMod w) n =>
        F (fun i => q (r i, (coordInt (pos i).2 : ZMod w)))) := by
  funext q
  unfold massRead massReadRows
  congr 1
  funext i
  rw [hr i]

/-- A nonnegative test on lifted sites contained in k consecutive rows.
The partition function ratio can be bounded by any majorant A. -/
theorem row_lintegral_le {I : Type*} {n t t' u w k : ℕ}
    [NeZero t] [NeZero t'] [NeZero u] [NeZero w]
    (hn : 3 ≤ n) {β A : ℝ} (hβ : 0 < β)
    (ht : 3 ≤ t) (ht' : 3 ≤ t') (hu : 3 ≤ u) (hw : 3 ≤ w)
    (hk : 1 ≤ k) (hkt : k ≤ t) (hkt' : 2 * k ≤ t') (hsum : t' + u = 2 * t)
    (hA : Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
      partitionFn β t w n ≤ A)
    (pos : I → Site 0 0) (a : ℤ) (r : I → Fin k)
    (hr : ∀ i, coordInt (pos i).1 = a + (r i).val)
    {F : Config I n → ℝ} (hF : Measurable F) (hF₀ : ∀ q, 0 ≤ F q) :
    (∫⁻ q, ENNReal.ofReal (massRead pos F q) ∂torusLaw β t w n) ≤
      ENNReal.ofReal A *
        (∫⁻ q, ENNReal.ofReal (massRead pos F q ^ 2) ∂torusLaw β t' w n) ^ (1 / 2 : ℝ) := by
  let V (q : Config (Fin k × ZMod w) n) :=
    F (fun i => q (r i, (coordInt (pos i).2 : ZMod w)))
  have hV : Measurable V :=
    hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [read_as_rows pos a r hr F, read_as_rows pos a r hr F]
  exact (MassOne.proof n hn β hβ t t' u w k ht ht' hu hw hk hkt hkt' hsum
    a V hV (fun q => hF₀ _)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _)

/-- One-coordinate transfer of a real test, doubling its moment order.
The bound is valid also for infinite moments. -/
theorem row_norm_le {I : Type*} {n t t' u w k : ℕ}
    [NeZero t] [NeZero t'] [NeZero u] [NeZero w]
    (hn : 3 ≤ n) {β A : ℝ} (hβ : 0 < β)
    (ht : 3 ≤ t) (ht' : 3 ≤ t') (hu : 3 ≤ u) (hw : 3 ≤ w)
    (hk : 1 ≤ k) (hkt : k ≤ t) (hkt' : 2 * k ≤ t') (hsum : t' + u = 2 * t)
    (hA : Real.sqrt (partitionFn β t' w n * partitionFn β u w n) /
      partitionFn β t w n ≤ A)
    (pos : I → Site 0 0) (a : ℤ) (r : I → Fin k)
    (hr : ∀ i, coordInt (pos i).1 = a + (r i).val)
    {F : Config I n → ℝ} (hF : Measurable F) {p : ℝ} (hp : 0 < p) :
    eLpNorm (massRead pos F) (ENNReal.ofReal p) (torusLaw β t w n) ≤
      (ENNReal.ofReal A) ^ (1 / p) *
        eLpNorm (massRead pos F) (ENNReal.ofReal (2 * p)) (torusLaw β t' w n) := by
  have hp₂ : 0 < 2 * p := by positivity
  have hmeas : Measurable (fun q => |F q| ^ p) := by
    simpa only [Real.norm_eq_abs] using hF.norm.pow_const p
  have hmoment := row_lintegral_le hn hβ ht ht' hu hw hk hkt hkt' hsum hA
    pos a r hr (F := fun q => |F q| ^ p) hmeas
    (fun q => Real.rpow_nonneg (abs_nonneg _) _)
  have hpow₁ (x : ℝ) : ENNReal.ofReal (|x| ^ p) = ‖x‖ₑ ^ p := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hpow₂ (x : ℝ) : ENNReal.ofReal ((|x| ^ p) ^ 2) = ‖x‖ₑ ^ (2 * p) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₂.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [mul_comm]
  simp only [massRead, hpow₁, hpow₂] at hmoment
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal p)
      (by simp [hp]) ENNReal.ofReal_ne_top (measurable_massRead pos hF).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal (2 * p))
      (by simp [hp]) ENNReal.ofReal_ne_top (measurable_massRead pos hF).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hp₂.le]
  have hinv : 0 ≤ 1 / p := by positivity
  have h := ENNReal.rpow_le_rpow hmoment hinv
  rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul] at h
  have he : (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) := by ring
  rw [he] at h
  exact h

/-- Swapping coordinates in the lifted positions and the period preserves the norm. -/
theorem swap_norm {I : Type*} {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 0 < n) (β : ℝ) (pos : I → Site 0 0)
    {F : Config I n → ℝ} (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (massRead pos F) p (torusLaw β t w n) =
      eLpNorm (massRead (fun i => ((pos i).2, (pos i).1)) F) p (torusLaw β w t n) := by
  exact eLpNorm_comp_measurePreserving
    (measurable_massRead (fun i => ((pos i).2, (pos i).1)) hF).aestronglyMeasurable
    (Bg.TorusLawSwap.proof t w n β hn)

end SigmaModel.MassSides
