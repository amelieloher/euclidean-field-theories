module

public import Phi44.Defs.S1314.Symbol
public import Phi44.Defs.P1.LatticeOps
import Phi44.Proofs.Foundations.Fnd.Riemann
import Phi44.Proofs.S1011.Cov.RiemannLimit
import Mathlib.MeasureTheory.Group.Measure

/-! Riemann sums on the centered, even grid of the tuned tori at line 3352. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped Topology

private theorem neg_mem_zone {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) :
    -p ∈ brillouinZone := by
  exact ⟨fun i => neg_le_neg (hp.2 i), fun i => by simpa using neg_le_neg (hp.1 i)⟩

private theorem integral_neg_zone (F : (Fin 4 → ℝ) → ℝ) :
    (∫ p in brillouinZone, F (-p)) = ∫ p in brillouinZone, F p := by
  let e := MeasurableEquiv.neg (Fin 4 → ℝ)
  have he : e ⁻¹' brillouinZone = brillouinZone := by
    ext p
    change -p ∈ brillouinZone ↔ p ∈ brillouinZone
    exact ⟨fun h => by simpa only [neg_neg] using neg_mem_zone h, neg_mem_zone⟩
  have hm : (volume.restrict brillouinZone).map e =
      (volume : Measure (Fin 4 → ℝ)).restrict brillouinZone := by
    rw [← he]
    conv_lhs =>
      rw [← Measure.restrict_map e.measurable
        (show MeasurableSet brillouinZone from isClosed_Icc.measurableSet),
        show volume.map e = volume from Measure.map_neg_eq_self volume]
    rw [he]
  exact (integral_map_equiv e F).symm.trans (by rw [hm])

private theorem grid_reindex {n : ℕ} [NeZero n] (hn : Even n)
    (F : (Fin 4 → ℝ) → ℝ) :
    (∑ j : Fin 4 → Fin n, F (fun i => -(-Real.pi + 2 * Real.pi / n * (j i : ℕ)))) =
      ∑ j : TorusSite n, F (torusMomentumBZ j) := by
  obtain ⟨r, hr⟩ := hn
  let e₀ : ZMod n ≃ ZMod n :=
    { toFun := fun x => (r : ZMod n) - x
      invFun := fun x => (r : ZMod n) - x
      left_inv := sub_sub_cancel _
      right_inv := sub_sub_cancel _ }
  let e : (Fin 4 → Fin n) ≃ TorusSite n :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv n).toEquiv.trans e₀
  apply Fintype.sum_equiv e
  intro j
  congr 1
  funext i
  have hj : (j i : ℕ) < n := (j i).isLt
  have hval : (e j i).valMinAbs = (r : ℤ) - (j i : ℕ) := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨?_, ?_⟩
    · change (r : ZMod n) - (ZMod.finEquiv n) (j i) =
        (((r : ℤ) - (j i : ℕ) : ℤ) : ZMod n)
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      congr 1
      apply ZMod.val_injective n
      rw [ZMod.val_natCast_of_lt hj]
      generalize j i = k
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    · have hni : (n : ℤ) = (r : ℤ) + r := by exact_mod_cast hr
      have hji : ((j i : ℕ) : ℤ) < n := by exact_mod_cast hj
      change -(n : ℤ) < ((r : ℤ) - (j i : ℕ)) * 2 ∧
        ((r : ℤ) - (j i : ℕ)) * 2 ≤ n
      omega
  have hnr : (n : ℝ) = (r : ℝ) + r := by exact_mod_cast hr
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [torusMomentumBZ, hval, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  field_simp
  rw [hnr]
  ring

/-- The arithmetic grid with representatives in `(-π, π]` converges
against all continuous tests on the closed Brillouin zone. -/
public theorem coupling_centered_grid_tendsto
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ m in atTop, Even (N m))
    (F : (Fin 4 → ℝ) → ℝ) (hF : ContinuousOn F brillouinZone) :
    Tendsto (fun m => (N m : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (N m), F (torusMomentumBZ j)) atTop
      (𝓝 ((2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, F p)) := by
  have hzone : Icc (fun _ : Fin 4 => -Real.pi) (fun _ => -Real.pi + 2 * Real.pi) =
      brillouinZone := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    rfl
  have hc : ContinuousOn (fun p => F (-p)) (Icc (fun _ : Fin 4 => -Real.pi)
      (fun _ => -Real.pi + 2 * Real.pi)) := by
    rw [hzone]
    exact hF.comp continuous_neg.continuousOn (fun _ hp => neg_mem_zone hp)
  have h := (covariance_grid_riemann_tendsto riemannSumOfCellOscillation
    (fun _ => -Real.pi) (show 0 < 2 * Real.pi by positivity) hc).comp hN
  rw [hzone, integral_neg_zone] at h
  have h' := h.const_mul ((2 * Real.pi)⁻¹ ^ 4)
  apply h'.congr'
  filter_upwards [he] with m hm
  simp only [Function.comp_apply, smul_eq_mul]
  change (2 * Real.pi)⁻¹ ^ 4 * ((2 * Real.pi / (N m : ℝ)) ^ 4 *
    ∑ j : Fin 4 → Fin (N m), F (fun i => -(-Real.pi + 2 * Real.pi / N m * (j i : ℕ)))) = _
  rw [grid_reindex hm F, ← mul_assoc, ← mul_pow, div_eq_mul_inv,
    inv_mul_cancel_left₀ (show 2 * Real.pi ≠ 0 by positivity)]

end Phi44.Proofs
