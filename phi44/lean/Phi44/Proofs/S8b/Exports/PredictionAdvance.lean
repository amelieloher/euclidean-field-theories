module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.PredictionStep
import Phi44.Proofs.S8b.Exports.Momentum
public import Phi44.Defs.S12.Chain
import Phi44.Proofs.S1011.Cov.BlockProduct

/-! Transfer one prediction estimate from the fine side of a step to
the next retained level, paper lines 2666–2670. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ContDiff

/-- Enlarging the derivative coefficient preserves the odd-observable bound. -/
public theorem exports_odd_observable_mono {N : ℕ} [NeZero N] {j : TorusSite N}
    {r K L : ℝ} {F : TorusField N → ℂ} (h : IsOddObservable j r 1 K F) (hle : K ≤ L) :
    IsOddObservable j r 1 L F := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun φ xs => (h.2.2.2 φ xs).trans ?_⟩
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
  unfold envGrowth
  exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity

private theorem exports_transport_odd_data {N P : ℕ} [NeZero N] [NeZero P] (e : N = P)
    (j : TorusSite N) (F U : TorusField N → ℂ) (c : ℂ) (r K : ℝ)
    (hf : F = c • wave j + U) (hu : IsOddObservable j r 1 K U) (hd : fderiv ℝ U 0 = 0) :
    transportFun e F = c • wave (castSite e j) + transportFun e U ∧
      IsOddObservable (castSite e j) r 1 K (transportFun e U) ∧
      fderiv ℝ (transportFun e U) 0 = 0 := by
  subst P
  exact ⟨hf, hu, hd⟩

private theorem exports_fold_castSite {N P L : ℕ} (e : N = P) (j : TorusSite N) :
    (foldMomentum (castSite e j) : TorusSite L) = foldMomentum j := by
  subst P
  rfl

/-- Apply the local odd-observable estimate to the remainder and the
linear-step estimate to the jet. -/
public theorem exports_prediction_advance {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g r K P A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (m : ℕ) (hm : m + 1 ≤ M)
    (p : TorusSite (levelSide Q b M 0)) :
    let N := levelSide Q b M (m + 1)
    let e := levelSide_succ Q b M m hm
    let j : TorusSite (levelSide Q b M m) := foldMomentum p
    let q := castSite e j
    let H := stepEnergy b Q M mass g m
    let F := predict b Q M mass g (wave p) m
    ∀ (c : ℂ) (U : TorusField (levelSide Q b M m) → ℂ),
      F = c • wave j + U →
      IsOddObservable j (r / 2) 1 K U → fderiv ℝ U 0 = 0 →
      IsRegularEnergy H →
      (∀ φ, Integrable (transportFun e F) (conditionalLaw b H φ)) →
      (∀ (V : TorusField (b * N) → ℂ), IsOddObservable q (r / 2) 1 K V → fderiv ℝ V 0 = 0 →
        (∀ φ, Integrable V (conditionalLaw b H φ)) ∧
          IsOddObservable (foldMomentum q : TorusSite N) (r / 2) 1 P (condExpStep b H V)) →
      ContDiff ℝ ∞ (condExpStep b H (wave q)) →
      (∀ φ xs, ‖derivEntryC 3 (condExpStep b H (wave q)) φ xs‖ ≤
        A * (((b * N : ℕ) : ℝ) ^ 2)⁻¹ * envGrowth (2 * r) 1 xs φ) →
      IsOddObservable (foldMomentum p : TorusSite N) (r / 2) 1 (P + ‖c‖ * A)
        (predict b Q M mass g (wave p) (m + 1)) := by
  intro N e j q H F c U hF hU hd hH hFi hOdd hW hD
  obtain ⟨he, hu, hd'⟩ := exports_transport_odd_data e j F U c (r / 2) K hF hU hd
  obtain ⟨hi, hOdd'⟩ := hOdd (transportFun e U) hu hd'
  have hf : (foldMomentum q : TorusSite N) = foldMomentum p := by
    calc
      _ = foldMomentum j := exports_fold_castSite e j
      _ = _ := exports_foldMomentum_foldMomentum
        (show N ∣ levelSide Q b M m from ⟨b, e.trans (Nat.mul_comm b N)⟩)
        (show levelSide Q b M m ∣ levelSide Q b M 0 from
          ⟨b ^ m, (covariance_levelSide_split b Q M m (by omega)).trans (Nat.mul_comm _ _)⟩) p
  have hp : predict b Q M mass g (wave p) (m + 1) = condExpStep b H (transportFun e F) := by
    rw [predict, dite_eq_left hm]
  rw [hp, ← hf]
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_add] at he
    simpa only [he, hc, norm_zero, zero_mul, add_zero] using hOdd'
  · have hy (φ) : Integrable (wave q) (conditionalLaw b H φ) := by
      have hh := (hFi φ).sub (hi φ)
      rw [he, add_sub_cancel_right] at hh
      have hh' := hh.const_mul c⁻¹
      exact hh'.congr (ae_of_all _ fun ψ => by
        change c⁻¹ * (c * wave q ψ) = wave q ψ
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
    exact exports_prediction_step_bound hH q hr hA he hi hy hOdd' hW hD

end Phi44.Proofs
