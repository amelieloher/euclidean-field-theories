module

public import SigmaModel.Proofs.Lift.FlatScore.RotationPullback
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
# Bounds for a smooth trace on a finite spin product
L3888, L3900 and L4016 (LiftUncutSmooth).
Radial normalization converts rotation-word bounds to ambient jets at spins.
-/

public section

namespace SigmaModel.Tools

open Bg LiftFlatScore Filter Set
open scoped Topology

noncomputable section

/-- Radial normalization at each site. It is smooth in a neighborhood of the spin product. -/
def normalizeSpinField {I : Type} {n : ℕ} (p : I → Amb n) : I → Amb n :=
  fun i => ‖p i‖⁻¹ • p i

theorem normalizeSpinField_trace {I : Type} {n : ℕ} (q : Config I n) :
    normalizeSpinField (ambientConfig q) = ambientConfig q := by
  ext i
  simp [normalizeSpinField, ambientConfig]

private theorem normalizePoint_smooth {n : ℕ} (r : ℕ) {p : Amb n} (hp : p ≠ 0) :
    ContDiffAt ℝ r (fun v : Amb n => ‖v‖⁻¹ • v) p := by
  exact ((contDiffAt_id.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_id

/-- The jet of a normalized trace at a spin configuration is bounded by its unit
rotation words and a polynomial in the site count at fixed derivative order. -/
theorem normalized_trace_jet (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (F : (I → Amb n) → ℝ) (_hF : ContDiff ℝ (⊤ : ENat) F)
      (q : Config I n) (B : ℝ), 0 ≤ B →
      (∀ w : LocWord I n, w.IsUnit → w.length ≤ r →
        ‖rotWord w F (ambientConfig q)‖ ≤ B) →
      JetAt r (F ∘ normalizeSpinField) (ambientConfig q)
        (B * (A * (1 + (Fintype.card I : ℝ))) ^ r) := by
  let f : Amb n → Amb n := fun v => ‖v‖⁻¹ • v
  obtain ⟨K, hK, h⟩ := JetAt.compact (r := r) (f := f)
    (isCompact_sphere (0 : Amb n) 1) (fun p hp => normalizePoint_smooth r (by
      rw [mem_sphere_zero_iff_norm] at hp
      exact norm_ne_zero_iff.mp (by rw [hp]; norm_num)))
  let A := 1 + (Fintype.card (RotPlane n) : ℝ) * (2 ^ r) ^ 2 * K ^ 2
  refine ⟨A, le_add_of_nonneg_right (by positivity), ?_⟩
  intro I _ _ F hF q B hB hw
  let p := ambientConfig q
  let Q : (I → Amb n) → I → Amb n := normalizeSpinField
  have hQ (i : I) : JetAt r (fun v => Q v i) p K := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Amb n) i
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by simpa [L] using norm_le_pi_norm v i)
    have hh := JetAt.affine L 0 (x := p)
      (by simpa [L, p, ambientConfig] using h (q i) (q i).property :
        JetAt r f (0 + L p) K)
    simpa [L, Q, normalizeSpinField, p, f, ambientConfig, max_eq_left hL] using hh
  have hunit : ∀ᶠ v in nhds p, ∀ i, ‖Q v i‖ = 1 := by
    refine (Filter.eventually_all.mpr fun i => ?_)
    have hn : ∀ᶠ v : I → Amb n in nhds p, 0 < ‖v i‖ :=
      continuousAt_const.eventually_lt
        ((continuous_apply i : Continuous (fun v : I → Amb n => v i)).norm.continuousAt)
        (by simp [p, ambientConfig])
    filter_upwards [hn] with v hv
    simp [Q, normalizeSpinField, norm_smul, hv.ne']
  have hh := scaled_rotation_pullback Q F r hK (show 0 < (1 : ℝ) by norm_num)
    hB hQ (fun i j _ hj => by simpa using (hQ i).norm_le j hj) hF hunit
    (fun w hw' hl => by simpa [Q, p, normalizeSpinField_trace] using hw w hw' hl)
  refine hh.mono ?_
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hh₀ : 1 + (Fintype.card (I × RotPlane n) : ℝ) * (2 ^ r) ^ 2 * K ^ 2
      ≤ A * (1 + (Fintype.card I : ℝ)) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    dsimp [A]
    nlinarith [show 0 ≤ (Fintype.card (RotPlane n) : ℝ) * (2 ^ r) ^ 2 * K ^ 2
      by positivity, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh₀ _) hB

end

end SigmaModel.Tools
