module

public import SigmaModel.Defs.Spin.Auxiliary
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ambient output coordinates

L3293 and L3343. Normalize each supplied ambient output spin on the open
set of nonzero fields when forming the continuation.
-/

public section

namespace SigmaModel.SpinContraction

/-- Normalize a single ambient vector, using a fixed spin at zero. -/
noncomputable def normalizedSpin {n : ℕ} (e : Sph n) (v : Amb n) : Sph n :=
  if h : v = 0 then e else
    ⟨‖v‖⁻¹ • v, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem normalizedSpin_coe {n : ℕ} (e : Sph n) {v : Amb n} (hv : v ≠ 0) :
    (normalizedSpin e v : Amb n) = ‖v‖⁻¹ • v := by
  unfold normalizedSpin
  rw [dite_eq_right hv]

@[simp]
theorem normalizedSpin_spin {n : ℕ} (e q : Sph n) : normalizedSpin e (q : Amb n) = q := by
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have hn : (q : Amb n) ≠ 0 := norm_ne_zero_iff.mp (by simp [hq])
  apply Subtype.ext
  rw [normalizedSpin_coe e hn, hq, inv_one, one_smul]

/-- The open domain of nonzero ambient fields. -/
@[expose] def nonzeroOutput {I : Type*} {n : ℕ} : Set (I → Amb n) :=
  {v | ∀ x, v x ≠ 0}

theorem nonzeroOutput_open {I : Type*} [Finite I] {n : ℕ} :
    IsOpen (nonzeroOutput (I := I) (n := n)) := by
  have heq : nonzeroOutput (I := I) (n := n) =
      ⋂ x : I, (fun v : I → Amb n => v x) ⁻¹' ({0}ᶜ : Set (Amb n)) := by
    ext v
    simp [nonzeroOutput]
  rw [heq]
  exact isOpen_iInter_of_finite fun x =>
    isClosed_singleton.isOpen_compl.preimage (continuous_apply x)

/-- The normalization of an ambient field is smooth throughout its nonzero domain. -/
theorem normalizedOutput_smooth {I : Type*} [Fintype I] {n : ℕ} (e : Sph n) :
    ContDiffOn ℝ 1 (fun v : I → Amb n => fun x => (normalizedSpin e (v x) : Amb n))
      nonzeroOutput := by
  apply contDiffOn_pi.mpr
  intro x
  refine ContDiffOn.congr ?_ (fun v hv => normalizedSpin_coe e (hv x))
  have h : ContDiffOn ℝ 1 (fun v : I → Amb n => ‖v x‖) nonzeroOutput := by
    intro v hv
    exact ((contDiff_apply ℝ _ x).contDiffAt.norm ℝ (hv x)).contDiffWithinAt
  exact (h.inv fun v hv => norm_ne_zero_iff.mpr (hv x)).smul (contDiff_apply ℝ _ x).contDiffOn

end SigmaModel.SpinContraction
