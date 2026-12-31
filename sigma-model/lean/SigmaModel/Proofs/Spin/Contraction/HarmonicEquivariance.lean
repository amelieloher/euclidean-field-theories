module

public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.Contraction.LawRotation

/-!
# Equivariance of the restored harmonic row

L3389 and L3422. The normalized tensor harmonic and the scalar selector
are invariant under the prescribed linear orthogonal action.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- The harmonic always lies in the symmetric-traceless subspace. -/
theorem harmonic_mem {n : ℕ} (l : ℕ) (v : Amb n) :
    harmonic l v ∈ symTraceless n l := by
  unfold harmonic
  exact (symTraceless n l).smul_mem _ (Submodule.starProjection_apply_mem _ _)

private theorem harmonic_rotation_nonzero {n l : ℕ} (hn : 2 ≤ n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) {v : Amb n} (hv : v ≠ 0) :
    harmonic l (R v) = tensorRot R (harmonic l v) := by
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  let e : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have he : harmonic l (e : Amb n) = harmonic l v :=
    harmonic_pos_smul l (inv_pos.mpr (norm_pos_iff.mpr hv)) v
  have hR : harmonic l (rotSpin R e : Amb n) = harmonic l (R v) := by
    change harmonic l (R (‖v‖⁻¹ • v)) = _
    rw [map_smul, harmonic_pos_smul l (inv_pos.mpr (norm_pos_iff.mpr hv))]
  rw [← he, ← hR, ← (HarmonicDefs.proof n l P c hP).2 (rotSpin R e),
    ← (HarmonicDefs.proof n l P c hP).2 e]
  exact Harmonics.harmonic_rotate P c hP R e

/-- The selected harmonic row is equivariant on all spin configurations. -/
theorem spinLinear_equivariant {S : Type} [Fintype S] {n l : ℕ}
    (hn : 2 ≤ n) (p : S → ℝ) :
    SpinEquivariant (spinLinear (n := n) l p) := by
  constructor
  · intro q
    unfold spinLinear
    exact (symTraceless n l).smul_mem _ (harmonic_mem l _)
  · intro R q
    let m := ∑ y, p y • (q y : Amb n)
    have hm : (∑ y, p y • (rotConfig R q y : Amb n)) = R m := by
      simp only [m, map_sum, map_smul]
      rfl
    unfold spinLinear
    dsimp only
    change selector ‖∑ y, p y • (rotConfig R q y : Amb n)‖ • harmonic l
      (∑ y, p y • (rotConfig R q y : Amb n)) = tensorRot R (selector ‖m‖ • harmonic l m)
    rw [hm, R.norm_map]
    by_cases h : m = 0
    · rw [h, map_zero, norm_zero, SelectorFlatDeriv.proof.2.2.1 0 (by norm_num), zero_smul]
      exact ((tensorRotationIsometry (l := l) R).map_zero).symm
    · rw [harmonic_rotation_nonzero hn R h]
      exact ((tensorRotationIsometry (l := l) R).map_smul (selector ‖m‖) (harmonic l m)).symm

end SigmaModel.SpinContraction
