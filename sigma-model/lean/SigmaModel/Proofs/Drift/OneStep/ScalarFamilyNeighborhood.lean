module

public import SigmaModel.Proofs.Drift.OneStep.SchurFamily
public import SigmaModel.Proofs.Drift.OneStep.CoordinateScalars

/-!
# Local admissibility of affine scalar families

L2310–2315 and L2418. Around a member of the unperturbed form
class, a finite family of localized zero-affine directions stays
in the scalar neighborhood for small coordinate changes.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem scalarFamily_neighborhood {J : Type} [Fintype J] {F : FormClass} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (k : Lattice → ℝ) (K : J → Lattice → ℝ)
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hk : ∀ j, Summable (fun x => |K j x| * Real.exp (h * latticeSize x)))
    (hz : ∀ j, ∑' x, K j x = 0)
    (hSym : ∀ j x, K j (quarterTurn x) = K j x ∧ K j (swapAxes x) = K j x)
    (haff : ∀ j, driftAffine (K j) = 0)
    (hNorm : ∀ j, driftStripNorm (K j) h ≤ ENNReal.ofReal (B j))
    (u : J → ℝ) (hu : IsDriftScalar F h 0 (scalarFamily k K u)) :
    ∀ᶠ v in 𝓝 u, IsDriftScalar F h ε (scalarFamily k K v) := by
  let p (v : J → ℝ) := ∑ j, B j * |v j - u j|
  have hP : Continuous p :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      (((continuous_apply j).sub continuous_const).abs)
  have hp : p u = 0 := by simp [p]
  have hsmall : ∀ᶠ v in 𝓝 u, p v < ε :=
    hP.continuousAt.eventually_lt_const (by rw [hp]; exact hε)
  filter_upwards [hsmall] with v hv
  obtain ⟨hD,hDz,hDsym,hDa,hDn⟩ :=
    scalar_linear_direction hh K (v-u) B hB hk hz hSym haff hNorm
  have he : scalarFamily k K v = scalarFamily k K u + ∑ j, (v-u) j • K j := by
    funext x
    simp only [scalarFamily, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (scalar_perturb hh hu hD hDz hDsym hDa
    (hDn.trans (ENNReal.ofReal_le_ofReal hv.le))).1

end SigmaModel.DriftMapOneStepBounds
