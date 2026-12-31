module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing
public import Mathlib.MeasureTheory.Function.L2Space

/-! Resolvent contraction, symmetry, and class norms for the duality at L4923–L4926. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FormCalc.NormDualTools

section Hilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The first component of an orthogonal projection of a vector in the first factor
is a contraction. -/
theorem minPair_fst_norm_le (G : Submodule 𝕜 (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] (u : E) : ‖(minPair G u).fst‖ ≤ ‖u‖ := by
  refine (WithLp.norm_fst_le _ _).trans ?_
  simpa [minPair, WithLp.prod_norm_eq_of_L2] using
    G.norm_starProjection_apply_le (WithLp.toLp 2 (u, (0 : F)))

/-- The first component of the projection is self-adjoint. -/
theorem minPair_fst_inner (G : Submodule 𝕜 (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] (u v : E) :
    ⟪(minPair G u).fst, v⟫_𝕜 = ⟪u, (minPair G v).fst⟫_𝕜 := by
  simpa [WithLp.prod_inner_apply, minPair] using
    G.inner_starProjection_left_eq_right (WithLp.toLp 2 (u, (0 : F)))
      (WithLp.toLp 2 (v, (0 : F)))

end Hilbert

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)}

/-- The projected class contracts the extended L² norm, including the non-L² default. -/
theorem cls_norm_le (W : Config ι n → Idx ι n p → 𝕜) :
    ENNReal.ofReal ‖cls ν W‖ ≤ eLpNorm (fun q => arr (W q)) 2 ν := by
  classical
  by_cases h : MemLp (fun q => arr (W q)) 2 ν
  · rw [cls, dite_eq_left h]
    refine (ENNReal.ofReal_le_ofReal
      ((formSpace 𝕜 ν p).norm_orthogonalProjectionOnto_apply_le (h.toLp _))).trans ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae h.coeFn_toLp]
  · simp [cls, h]

/-- A class representative has precisely its class's L² norm. -/
theorem class_eLpNorm {V : FormSp 𝕜 ν p} {W : Config ι n → Idx ι n p → 𝕜}
    (h : IsClass V W) :
    eLpNorm (fun q => arr (W q)) 2 ν = ENNReal.ofReal ‖V‖ := by
  change eLpNorm _ 2 ν = ENNReal.ofReal ‖V.val‖
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae h]

/-- The projection of the representative of a form is that form. -/
theorem cls_eq_of_class {V : FormSp 𝕜 ν p} {W : Config ι n → Idx ι n p → 𝕜}
    (h : IsClass V W) : cls ν W = V := by
  have hm := (memLp_congr_ae h).mp (Lp.memLp V.val)
  have he : hm.toLp _ = V.val := Lp.ext (hm.coeFn_toLp.trans h.symm)
  rw [cls, dite_eq_left hm, he, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Scalar multiplication of fibre representatives. -/
theorem class_smul (c : 𝕜) {V : FormSp 𝕜 ν p} {W : Config ι n → Idx ι n p → 𝕜}
    (h : IsClass V W) : IsClass (c • V) (fun q I => c * W q I) := by
  filter_upwards [Lp.coeFn_smul c V.val, h] with q hq hW
  change (c • V.val) q = arr (fun I => c * W q I)
  rw [hq]
  change c • V.val q = _
  rw [show V.val q = arr (W q) from hW]
  apply PiLp.ext
  intro I
  simp [arr, mul_left_comm]

end SigmaModel.FormCalc.NormDualTools
