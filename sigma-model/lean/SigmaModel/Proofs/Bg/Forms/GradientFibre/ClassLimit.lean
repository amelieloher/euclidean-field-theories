module

public import SigmaModel.Defs.FormCalc.Laws

/-!
# Limits of form classes

An L² limit of representatives in the form subspace is represented by its
projected class (L228–L241).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.FormCalc

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)}

/-- Convergence in the array L² seminorm gives convergence of form classes
and a representative of the limit class. -/
theorem isClass_tendsto_of_eLpNorm (V : ℕ → FormSp 𝕜 ν p)
    (W : ℕ → Config ι n → Idx ι n p → 𝕜)
    (U : Config ι n → Idx ι n p → 𝕜)
    (hV : ∀ k, IsClass (V k) (W k))
    (hU : MemLp (fun q => arr (U q)) 2 ν)
    (hlim : Tendsto (fun k => eLpNorm (fun q => arr (W k q) - arr (U q)) 2 ν)
      atTop (𝓝 0)) :
    IsClass (cls ν U) U ∧ Tendsto V atTop (𝓝 (cls ν U)) := by
  let L : Lp (Arr 𝕜 ι n p) 2 ν := hU.toLp _
  have ht : Tendsto (fun k => (V k).val) atTop (𝓝 L) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun k => ?_
    apply eLpNorm_congr_ae
    filter_upwards [hV k, hU.coeFn_toLp] with q hq hq'
    change arr (W k q) - arr (U q) = (V k).val q - L q
    rw [show (V k).val q = arr (W k q) from hq, show L q = arr (U q) from hq']
  have hL : L ∈ formSpace 𝕜 ν p :=
    (isClosed_formSpace 𝕜 ν p).mem_of_tendsto ht
      (.of_forall fun k => (V k).property)
  let v : FormSp 𝕜 ν p := ⟨L, hL⟩
  have hv : cls ν U = v := by
    rw [cls, dite_eq_left hU, show hU.toLp _ = v.val from rfl,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hv]
  exact ⟨hU.coeFn_toLp, tendsto_subtype_rng.mpr ht⟩

end SigmaModel.FormCalc
