module

public import SigmaModel.Proofs.Exp.LogTuples.Summation
public import SigmaModel.Proofs.Exp.LogTuples.Convergence

/-!
# LogTupleBounds (p.exp.log/bounds, L1729–L1739, L7064)

The uniform tuple jet envelope has a summable site norm by the two joining estimates.
Locality on the fixed key also bounds the jets in arbitrary directions.
-/

public section

namespace SigmaModel

open Finset Bg.Polymer ExpLogTuples
open scoped Classical

theorem LogTupleBounds.proof : LogTupleBounds.Stmt := by
  intro s hs
  obtain ⟨s₁, hs₁, h⟩ := envelope_sum s hs
  refine ⟨s₁, hs₁, fun r m => ?_⟩
  obtain ⟨C, N, hC, hb⟩ := h r m
  refine ⟨C, N, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ S T u M Q X ε a t hS hu hM hMX hQ hB ht hsite hε hsmall
  have ha : SiteLe T M s₁ S.supp a ε := by
    intro y Y hY
    refine (sum_le_sum (fun l hl => ?_)).trans (hsite y Y hY)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hB.nonneg l) (ht l))
      (Real.exp_pos _).le
  obtain ⟨W, hn, hj, hbound⟩ := hb 𝕜 n G Λ S T u M Q X ε a hS hu hM hMX hQ hB ha hε hsmall
  have hsum (o : G) : Summable (W o) := by
    apply summable_of_sum_le (hn o)
    intro Y
    refine (sum_le_sum fun c _ => ?_).trans (hbound o Y)
    apply le_mul_of_one_le_left (hn o c)
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (one_le_pow₀ (by norm_num))
  obtain ⟨hv, hd⟩ := summable_summands hu hS hB W hsum hj
  exact ⟨W, hn, hj, hbound, hv, hd⟩

end SigmaModel
