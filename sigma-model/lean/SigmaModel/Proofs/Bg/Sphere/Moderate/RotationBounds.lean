module

public import SigmaModel.Proofs.Bg.Sphere.Moderate.AmbientJets
public import SigmaModel.Proofs.Bg.Sphere.Moderate.WordAmbient

/-!
# RotDerivBounds

Conversion from open ambient chart bounds to rotation bounds at L4018–L4020.
At positive order, the pointwise estimate used at L2742, L3282–L3284 gives the
bound with no factor from the number of sites.
-/

public section

namespace SigmaModel.Bg

theorem RotDerivBounds.proof : RotDerivBounds.Stmt := by
  intro T O W _ _ n ι _ _ b U D hb hU hmap F hs hF
  refine ⟨hs, fun r => ?_⟩
  cases r with
  | zero =>
    obtain ⟨e, he⟩ := hF.2 0
    refine ⟨e, fun o => ?_⟩
    obtain ⟨C, hC, hCb⟩ := he o
    refine ⟨C, hC, fun t q hq w hw _ => ?_⟩
    rw [List.length_eq_zero_iff.mp hw, rotWord]
    simpa using hCb t (ambientConfig q) (hmap t hq)
  | succ r =>
    obtain ⟨K, hK, hword⟩ := RotWordAmbient.proof (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
    obtain ⟨e, he⟩ := ModerateProof.ambientUpTo hb hF (r + 1)
    refine ⟨e, fun o => ?_⟩
    obtain ⟨C, hC, hCb⟩ := he o
    refine ⟨K * C, mul_pos hK (zero_lt_one.trans_le hC), fun t q hq w hw hgen => ?_⟩
    have hp : ambientConfig q ∈ U t := hmap t hq
    have hN (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ r + 1) :
        ‖iteratedFDeriv ℝ i (F o t) (ambientConfig q)‖ ≤ C * b t ^ e := by
      rw [← iteratedFDerivWithin_of_isOpen i (hU t) hp]
      exact hCb t _ hp i hi
    exact (hword n (F o t) q (C * b t ^ e) ((hs o t).contDiffAt.of_le (by simp))
      hN w hw (fun a ha => (hgen a ha).2)).trans_eq (mul_assoc _ _ _).symm

end SigmaModel.Bg
