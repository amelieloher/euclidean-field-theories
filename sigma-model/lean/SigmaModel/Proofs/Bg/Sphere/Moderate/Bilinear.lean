module

public import SigmaModel.Proofs.Bg.Sphere.Moderate.AmbientJets

/-!
# ModerateBilinear

Leibniz bounds for the chart and frame products at L3881–L3892 and L4428–L4432.


-/

public section

namespace SigmaModel.Bg

theorem ModerateBilinear.proof : ModerateBilinear.Stmt := by
  intro T O V W Y Z _ _ _ _ _ _ _ _ b U hb hU F G B hF hG hB
  refine ⟨fun o t => (B t).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
    (hF.1 o t) (hG.1 o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := ModerateProof.ambientUpTo hb hF r
  obtain ⟨d, hd⟩ := ModerateProof.ambientUpTo hb hG r
  refine ⟨e + d, fun o => ?_⟩
  obtain ⟨C, hC, hCb⟩ := he o
  obtain ⟨K, hK, hKb⟩ := hd o
  refine ⟨(2 : ℝ) ^ r * C * K,
    mul_pos (mul_pos (pow_pos zero_lt_two _) (zero_lt_one.trans_le hC))
      (zero_lt_one.trans_le hK), fun t v hv => ?_⟩
  have hbinom : ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have hb0 : 0 ≤ b t := zero_le_one.trans (hb t)
  refine ((B t).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hF.1 o t) (hG.1 o t) (hU t).uniqueDiffOn hv (n := r) (by simp) (hB t)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (C * b t ^ e) * (K * b t ^ d) :=
      Finset.sum_le_sum fun i hi => by
        have hir := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hCb t v hv i hir
        · exact hKb t v hv (r - i) (Nat.sub_le _ _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, hbinom, pow_add]; ring

end SigmaModel.Bg
