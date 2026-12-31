module

public import SigmaModel.Defs.Count.Remainder
public import SigmaModel.Proofs.Tools.JetLe.Algebra

/-! Jet infima for the weighted distances of CountRawTriangle (L6953–L6957, L7062). -/

public section

open scoped ENNReal

namespace SigmaModel.CountRemainder

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {f g : Config G n → 𝕜}

/-- Infima of rotation jet budgets are subadditive on smooth functions. -/
theorem jet_add_le
    (hf : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hg : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => g (rotateSpins A z q)) 0) :
    jet T r u o E (f + g) ≤ jet T r u o E f + jet T r u o E g := by
  unfold jet
  rw [ENNReal.iInf_add]
  refine le_iInf fun N => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun M => ?_
  exact (iInf_le _ ⟨N.val + M.val, Tools.jetLe_add N.property M.property hf hg⟩).trans
    ENNReal.ofReal_add_le

/-- Negating a term preserves its jet infimum, including unbounded jets. -/
theorem jet_neg : jet T r u o E (-f) = jet T r u o E f := by
  have negBudget {h : Config G n → 𝕜} {N : ℝ} (hh : T.JetLe r u o E h N) :
      T.JetLe r u o E (-h) N := by
    obtain ⟨a, ha, hb⟩ := hh
    refine ⟨a, ha, fun m hm q hq A hA => ?_⟩
    change ‖iteratedFDeriv ℝ m (-(fun z => h (rotateSpins A z q))) 0 _‖ ≤ _
    rw [iteratedFDeriv_neg_apply, neg_apply, norm_neg]
    exact hb m hm q hq A hA
  unfold jet
  refine le_antisymm (le_iInf fun N => ?_) (le_iInf fun N => ?_)
  · exact iInf_le _ (⟨N.val, negBudget N.property⟩ : {N : ℝ // T.JetLe r u o E (-f) N})
  · refine iInf_le _ (⟨N.val, ?_⟩ : {N : ℝ // T.JetLe r u o E f N})
    simpa only [neg_neg] using negBudget N.property

end SigmaModel.CountRemainder
