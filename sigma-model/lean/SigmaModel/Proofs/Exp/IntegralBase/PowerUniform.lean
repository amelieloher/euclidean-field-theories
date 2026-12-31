module

public import SigmaModel.Proofs.Exp.IntegralBase.Powers

/-! A common constant through order eight for SelectionIntegralBase, L1665–L1675. -/

public section

namespace SigmaModel.IntegralBase

theorem power_part_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ), r ≤ 8 →
      ∀ {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
        ContDiffAt ℝ r f x →
        (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ w*d^j) →
        ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
          C*w^(p.val+1)*(4*d)^j := by
  classical
  choose C hC h using fun r : Fin 9 => power_part_bound r.val
  let D := ∑ r : Fin 9, C r
  have hD (r : Fin 9) : C r ≤ D :=
    Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i)) (Finset.mem_univ r)
  refine ⟨D,(hC 0).trans (hD 0),?_⟩
  intro r hr 𝕜 E _ _ _ f x p w d hw hw' hd hf hb
  obtain ⟨hs,hh⟩ := h ⟨r,by omega⟩ f x p w d hw hw' hd hf hb
  exact ⟨hs,fun j hj => (hh j hj).trans (by gcongr; exact hD ⟨r,by omega⟩)⟩

end SigmaModel.IntegralBase
