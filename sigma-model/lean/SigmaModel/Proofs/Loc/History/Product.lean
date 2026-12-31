module

public import SigmaModel.Statements.Loc.History

/-! Splitting a reference product into its earlier levels and its last level (L2765). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

private def splitLast {m : ℕ} (C : Fin (m + 1) → Type) [∀ k, MeasurableSpace (C k)] :
    (∀ k, C k) ≃ᵐ ((∀ k : Fin m, C k.castSucc) × C (Fin.last m)) where
  toFun q := (fun k => q k.castSucc, q (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv q := by
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
  right_inv p := by
    apply Prod.ext
    · funext k
      exact Fin.snoc_castSucc _ _ _
    · exact Fin.snoc_last _ _
  measurable_toFun :=
    (Measurable.of_eval fun k => measurable_pi_apply k.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  measurable_invFun := by
    refine Measurable.of_eval fun k => Fin.lastCases ?_ (fun i => ?_) k
    · change Measurable (fun p : (∀ k : Fin m, C k.castSucc) × C (Fin.last m) =>
        Fin.snoc p.1 p.2 (Fin.last m))
      simp only [Fin.snoc_last]
      exact measurable_snd
    · change Measurable (fun p : (∀ k : Fin m, C k.castSucc) × C (Fin.last m) =>
        Fin.snoc p.1 p.2 i.castSucc)
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst

theorem lintegral_pi_snoc {m : ℕ} {C : Fin (m + 1) → Type} [∀ k, MeasurableSpace (C k)]
    (ρ : ∀ k, Measure (C k)) [∀ k, SigmaFinite (ρ k)]
    (F : (∀ k, C k) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂Measure.pi ρ =
      ∫⁻ p, ∫⁻ v, F (Fin.snoc p v) ∂ρ (Fin.last m)
        ∂Measure.pi (fun k : Fin m => ρ k.castSucc) := by
  let E := splitLast C
  have hE : MeasurePreserving E (Measure.pi ρ)
      ((Measure.pi fun k : Fin m => ρ k.castSucc).prod (ρ (Fin.last m))) := by
    apply MeasurePreserving.symm E.symm
    refine ⟨E.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hset : E.symm ⁻¹' Set.pi Set.univ s =
        (Set.pi Set.univ fun k : Fin m => s k.castSucc) ×ˢ s (Fin.last m) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
      change (∀ k, Fin.snoc p.1 p.2 k ∈ s k) ↔ _
      constructor
      · intro hp
        exact ⟨fun k => by simpa using hp k.castSucc, by simpa using hp (Fin.last m)⟩
      · rintro ⟨hp, hv⟩ k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa using hv
        · simpa using hp j
    rw [E.symm.map_apply, hset, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
  rw [← (hE.symm E).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp E.symm.measurable).aemeasurable

end SigmaModel.LocHistoryProof
