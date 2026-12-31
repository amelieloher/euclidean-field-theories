module

public import SigmaModel.Proofs.Euclid.ParamFlow.ChainRule

/-! Separation of the term linear in the highest-order response,
P2:L2627–2633. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set Filter Function Finset
open scoped Topology

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {d m : ℕ} {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
  {P : (κ → ℝ) → EuclidCoords ι d}

omit [DecidableEq ι] in
theorem responseWeight_eq_partial (hU : IsOpen U) (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U)
    (label : Fin m → κ) (J : Finset (Fin m)) (i : EuclidCoord ι d)
    {p : κ → ℝ} (hp : p ∈ U) :
    responseWeight P label J i p =
      euclidParamPartial (fun q => P q i) (J.toList.map label) p := by
  have h := pathPartial_clm hU hP
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EuclidCoord ι d => ℝ) i)
    (J.toList.map label) hp
  rw [pathPartial_real] at h
  exact h.symm

/-- The omitted linear term is precisely the Hessian applied to the full
parameter derivative, with the remaining terms given by the frozen source. -/
theorem force_chain_split (hU : IsOpen U)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry W) (U ×ˢ univ))
    (hP : ContDiffOn ℝ (⊤ : ℕ∞) P U) (label : Fin m → κ)
    (J : Finset (Fin m)) (hJ : J.Nonempty) {p : κ → ℝ} (hp : p ∈ U)
    (e : EuclidCoord ι d) :
    pathPartial (fun q => euclidGrad (W q) (P q) e) (J.toList.map label) p =
      euclidResponseSource W P label J p e +
        ∑ i, euclidHess (W p) (P p) e i * pathPartial P (J.toList.map label) p i := by
  classical
  rw [force_chain hU hW hP label e J hp,partialPartitionSum_split J hJ]
  congr 1
  · unfold partialPartitionSum euclidResponseSource
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro Q _
    by_cases h : D = ∅ ∧ Q.parts = {J}
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
      unfold forceTerm blockContract
      apply sum_congr rfl
      intro C _
      congr 1
      apply prod_congr rfl
      intro B _
      exact responseWeight_eq_partial hU hP label B (C B) hp
  · unfold forceTerm
    rw [blockContract_singleton]
    · apply sum_congr rfl
      intro i _
      simp only [toList_empty,List.map_nil,responseWeight]
      have he : euclidJet W [] [e,i] p (P p) =
          euclidHess (W p) (P p) e i :=
        jet_perm hU hW (List.Perm.refl []) (List.Perm.swap i e []) hp _
      rw [he]
    · intro l l' h
      exact jet_perm hU hW (List.Perm.refl _) (h.cons e) hp _

end

end SigmaModel.EuclidParamFlowTools
