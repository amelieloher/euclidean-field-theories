module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixTaylor

/-! The two tangent contributions and their short Taylor coefficients (L1911, L1920, L2038). -/

public section

namespace SigmaModel.LowExpansionAux.FormalInput

open Classical

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)
  (hS : FiniteFieldStencils I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
  (U : X → ℝ → Amb n) (F : X → FormalVec X X')
  (hU : ∀ x, VectorRealization φ 7 (U x) (F x))

include hS he ht hU in
private theorem tangent_inner_taylor (w z : X) :
    TaylorRealization φ 7
      (fun t => I.ops.cov w z • pathMixed I φ U z t -
        ∑' w', pathCovRadial I φ w w' t * (I.ops.cov w' z • pathMixed I φ U z t))
      (I.ops.cov w z • I.mixed F z -
        formalSum fun w' => I.covRadial w w' * (I.ops.cov w' z • I.mixed F z)) := by
  obtain ⟨S, hS'⟩ := covRadial_support I φ hS w
  have hm := mixed_taylor I φ hS he ht hU z
  have h := TaylorRealization.finiteTsum
    (fun w' t => pathCovRadial I φ w w' t * (I.ops.cov w' z • pathMixed I φ U z t))
    (fun w' => I.covRadial w w' * (I.ops.cov w' z • I.mixed F z))
    S (fun w' _ => (covRadial_taylor I φ hS he ht w w').mul (hm.smul (I.ops.cov w' z)))
    (fun w' hw' => by obtain ⟨h₁, h₂⟩ := hS' w' hw'; simp [h₁, h₂]; rfl)
  exact (hm.smul (I.ops.cov w z)).sub h

include hS he ht hU in
private theorem tangent_middle_taylor (w : X) :
    TaylorRealization φ 7
      (fun t => ∑' z, (I.ops.cov w z • pathMixed I φ U z t -
        ∑' w', pathCovRadial I φ w w' t * (I.ops.cov w' z • pathMixed I φ U z t)))
      (formalSum fun z => I.ops.cov w z • I.mixed F z -
        formalSum fun w' => I.covRadial w w' * (I.ops.cov w' z • I.mixed F z)) := by
  obtain ⟨S, hS'⟩ := covRadial_support I φ hS w
  let T := (hS.cov w).toFinset ∪ S.biUnion fun w' => (hS.cov w').toFinset
  apply TaylorRealization.finiteTsum _ _ T
    (fun z _ => tangent_inner_taylor I φ hS he ht U F hU w z)
  intro z hz
  have hw : I.ops.cov w z = 0 := by
    by_contra h
    exact hz (Finset.mem_union_left _ ((Set.Finite.mem_toFinset (hS.cov w)).mpr h))
  have h1 (w' : X) : pathCovRadial I φ w w' *
      (fun t => I.ops.cov w' z • pathMixed I φ U z t) = 0 := by
    by_cases h : w' ∈ S
    · have hc : I.ops.cov w' z = 0 := by
        by_contra hn
        exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w', h, (Set.Finite.mem_toFinset (hS.cov w')).mpr hn⟩))
      funext t
      simp [hc]
    · rw [(hS' w' h).1, zero_mul]
  have h2 (w' : X) : I.covRadial w w' * (I.ops.cov w' z • I.mixed F z) = 0 := by
    by_cases h : w' ∈ S
    · have hc : I.ops.cov w' z = 0 := by
        by_contra hn
        exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w', h, (Set.Finite.mem_toFinset (hS.cov w')).mpr hn⟩))
      simp [hc]
    · rw [(hS' w' h).2, zero_mul]
  constructor
  · funext t
    simp only [hw, zero_smul, zero_sub, Pi.zero_apply]
    rw [show (∑' w', pathCovRadial I φ w w' t *
        (I.ops.cov w' z • pathMixed I φ U z t)) = 0 from
      (tsum_congr fun w' => congrFun (h1 w') t).trans tsum_zero, neg_zero]
  · rw [formalSum_eq_finset _ ∅ (fun j _ => h2 j)]
    simp [hw]

include hS he ht hU in
theorem tangent_taylor (x : X) :
    TaylorRealization φ 7 (pathTangent I φ U x) (I.tangentForm F x) := by
  unfold pathTangent SigmaModel.FormalInput.tangentForm
  apply TaylorRealization.finiteTsum _ _ (hS.prec x).toFinset
  · intro w hw
    exact (((pathRef_taylor I φ he ht w).dot (hU x) he ht).smul
      (I.prec x w)).mul (tangent_middle_taylor I φ hS he ht U F hU w)
  · intro w hw
    have h : I.prec x w = 0 := by
      by_contra hn
      exact hw ((Set.Finite.mem_toFinset (hS.prec x)).mpr hn)
    constructor
    · funext t
      simp [h]
    · simp [h]

end SigmaModel.LowExpansionAux.FormalInput


