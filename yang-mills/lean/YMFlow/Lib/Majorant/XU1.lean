module

public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04

/-!
# YMFlow.Lib.Majorant.XU1

Library subject `Majorant`: the anchored norm of the kernel `Σ_a Σ_t Γ B_a ∂Y`, shared by two M2 proofs, copied here
unchanged except for its namespace. Sources:

- `YMFlow.M2.Proofs.FormalTorus` (`FZ/Norm3.lean`: `ejoin`, `AN_ejoin_le`, this text)
- `YMFlow.M2.Proofs.FormalZ` (`Norm3.lean`: `AN_eMG_le`, the same argument for the bracket in place of `B`)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.Lib.Majorant

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

/-- The kernel `Σ_a Σ_t Γ B_a ∂Y` of `𝓜` before the symmetrisation, for a family `B` in place of the bracket. -/
def ejoin (G : Fi → Fi → ℝ≥0∞) (B : Fi → LieIdx N → (a : ℕ) → Lib.Majorant.EK (Fi ⊕ Co) N a) (Ψ : Lib.Majorant.EF Fi Co N) (d : ℕ) :
    Lib.Majorant.EK (Fi ⊕ Co) N d := fun s => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
  G t.1 t.2.1 * B t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
    Lib.Majorant.edfine Ψ t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)

theorem AN_ejoin_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (G : Fi → Fi → ℝ≥0∞) {mG : ℝ≥0∞}
    (hGr : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG)
    (B' : Fi → LieIdx N → (a : ℕ) → Lib.Majorant.EK (Fi ⊕ Co) N a)
    (Ψ : Lib.Majorant.EF Fi Co N) {YB : ℝ≥0∞} (hY : Lib.Majorant.YBound pos ν Ψ YB) (d : ℕ) :
    Lib.Majorant.AN pos ν 0 (ejoin G B' Ψ d) ≤ ∑ a : Fin (d + 1),
      (∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (B' q.1 q.2 a)) * mG * YB := by
  unfold Lib.Majorant.AN ejoin
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_le_sum fun a _ => ?_
  set h : (a : ℕ) + (d - a) = d := by omega
  set B : Fi → LieIdx N → (Fin a → MSlot Fi Co N) → ℝ≥0∞ := fun x α sL => B' x α a sL
  set Dd : Fi → LieIdx N → (Fin (d - a) → MSlot Fi Co N) → ℝ≥0∞ := fun y α sR => Lib.Majorant.edfine Ψ y α (d - a) sR
  calc ∑' s, Lib.Majorant.wt pos ν 0 s * ∑' t : Fi × Fi × LieIdx N,
        G t.1 t.2.1 * B' t.1 t.2.2 a (splitL h s) * Lib.Majorant.edfine Ψ t.2.1 t.2.2 (d - a) (splitR h s)
      ≤ ∑' s, ∑' t : Fi × Fi × LieIdx N,
          (Lib.Majorant.wt pos ν (pdist (pos (Sum.inl t.1)) 0) (splitL h s) * B t.1 t.2.2 (splitL h s)) *
          (ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) * G t.1 t.2.1) *
          (ENNReal.ofReal (Real.exp (ν * Lib.Majorant.dlt pos t.2.1 (splitR h s))) * Dd t.2.1 t.2.2 (splitR h s)) := by
        refine ENNReal.tsum_le_tsum fun s => ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun t => ?_
        calc Lib.Majorant.wt pos ν 0 s * (G t.1 t.2.1 * B t.1 t.2.2 (splitL h s) * Dd t.2.1 t.2.2 (splitR h s))
            ≤ (Lib.Majorant.wt pos ν (pdist (pos (Sum.inl t.1)) 0) (splitL h s) *
                             ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) *
                               ENNReal.ofReal (Real.exp (ν * Lib.Majorant.dlt pos t.2.1 (splitR h s)))) *
                             (G t.1 t.2.1 * B t.1 t.2.2 (splitL h s) * Dd t.2.1 t.2.2 (splitR h s)) :=
              mul_le_mul_left (Lib.Majorant.wt_MG_le pos hν h s t.1 t.2.1) _
          _ = _ := by ring
    _ = ∑' t : Fi × Fi × LieIdx N,
          (ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) * G t.1 t.2.1) *
          ((∑' sL, Lib.Majorant.wt pos ν (pdist (pos (Sum.inl t.1)) 0) sL * B t.1 t.2.2 sL) *
            ∑' sR, ENNReal.ofReal (Real.exp (ν * Lib.Majorant.dlt pos t.2.1 sR)) * Dd t.2.1 t.2.2 sR) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun t => ?_
        rw [← (Lib.Majorant.splitEquiv h).symm.tsum_eq, ENNReal.tsum_prod']
        simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        conv_rhs => rw [ENNReal.tsum_comm]
        refine tsum_congr fun sL => ?_
        refine tsum_congr fun sR => ?_
        have e1 : splitL h ((Lib.Majorant.splitEquiv h).symm (sL, sR)) = sL := congrArg Prod.fst ((Lib.Majorant.splitEquiv (Fi := Fi) (Co := Co) (N := N) h).apply_symm_apply (sL, sR))
        have e2 : splitR h ((Lib.Majorant.splitEquiv h).symm (sL, sR)) = sR := congrArg Prod.snd ((Lib.Majorant.splitEquiv (Fi := Fi) (Co := Co) (N := N) h).apply_symm_apply (sL, sR))
        rw [e1, e2]
        ring
    _ ≤ ∑' t : Fi × Fi × LieIdx N,
          (ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl t.1)) (pos (Sum.inl t.2.1)))) * G t.1 t.2.1) *
          (Lib.Majorant.AN pos ν (pdist (pos (Sum.inl t.1)) 0) (B t.1 t.2.2) * YB) :=
        ENNReal.tsum_le_tsum fun t => mul_le_mul_right (mul_le_mul_right (hY _ _ _) _) _
    _ = ∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (B q.1 q.2) * YB *
          ∑' y, ENNReal.ofReal (Real.exp (ν * pdist (pos (Sum.inl q.1)) (pos (Sum.inl y)))) * G q.1 y := by
        rw [← Lib.Majorant.tEquiv.symm.tsum_eq, ENNReal.tsum_prod']
        refine tsum_congr fun q => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by simp only [Lib.Majorant.tEquiv, Equiv.coe_fn_symm_mk]; ring
    _ ≤ ∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (B q.1 q.2) * YB * mG :=
        ENNReal.tsum_le_tsum fun q => mul_le_mul_right (hGr q.1) _
    _ = (∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (B q.1 q.2)) * mG * YB := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]; ring

end YMFlow.Lib.Majorant
