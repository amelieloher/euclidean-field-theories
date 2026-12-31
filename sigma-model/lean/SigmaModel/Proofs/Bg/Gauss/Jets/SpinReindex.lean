module

public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-!
# Site maps for spin jets

The change of direction weights at L1675 and the torus fold at L1885–L1890.
-/

public section

namespace SigmaModel.Bg

open Set

theorem SpinJetReindex.proof : SpinJetReindex.Stmt := by
  intro ι κ W _ _ _ _ n r π w w' a q f M hM ha hw hf
  let A : (ι → Amb n) →L[ℝ] (κ → Amb n) :=
    ContinuousLinearMap.pi fun k => a k • ContinuousLinearMap.proj (π k)
  have hA : ‖A‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [A, ContinuousLinearMap.coe_pi', _root_.smul_apply,
      ContinuousLinearMap.proj_apply, norm_smul]
    exact mul_le_mul (ha i) (norm_le_pi_norm v (π i)) (norm_nonneg _) (by linarith)
  have hcomp : (fun v => f (v ∘ π)) ∘ moveSpins w q = (f ∘ moveSpins w' (q ∘ π)) ∘ A := by
    funext v
    simp only [Function.comp, A, ContinuousLinearMap.coe_pi', _root_.smul_apply,
      ContinuousLinearMap.proj_apply]
    congr 1
    funext i
    simp only [moveSpins, smul_smul, hw, Function.comp]
  have hsm : ContDiffAt ℝ r ((f ∘ moveSpins w' (q ∘ π)) ∘ A) 0 :=
    ContDiffAt.comp 0 (by simpa using hf) A.contDiff.contDiffAt
  have key : ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j ((fun v => f (v ∘ π)) ∘ moveSpins w q) 0‖ ≤
        M ^ j * ‖iteratedFDeriv ℝ j (f ∘ moveSpins w' (q ∘ π)) 0‖ := by
    intro j hj
    rw [hcomp]
    obtain ⟨t, ht, hft⟩ := hf.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
    obtain ⟨t', ht't, ht'o, h0t'⟩ := mem_nhds_iff.1 (show t ∈ nhds 0 by simpa using ht)
    have hso : IsOpen (A ⁻¹' t') := ht'o.preimage A.continuous
    have h0' : A 0 ∈ t' := by simpa using h0t'
    rw [← iteratedFDerivWithin_of_isOpen j hso h0',
      A.iteratedFDerivWithin_comp_right (hft.mono ht't) ht'o.uniqueDiffOn
        hso.uniqueDiffOn h0' (by exact_mod_cast hj),
      iteratedFDerivWithin_of_isOpen j ht'o h0', map_zero]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    gcongr
  refine ⟨hcomp ▸ hsm, ?_⟩
  change ∑ j ∈ Finset.range (r + 1), _ ≤ M ^ r * ∑ j ∈ Finset.range (r + 1), _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    _ ≤ ((j.factorial : ℝ)⁻¹) * (M ^ j * ‖iteratedFDeriv ℝ j (f ∘ moveSpins w' (q ∘ π)) 0‖) := by
        gcongr
        exact key j hj
    _ ≤ ((j.factorial : ℝ)⁻¹) * (M ^ r * ‖iteratedFDeriv ℝ j (f ∘ moveSpins w' (q ∘ π)) 0‖) := by
      gcongr
    _ = _ := by ring

theorem SpinJetChangeWeights.proof : SpinJetChangeWeights.Stmt := by
  intro ι W _ _ _ n r w a q f M hM ha hf
  simpa using
    (SpinJetReindex.proof n r id (fun i => w i * a i) w a q f M hM ha
      (fun _ => rfl) hf).2

end SigmaModel.Bg
