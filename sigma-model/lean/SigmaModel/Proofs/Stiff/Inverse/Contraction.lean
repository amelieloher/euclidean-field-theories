module

public import SigmaModel.Proofs.Stiff.Inverse.MixedDerivative

/-!
# ConditionalInverse: sum the canonical response over the coarse variation
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff

noncomputable section

variable {g : Grid} {d : ℕ}

private theorem sum_coarse_slots (w : g.Y → Amb (d+1)) :
    ∑ Y, ((Pi.single Y (w Y),0) : VariationDomain g d) = (w,0) := by
  classical
  apply Prod.ext
  · simp only [Prod.fst_sum]
    funext Y
    rw [Finset.sum_apply, Finset.sum_eq_single Y, Pi.single_eq_same]
    · intro X _ hX
      exact Pi.single_eq_of_ne (Ne.symm hX) _
    · simp
  · simp [Prod.snd_sum]

/-- Expanding the coarse input in the last slot gives a sum over one coarse label. -/
theorem contract_coarse_slot {n : ℕ} (J : ContinuousMultilinearMap ℝ
    (fun _ : Fin (n+1) => VariationDomain g d) ℝ)
    (u : Fin n → VariationDomain g d) (w : g.Y → Amb (d+1)) :
    J (Fin.snoc u (w,0)) = ∑ Y, J (Fin.snoc u (Pi.single Y (w Y),0)) := by
  have h := map_sum (J.toMultilinearMap.curryRight u)
    (fun Y => ((Pi.single Y (w Y),0) : VariationDomain g d)) Finset.univ
  rw [sum_coarse_slots] at h
  simp only [MultilinearMap.curryRight_apply] at h
  exact h

private theorem snoc_one {X : Type*} (a b : X) : Fin.snoc ![a] b = ![a,b] := by
  funext i
  fin_cases i <;> rfl

private theorem snoc_two {X : Type*} (a b c : X) : Fin.snoc ![a,b] c = ![a,b,c] := by
  funext i
  fin_cases i <;> rfl

/-- The gradient of a canonical coarse variation is a sum of mixed two-jets. -/
theorem coarseVariation_gradient_sum {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (x : g.X) (i : Fin d)
    (hf : ∀ z, ContDiffAt ℝ 2
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    euclidGrad (coarseVariation F V w) z (x,i) =
      ∑ Y, conditionalJet F V z ![Sum.inl x, Sum.inr Y]
        ![(WithLp.toLp 2 (Pi.single i 1),0), (0,w Y)] := by
  change fderiv ℝ (coarseVariation F V w) z (Pi.single (x,i) 1) = _
  rw [coarseVariation_first w z _ hf, ← snoc_one, contract_coarse_slot]
  apply Finset.sum_congr rfl
  intro Y _
  unfold conditionalJet
  rw [snoc_one]
  congr 1
  funext k
  fin_cases k
  · exact congrArg (Prod.mk 0) (fine_coordinate_slot x i).symm
  · rfl

/-- The derivative of the response gradient is a sum of mixed three-jets. -/
theorem coarseVariation_gradient_deriv_sum {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ}
    {V : Config g.Y (d+1)} (w : g.Y → Amb (d+1)) (z : EuclidCoords g.X d)
    (x y : g.X) (i j : Fin d)
    (hf : ∀ z, ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z)) :
    Bg.coordDeriv (y,j) (fun z => euclidGrad (coarseVariation F V w) z (x,i)) z =
      ∑ Y, conditionalJet F V z ![Sum.inl y, Sum.inl x, Sum.inr Y]
        ![(WithLp.toLp 2 (Pi.single j 1),0), (WithLp.toLp 2 (Pi.single i 1),0), (0,w Y)] := by
  have hs : ContDiff ℝ 2 (coarseVariation F V w) :=
    (coarseVariation_smooth w hf).of_le (WithTop.coe_le_coe.mpr le_top)
  have hder := (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  change fderiv ℝ (fun u => fderiv ℝ (coarseVariation F V w) u (Pi.single (x,i) 1)) z
    (Pi.single (y,j) 1) = _
  rw [fderiv_clm_apply hder (differentiableAt_const _)]
  simp only [add_apply, ContinuousLinearMap.flip_apply, fderiv_const_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
  rw [coarseVariation_second w z _ _ (fun z => (hf z).of_le (WithTop.coe_le_coe.mpr le_top)),
    ← snoc_two, contract_coarse_slot]
  apply Finset.sum_congr rfl
  intro Y _
  unfold conditionalJet
  rw [snoc_two]
  congr 1
  funext k
  fin_cases k
  · exact congrArg (Prod.mk 0) (fine_coordinate_slot y j).symm
  · exact congrArg (Prod.mk 0) (fine_coordinate_slot x i).symm
  · rfl

end

end SigmaModel.ConditionalInverse
