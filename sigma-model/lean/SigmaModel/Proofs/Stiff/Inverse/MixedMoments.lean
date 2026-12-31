module

public import SigmaModel.Proofs.Stiff.Inverse.Contraction
public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets
public import SigmaModel.Proofs.Stiff.Taylor.Quartic

/-!
# ConditionalInverse: localized moments of the canonical response source
P2:L2559–2562 and P2:L2577.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}
  {F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ} {V : Config g.Y (d+1)}

/-- Linearity in the coarse direction of a fine–coarse two-jet. -/
theorem twoJet_coarse_smul (z : EuclidCoords g.X d) (x : g.X) (Y : g.Y)
    (u : Amb d) (w : Amb (d+1)) (a : ℝ) :
    conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,a • w)] =
      a * conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,w)] := by
  let J := iteratedFDeriv ℝ 2 (fun p : VariationDomain g d =>
    normalizedExtension (fun V' => F V' p.2) p.1) ((fun Y => (V Y : Amb (d+1))), z)
  let b : VariationDomain g d := (0, fun c => if c.1 = x then u c.2 else 0)
  let s : VariationDomain g d := (Pi.single Y w,0)
  have ha : ((Pi.single Y (a • w),0) : VariationDomain g d) = a • s := by
    apply Prod.ext
    · change (Pi.single Y (a • w) : g.Y → Amb (d+1)) = a • Pi.single Y w
      funext Z
      by_cases h : Z = Y
      · subst Z
        simp [Pi.smul_apply]
      · simp [Pi.smul_apply, Pi.single_eq_of_ne h]
    · simp [s]
  have h := map_smul (J.toMultilinearMap.curryRight ![b]) a s
  simp only [MultilinearMap.curryRight_apply, smul_eq_mul] at h
  have he (v : Amb (d+1)) :
      conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,v)] =
        J ![b, (Pi.single Y v,0)] := by
    unfold conditionalJet
    change J _ = J _
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he, he, ha]
  have he' (t : VariationDomain g d) : Fin.snoc ![b] t = ![b,t] := by
    funext j
    fin_cases j <;> rfl
  simp only [he'] at h
  exact h

private theorem scale_direction (w : Amb (d+1)) : ∃ v : Amb (d+1),
    ‖v‖ ≤ 1 ∧ w = ‖w‖ • v := by
  by_cases hw : w = 0
  · exact ⟨0, by simp, by simp [hw]⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hn],
    by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

/-- Mixed jets of order two at one field give the localized canonical source moment. -/
theorem canonical_source_moment (D : ConditionalData g d)
    (w : g.Y → Amb (d+1)) {μ : Measure (EuclidCoords g.X d)} {p : ℝ≥0}
    (hp : 1 ≤ p) {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hs : ∀ z, ContDiffAt ℝ 2
      (fun p : VariationDomain g d => normalizedExtension (fun V' => F V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))), z))
    (hjet : ∀ x Y (u : Amb d) (v : Amb (d+1)), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let f := fun z => conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,v)]
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤
        A * Real.exp (-r * diameter (blockLabel g ∘ ![Sum.inl x, Sum.inr Y])))
    (x : g.X) :
    let f := fun z => euclidSite (euclidGrad (coarseVariation F V w) z) x
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ (d : ℝ) * A * D.H r w x := by
  choose v hv hvs using fun Y => scale_direction (w Y)
  let f := fun z => euclidSite (euclidGrad (coarseVariation F V w) z) x
  have hi (i : Fin d) : MemLp (fun z => f z i) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => f z i) ≤ A * D.H r w x := by
    let u : Amb d := WithLp.toLp 2 (Pi.single i 1)
    let J := fun (Y : g.Y) z =>
      conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,v Y)]
    let J' := fun (Y : g.Y) => ‖w Y‖ • J Y
    have hJ := fun Y => hjet x Y u (v Y) (norm_direction i).le (hv Y)
    have hm (Y : g.Y) : MemLp (J' Y) (p : ℝ≥0∞) μ := (hJ Y).1.const_smul ‖w Y‖
    have hB (Y : g.Y) : euclidLp μ p (J' Y) ≤
        A * (Real.exp (-r * siteDist (g.index x) Y) * ‖w Y‖) := by
      let I : Fin 2 → g.X ⊕ g.Y := ![Sum.inl x, Sum.inr Y]
      have hd : siteDist (g.index x) Y ≤ diameter (blockLabel g ∘ I) :=
        ConditionalTaylor.siteDist_le_diameter (blockLabel g ∘ I) 0 1
      have hrate : -(r) * (diameter (blockLabel g ∘ I) : ℝ) ≤ -r * siteDist (g.index x) Y :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast hd) (neg_nonpos.mpr hr)
      change lpNorm (‖w Y‖ • J Y) _ _ ≤ _
      rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (norm_nonneg _), NNReal.coe_mk]
      have hle : euclidLp μ p (J Y) ≤ A * Real.exp (-r * siteDist (g.index x) Y) :=
        (hJ Y).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hA)
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)
    have he : (fun z => f z i) = ∑ Y, J' Y := by
      funext z
      change euclidGrad (coarseVariation F V w) z (x,i) = _
      rw [coarseVariation_gradient_sum w z x i hs, Finset.sum_apply]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hh : conditionalJet F V z ![Sum.inl x, Sum.inr Y] ![(u,0), (0,w Y)] =
          ‖w Y‖ * J Y z := by
        conv_lhs => rw [hvs Y]
        exact twoJet_coarse_smul z x Y u (v Y) ‖w Y‖
      exact hh
    rw [he]
    have hmem : MemLp (∑ Y, J' Y) (p : ℝ≥0∞) μ := by
      convert memLp_finsetSum Finset.univ (fun Y _ => hm Y) using 1
      funext a
      exact Finset.sum_apply a _ _
    refine ⟨hmem, ?_⟩
    refine (lpNorm_sum_le (fun Y _ => hm Y) (by exact_mod_cast hp)).trans ?_
    rw [ConditionalData.H, Finset.mul_sum]
    exact Finset.sum_le_sum fun Y _ => hB Y
  have hf := block_lp_of_components hp f (fun _ => A * D.H r w x) hi
  refine ⟨hf.1, hf.2.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end SigmaModel.ConditionalInverse
