module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Composition differences needed to remove noise in L1842–L1857. The bounds are local
at the two evaluation points and do not require global smoothness. -/

public section

namespace SigmaModel.LiftFlatScore.JetAt

variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem partition_difference {j : ℕ} (p : OrderedFinpartition j)
    (g₁ g₂ : E [×p.length]→L[ℝ] F)
    (f₁ f₂ : ∀ i, D [×p.partSize i]→L[ℝ] E)
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hg : ‖g₁‖ ≤ B) (hgd : ‖g₁ - g₂‖ ≤ B * δ)
    (hf₁ : ∀ i, ‖f₁ i‖ ≤ A) (hf₂ : ∀ i, ‖f₂ i‖ ≤ A)
    (hfd : ∀ i, ‖f₁ i - f₂ i‖ ≤ δ) :
    ‖p.compAlongOrderedFinpartition g₁ f₁ - p.compAlongOrderedFinpartition g₂ f₂‖ ≤
      (j + 1 : ℕ) * B * δ * A ^ j := by
  classical
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have h₁ : ‖f₁‖ ≤ A := (pi_norm_le_iff_of_nonneg hA₀).mpr hf₁
  have h₂ : ‖f₂‖ ≤ A := (pi_norm_le_iff_of_nonneg hA₀).mpr hf₂
  have hd : ‖f₁ - f₂‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr hfd
  refine (p.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
    g₁ g₂ f₁ f₂).trans ?_
  have hmax : max ‖f₁‖ ‖f₂‖ ≤ A := max_le h₁ h₂
  have hmax₀ : 0 ≤ max ‖f₁‖ ‖f₂‖ := le_max_of_le_left (norm_nonneg _)
  have hp : ∏ i, ‖f₂ i‖ ≤ A ^ p.length := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (f₂ i)) (fun i _ => hf₂ i)
  have hpow : max ‖f₁‖ ‖f₂‖ ^ (p.length - 1) ≤ A ^ j :=
    (pow_le_pow_left₀ hmax₀ hmax _).trans (pow_le_pow_right₀ hA (by
      have := p.length_le
      omega))
  have hp' := hp.trans (pow_le_pow_right₀ hA p.length_le)
  have hj : (p.length : ℝ) ≤ j := by exact_mod_cast p.length_le
  calc
    _ ≤ B * j * A ^ j * δ + B * δ * A ^ j := by
      gcongr
    _ = _ := by push_cast; ring

/-- The difference of two composition jets is controlled by the differences of the
inner derivatives and the derivatives of the outer function at the two inner values. -/
theorem comp_difference {r : ℕ} {f₁ f₂ : D → E} {g : E → F} {x : D}
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf₁ : ContDiffAt ℝ r f₁ x) (hf₂ : ContDiffAt ℝ r f₂ x)
    (hg₁ : JetAt r g (f₁ x) B) (hg₂ : ContDiffAt ℝ r g (f₂ x))
    (h₁ : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f₁ x‖ ≤ A)
    (h₂ : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j f₂ x‖ ≤ A)
    (hd : ∀ j ≤ r, 0 < j →
      ‖iteratedFDeriv ℝ j f₁ x - iteratedFDeriv ℝ j f₂ x‖ ≤ δ)
    (hgd : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g (f₁ x) -
      iteratedFDeriv ℝ j g (f₂ x)‖ ≤ B * δ)
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j ((g ∘ f₁) - (g ∘ f₂)) x‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * (j + 1 : ℕ) * B * δ * A ^ j := by
  classical
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_sub_apply (hg₁.smooth.comp x hf₁ |>.of_le hj')
    (hg₂.comp x hf₂ |>.of_le hj'), iteratedFDeriv_comp hg₁.smooth hf₁ hj',
    iteratedFDeriv_comp hg₂ hf₂ hj', FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.taylorComp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : OrderedFinpartition j, (j + 1 : ℕ) * B * δ * A ^ j := by
      apply Finset.sum_le_sum
      intro p _
      apply partition_difference p _ _ _ _ hA hB hδ
      · exact hg₁.norm_le _ (p.length_le.trans hj)
      · exact hgd _ (p.length_le.trans hj)
      · exact fun i => h₁ _ ((p.partSize_le i).trans hj) (p.partSize_pos i)
      · exact fun i => h₂ _ ((p.partSize_le i).trans hj) (p.partSize_pos i)
      · exact fun i => hd _ ((p.partSize_le i).trans hj) (p.partSize_pos i)
    _ = _ := by simp [mul_assoc]

end SigmaModel.LiftFlatScore.JetAt
