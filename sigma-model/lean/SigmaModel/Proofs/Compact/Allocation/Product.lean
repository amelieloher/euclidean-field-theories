module

public import SigmaModel.Statements.Compact.Tests

/-!
# CompactAllocate (P2:L1144–1154)

-/

public section

open SigmaModel.Compact

namespace SigmaModel

private theorem B_nonneg (d : Tests) {s t : ℝ} (hs : 0 < s) : 0 ≤ d.B s t := by
  unfold Tests.B penalty
  refine intervalIntegral.integral_nonneg (by positivity) ?_
  intro v hv
  unfold growth
  have : 0 ≤ ∫ u in (0 : ℝ)..v / s, (1 - d.penProfile.f u) / u := by
    refine intervalIntegral.integral_nonneg (div_nonneg hv.1 hs.le) ?_
    intro u hu
    exact div_nonneg (by linarith [(d.penProfile.bounds u).2]) hu.1
  linarith [Real.one_le_exp (x := (1 / 4) * ∫ u in (0 : ℝ)..v / s, (1 - d.penProfile.f u) / u)
    (by positivity)]

private theorem prodLabel (g : Grid) (G : g.TestLabel → ℝ) : (∏ j, G j) =
    (∏ j, G (.inl j)) *
        (((∏ e, G (.inr (.inl (.inl e)))) *
          ((∏ e, G (.inr (.inl (.inr (.inl e))))) * ∏ x, G (.inr (.inl (.inr (.inr x)))))) *
        ((∏ Y, G (.inr (.inr (.inl Y)))) * ∏ x, G (.inr (.inr (.inr x))))) := by
  have h : ∀ (G : g.InputChord ⊕ (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X) → ℝ),
      (∏ j, G j) = (∏ j, G (.inl j)) *
        (((∏ e, G (.inr (.inl (.inl e)))) *
          ((∏ e, G (.inr (.inl (.inr (.inl e))))) * ∏ x, G (.inr (.inl (.inr (.inr x)))))) *
        ((∏ Y, G (.inr (.inr (.inl Y)))) * ∏ x, G (.inr (.inr (.inr x))))) := by
    intro G
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type (fun j => G (.inr j)),
      Fintype.prod_sum_type (fun j => G (.inr (.inl j))),
      Fintype.prod_sum_type (fun j => G (.inr (.inl (.inr j)))),
      Fintype.prod_sum_type (fun j => G (.inr (.inr j)))]
  exact h G

theorem CompactAllocate.proof : CompactAllocate.Stmt := by
  intro n _ g φ d hd A q V S hA _ hdom b θ hb h1 _
  have hζ : 0 < d.ζ := hd.2.2.1
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : 0 < d.kpen := hd.2.1
  have hξ : ∀ r, 0 ≤ d.ξ r ∧ d.ξ r ≤ 1 := by
    intro r
    unfold Tests.ξ
    split_ifs with h
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      have hσ : 0 < d.σ := hd.2.2.2.2.2.2.2.2.2.2.1
      have hmono := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hw0 : d.wall 0 = 0 := h0 0 (by positivity)
      have := hmono (Set.mem_Iio.mpr (by positivity : (0 : ℝ) < 2 * d.σ ^ 2))
        (Set.mem_Iio.mpr h) (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)
      linarith
    · norm_num
  constructor
  · intro j
    have hexp : ∀ a : ℝ, 0 ≤ a → 0 ≤ Real.exp (-b * d.ζ * a) ∧ Real.exp (-b * d.ζ * a) ≤ 1 := by
      intro a ha
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      have : 0 ≤ b * d.ζ * a := by positivity
      linarith
    match j with
    | .inl j => exact hexp _ (by linarith [hdom j])
    | .inr (.inl (.inl e)) =>
      have := hexp (d.B d.δ (chord V e) / 4) (by have := B_nonneg d (t := chord V e) hδ; positivity)
      simp only [Allocation.pass]
      rwa [mul_div_assoc]
    | .inr (.inl (.inr (.inl e))) =>
      have := hexp ((θ - 1 / 4 - ∑ j, A.H j e) * d.B d.δ (chord V e))
        (mul_nonneg (by linarith [hA.2.2.1 e]) (B_nonneg d hδ))
      simp only [Allocation.pass]
      rwa [mul_assoc]
    | .inr (.inl (.inr (.inr x))) =>
      have := hexp ((1 - ∑ j, A.J j x) * d.B (d.kpen * d.δ) (residualChord q S x))
        (mul_nonneg (by linarith [hA.2.2.2 x]) (B_nonneg d (mul_pos hk hδ)))
      simp only [Allocation.pass]
      rwa [mul_assoc]
    | .inr (.inr (.inl Y)) => exact d.cut.bounds _
    | .inr (.inr (.inr x)) => exact hξ _
  · intro D F
    refine (prodLabel g _).trans ?_
    have hD : (∏ Y, if Y ∈ D then 1 else A.pass φ d b θ q V S (.inr (.inr (.inl Y)))) =
        ∏ Y ∈ Finset.univ \ D, d.χ V Y := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    have hF : (∏ x, if x ∈ F then 1 else A.pass φ d b θ q V S (.inr (.inr (.inr x)))) =
        ∏ x ∈ Finset.univ \ F, d.ξ (residualChord q S x) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
    dsimp only
    rw [hD, hF]
    simp only [Allocation.pass, ← Real.exp_sum]
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← mul_assoc]
    congr 2
    congr 1
    have hV : d.V V = d.ζ * ∑ e, d.B d.δ (chord V e) := rfl
    have hR : d.Dres q S = d.ζ * ∑ x, d.B (d.kpen * d.δ) (residualChord q S x) := rfl
    have hq : d.V q + g.Nzero φ d q V =
        d.ζ * ∑ j, d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j) := by
      rw [Fintype.sum_sum_type]
      simp only [Grid.inputScale, Grid.inputChord, one_mul, Tests.V, Grid.Nzero]
      ring
    have hq' : d.V q = d.ζ * (∑ j, d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j)) -
        g.Nzero φ d q V := by linarith
    rw [hV, hR, hq']
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ e, A.H j e * d.B d.δ (chord V e) =
        ∑ e, (∑ j, A.H j e) * d.B d.δ (chord V e) := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    have e2 : ∑ j, ∑ x, A.J j x * d.B (d.kpen * d.δ) (residualChord q S x) =
        ∑ x, (∑ j, A.J j x) * d.B (d.kpen * d.δ) (residualChord q S x) := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    rw [e1, e2]
    simp only [mul_assoc, ← Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp only [one_mul]
    ring

end SigmaModel
