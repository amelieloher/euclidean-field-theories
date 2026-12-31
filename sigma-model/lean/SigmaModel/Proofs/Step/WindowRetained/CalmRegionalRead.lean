module

public import SigmaModel.Proofs.Step.WindowRetained.CalmRegionalBounds

/-! Uniform choice of the common inner-origin jet budget, LowWindowRetainedBound,
L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical CommonRead LowExpansionAux

theorem regional_calm_read (n : ℕ) : ∃ A Jc : ℝ → ℝ,
    (∀ K ≥ 1, 1 ≤ A K ∧ 100 ≤ Jc K) ∧
    ∀ (X₀ : StepData) (K J₀ : ℝ) (s : ℕ),
      1 ≤ K → Jc K ≤ J₀ → 108000 ≤ s → X₀.IsLarge s J₀ →
      RetainedBasic n X₀ K → PlaneGaussianInputs n X₀ K → PlaneCalmMargins n X₀ K →
      ∀ Y L, (∀ a, a ∈ L ↔ a.order < 6 ∧
        (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).supp a ⊆ Periods.plane.ball X₀.M' Y) →
      CalmRegionalBounds (n := n) X₀ Y L K (A K*X₀.big^162000450) := by
  obtain ⟨C,hC,h⟩ := calm_common_approx n
  obtain ⟨D,hD,hcoef⟩ := calm_coefficient_jets n
  let F (K : ℝ) := rotationPrefactor C K+100*C^12000*K+6
  let A (K : ℝ) := 7*F K+9*K*D^12000
  let Jc (K : ℝ) := max (max (1000*(K+2)) (4*(3:ℝ)^8))
    (max (100*(C*K)^6) (9*C^12000*K))
  have hF (K : ℝ) (hK : 1 ≤ K) : 6 ≤ F K := by
    dsimp [F]
    have h₁ : 0 ≤ rotationPrefactor C K := by unfold rotationPrefactor; positivity
    have h₂ : 0 ≤ 100*C^12000*K := by positivity
    linarith only [h₁,h₂]
  have hA (K : ℝ) (hK : 1 ≤ K) : 1 ≤ A K := by
    dsimp only [A]
    linarith only [hF K hK,show 0 ≤ 9*K*D^12000 by positivity]
  have hJ₁ (K : ℝ) : 1000*(K+2) ≤ Jc K :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hJ₂ (K : ℝ) : 4*(3:ℝ)^8 ≤ Jc K :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨A,Jc,fun K hK => ⟨hA K hK,(by linarith : (100:ℝ) ≤ 1000*(K+2)).trans
    (hJ₁ K)⟩,?_⟩
  intro X₀ K J₀ s hK hJ hs hX hb hG hm Y L hL
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  let W := lowMomentWindow X₀ Y
  let B := paddedRegion X Y
  let J := X.windowLegs W
  have hJ' : 100 ≤ J₀ := (by linarith : (100:ℝ) ≤ 1000*(K+2)).trans
    ((hJ₁ K).trans hJ)
  have hbig := hX.normal.big
  have he := hX.normal.eps_pos
  have hbound (a : ℝ) (ha : a ≤ 7) (k : ℕ) :
      a*(F K*X₀.big^162000450)*X₀.eps^k ≤
        (A K*X₀.big^162000450)*X₀.eps^k := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg he.le _)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hbig) _)
    exact (mul_le_mul_of_nonneg_right ha (by linarith only [hF K hK])).trans
      (le_add_of_nonneg_right (by positivity))
  apply regional_calm_transfer X₀ Y L hK (by positivity [hA K hK]) hJ' hX hb hG hm hL
  · intro o hshort Z hZ hbuf
    have H := h X₀ K J₀ s hb.plane hK hX hs ((hJ₁ K).trans hJ)
      ((hJ₂ K).trans hJ)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hJ))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hJ)) hb.coefficient hb.formal
      Y o B Z (gather_subset_padding X₀ Y) hshort hZ J hbuf
    refine ⟨smoothLe_mono_real H.1 (hbound 4 (by norm_num) 6),
      smoothLe_mono_real H.2.1 (hbound 6 (by norm_num) 4),
      smoothLe_mono_real H.2.2.1 (hbound 7 le_rfl 2),?_⟩
    apply smoothLe_mono_real H.2.2.2
    simpa only [one_mul] using hbound 1 (by norm_num) 2
  · intro o j hj Z hZ
    have H := (hcoef X₀ K J₀ s hK hX (by omega)
      (by linarith [(hJ₁ K).trans hJ]) ((hJ₂ K).trans hJ) hb.coefficient Y o B Z hZ j hj J).2
    apply smoothLe_mono_real H
    rw [show X₀.eps^(retainedCouplingOrder j) =
        (if j < 2 then X₀.eps^6 else X₀.eps^j) by simp [retainedCouplingOrder]]
    apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> positivity)
    rw [mul_pow,← pow_mul,show (9*12000:ℕ)=108000 by decide,← mul_assoc]
    exact mul_le_mul (by dsimp only [A]; linarith only [hF K hK])
      (pow_le_pow_right₀ hbig (by decide)) (by positivity) (zero_le_one.trans (hA K hK))

end SigmaModel.WindowRetained
