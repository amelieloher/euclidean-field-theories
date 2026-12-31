module

public import SigmaModel.Proofs.Loc.ActionDerivative.Selector

/-! A relative derivative bound for the sum of the two branches of
`LocBlockDerivative` (L2754–L2758). -/

@[expose] public section

namespace SigmaModel.LocDerivative

/-- The two terms of the averaged block density before its common normalization. -/
noncomputable def selectorMix {E : Type*} (ρ F G : E → ℝ) (t : E) : ℝ :=
  selector (ρ t) * F t + (1 - selector (ρ t)) * G t

theorem selectorMix_smooth_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ F G : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hFp : ∀ t, 0 < F t) (hGp : ∀ t, 0 < G t) :
    ContDiff ℝ (⊤ : ℕ∞) (selectorMix ρ F G) ∧ ∀ t, 0 < selectorMix ρ F G t := by
  have hs := Bg.SelectorFlatDeriv.proof
  have h := hs.1.comp hρ
  refine ⟨(h.mul hF).add ((contDiff_const.sub h).mul hG), fun t => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs.2.1 (ρ t)
  rcases h₂.lt_or_eq with ht | ht
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ (hFp t).le)
      (mul_pos (sub_pos.mpr ht) (hGp t))
  · simpa only [selectorMix, ht, one_mul, sub_self, zero_mul, add_zero] using hFp t

theorem selectorMix_jet (r : ℕ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ J : ℝ, 1 ≤ J ∧ ∃ p : ℕ,
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
      {b : ℝ}, 1 ≤ b → ∀ (ρ F G : E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ρ → ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ j, 1 ≤ j → j ≤ r → ‖iteratedFDeriv ℝ j ρ x‖ ≤ B ^ j) →
      JetBound r F x (F x) (D * b) → JetBound r G x (G x) (D * b) →
      Real.exp (-b) ≤ F x → F x ≤ Real.exp b →
      Real.exp (-b) ≤ G x → G x ≤ Real.exp b →
      JetBound r (selectorMix ρ F G) x (selectorMix ρ F G x) (J * b ^ p) := by
  obtain ⟨R, hR, p, hbranch⟩ := selector_branch_jet r hB hD
  let J : ℝ := 1 + 2 * R
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  refine ⟨J, hJ, p, ?_⟩
  intro E _ _ x b hb ρ F G hρ hf hg hρj hF hG hFlo hFhi hGlo hGhi
  let U t := selector (ρ t) * F t
  let V t := (1 - selector (ρ t)) * G t
  let f := selectorMix ρ F G
  have hsel := Bg.SelectorFlatDeriv.proof
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := (hsel.1.comp hρ).mul hf
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := (contDiff_const.sub (hsel.1.comp hρ)).mul hg
  have hFpos := (Real.exp_pos _).le.trans hFlo
  have hGpos := (Real.exp_pos _).le.trans hGlo
  obtain ⟨hws, hwt⟩ := hsel.2.1 (ρ x)
  have hwc := sub_nonneg.mpr hwt
  have hposU : 0 ≤ U x := mul_nonneg hws hFpos
  have hposV : 0 ≤ V x := mul_nonneg hwc hGpos
  have hlow : Real.exp (-b) ≤ f x := by
    calc
      Real.exp (-b) = selector (ρ x) * Real.exp (-b) +
          (1 - selector (ρ x)) * Real.exp (-b) := by ring
      _ ≤ f x := add_le_add (mul_le_mul_of_nonneg_left hFlo hws)
        (mul_le_mul_of_nonneg_left hGlo hwc)
  have hpos : 0 < f x := (Real.exp_pos _).trans_le hlow
  have hUb := hbranch (x := x) hb hpos hlow selector (Or.inl rfl)
    ρ F hρ hf hρj hF hFpos hFhi (le_add_of_nonneg_right hposV)
  have hVb := hbranch (x := x) hb hpos hlow (fun t => 1 - selector t) (Or.inr rfl)
    ρ G hρ hg hρj hG hGpos hGhi (le_add_of_nonneg_left hposU)
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · change ‖iteratedFDeriv ℝ 0 f x‖ ≤ f x * (J * b ^ p) ^ 0
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hpos.le, pow_zero, mul_one]
  · change ‖iteratedFDeriv ℝ j (U + V) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (hU.contDiffAt.of_le (by simp))
      (hV.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ((add_le_add (hUb j hj) (hVb j hj)).trans ?_)
    have hJb : 1 ≤ J * b ^ p := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hb)
    calc
      _ = f x * (2 * R * b ^ p) := by ring
      _ ≤ f x * (J * b ^ p) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by dsimp [J]; linarith) (by positivity)) hpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_pow_of_one_le hJb hj₀) hpos.le

end SigmaModel.LocDerivative
