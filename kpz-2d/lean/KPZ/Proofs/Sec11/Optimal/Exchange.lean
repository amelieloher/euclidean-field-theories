module

public import KPZ.Statements.Sec11.Optimal
import Mathlib.Tactic.Linarith

/-! # Exchange at a good scale (Lemma 11.13) -/

namespace KPZ

private theorem split_value {L : Landscape} {s u t : ℝ} (hsu : s < u) (hut : u < t)
    {X : Path} (hX : IsOptimalPath L s t (hsu.trans hut) X) :
    landscapeValue L s t (hsu.trans hut) (X s) (X t) =
      landscapeValue L s u hsu (X s) (X u) + landscapeValue L u t hut (X u) (X t) := by
  let times : Fin 3 → ℝ := ![s, u, t]
  have htimes : StrictMono times := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hsu
    · exact hut
  calc
    _ = ∑ i : Fin 2, landscapeValue L (times i.castSucc) (times i.succ)
        (htimes Fin.castSucc_lt_succ) (X (times i.castSucc)) (X (times i.succ)) :=
      hX 1 times htimes rfl rfl
    _ = _ := by rw [Fin.sum_univ_two]; rfl

private theorem exchange_le {L : Landscape} {τ r q : ℝ} (hr : 0 < r)
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    (paths : HasOptimalPaths L) (good : IsGoodScaleAt L τ r q)
    {s₁ s₂ t₁ t₂ : ℝ} {y₁ y₂ x₁ x₂ : Plane}
    (h₁₁ : s₁ < t₁) (h₁₂ : s₁ < t₂) (h₂₁ : s₂ < t₁) (h₂₂ : s₂ < t₂)
    (hy₁ : IsAllowedStart τ r q s₁ y₁) (hy₂ : IsAllowedStart τ r q s₂ y₂)
    (hx₁ : IsAllowedEnd τ r q t₁ x₁) (hx₂ : IsAllowedEnd τ r q t₂ x₂) :
    landscapeValue L s₁ t₁ h₁₁ y₁ x₁ + landscapeValue L s₂ t₂ h₂₂ y₂ x₂ ≤
      landscapeValue L s₁ t₂ h₁₂ y₁ x₂ + landscapeValue L s₂ t₁ h₂₁ y₂ x₁ := by
  obtain ⟨X, hXs, hXt, hX⟩ := paths s₁ t₁ h₁₁ y₁ x₁
  obtain ⟨Y, hYs, hYt, hY⟩ := paths s₂ t₂ h₂₂ y₂ x₂
  obtain ⟨u, hu, hXY⟩ := good s₁ t₁ s₂ t₂ h₁₁ h₂₂ X Y
    (hXs ▸ hy₁) (hYs ▸ hy₂) (hXt ▸ hx₁) (hYt ▸ hx₂) hX hY
  have hs₁ : s₁ < u := by linarith only [hy₁.1, hu.1, hr]
  have hs₂ : s₂ < u := by linarith only [hy₂.1, hu.1, hr]
  have ht₁ : u < t₁ := by linarith only [hx₁.1, hu.2, hr]
  have ht₂ : u < t₂ := by linarith only [hx₂.1, hu.2, hr]
  have hsplitX := split_value hs₁ ht₁ hX
  have hsplitY := split_value hs₂ ht₂ hY
  rw [hXs, hXt, hXY] at hsplitX
  rw [hYs, hYt] at hsplitY
  have hcross₁ := (compose s₁ u t₂ hs₁ ht₂ y₁ x₂).1 (Y u)
  have hcross₂ := (compose s₂ u t₁ hs₂ ht₁ y₂ x₁).1 (Y u)
  linarith only [hsplitX, hsplitY, hcross₁, hcross₂]

public theorem eq_landscape_sub_of_good_scale_holds : eq_landscape_sub_of_good_scale.Stmt := by
  intro L τ r q hr compose paths good s₁ t₁ t₂ y₁ x₁ x₂ h₁₁ h₁₂ hy₁ hx₁ hx₂
  have exchange (s₂ : ℝ) (y₂ : Plane) (h₂₁ : s₂ < t₁) (h₂₂ : s₂ < t₂)
      (hy₂ : IsAllowedStart τ r q s₂ y₂) := by
    have forward := exchange_le hr compose paths good h₁₁ h₁₂ h₂₁ h₂₂ hy₁ hy₂ hx₁ hx₂
    have backward := exchange_le hr compose paths good h₁₂ h₁₁ h₂₂ h₂₁ hy₁ hy₂ hx₂ hx₁
    show landscapeValue L s₁ t₁ h₁₁ y₁ x₁ - landscapeValue L s₁ t₂ h₁₂ y₁ x₂ =
      landscapeValue L s₂ t₁ h₂₁ y₂ x₁ - landscapeValue L s₂ t₂ h₂₂ y₂ x₂
    linarith only [forward, backward]
  refine ⟨exchange, ?_⟩
  intro f T a₁ a₂ hT₁ hT₂ _ bound₁ bound₂ ⟨p, hp, attained₁⟩ ⟨q', hq, attained₂⟩
  have hp' := exchange (-T) p hT₁ hT₂ hp
  have hq' := exchange (-T) q' hT₁ hT₂ hq
  linarith only [attained₁, attained₂, bound₁ q', bound₂ p, hp', hq']

end KPZ
