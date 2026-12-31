module

public import SigmaModel.Statements.Mob.Trials

/-! MobTrials, simultaneous constants for the trial estimates (L5507–L5516). -/

public section

namespace SigmaModel

private theorem trial_union {S T : Set MobTrialEstimate}
    (hS : MobTrialStatement S) (hT : MobTrialStatement T) :
    MobTrialStatement (S ∪ T) := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨LS, hLS, hS⟩ := hS n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨LT, hLT, hT⟩ := hT n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max LS LT, hLS.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hreg κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨HS, hHS, hS⟩ := hS L ((le_max_left _ _).trans hL) hdy K A σ hA hreg
    κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨HT, hHT, hT⟩ := hT L ((le_max_right _ _).trans hL) hdy K A σ hA hreg
    κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max HS HT, hHS.trans (le_max_left _ _), ?_⟩
  intro H hH m hm ρ hρ
  obtain ⟨cS, hcS, hS⟩ := hS H ((le_max_left _ _).trans hH) m hm ρ hρ
  obtain ⟨cT, hcT, hT⟩ := hT H ((le_max_right _ _).trans hH) m hm ρ hρ
  refine ⟨max cS cT, hcS.trans_le (le_max_left _ _), ?_⟩
  intro c₀ hc₀ gap hgap α hα D₂ hD₂ C₁ p hC₁ hp
  obtain ⟨CS, PS, hCS, hPS, hS⟩ :=
    hS c₀ ((le_max_left _ _).trans hc₀) gap hgap α hα D₂ hD₂ C₁ p hC₁ hp
  obtain ⟨CT, PT, hCT, hPT, hT⟩ :=
    hT c₀ ((le_max_right _ _).trans hc₀) gap hgap α hα D₂ hD₂ C₁ p hC₁ hp
  refine ⟨max CS CT, max PS PT, hCS.trans (le_max_left _ _),
    hPS.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨BS, hBS, hS⟩ := hS Pper ((le_max_left _ _).trans hPper)
  obtain ⟨BT, hBT, hT⟩ := hT Pper ((le_max_right _ _).trans hPper)
  refine ⟨max BS BT, hBS.trans_le (le_max_left _ _), ?_⟩
  intro β b B Y s hsetup R _ r Bᵣ J i k hwin hB
  obtain ⟨hpos, hS⟩ := hS β b B Y hsetup R r Bᵣ J i k hwin
    ((le_max_left _ _).trans hB)
  obtain ⟨_, hT⟩ := hT β b B Y hsetup R r Bᵣ J i k hwin
    ((le_max_right _ _).trans hB)
  refine ⟨hpos, ?_⟩
  intro a Q b' c' hb hc kind hk error
  have herr : 0 ≤ error := by
    have hB' : 0 < B J := zero_lt_one.trans hwin.2.2.1
    have hr : 0 < r := by
      exact zero_lt_one.trans_le hwin.2.1.1
    cases kind <;> dsimp [error, mobEpsilon] <;> positivity
  rcases hk with hk | hk
  · obtain ⟨E, hE, hext, hnorm, hae⟩ := hS a b' c' hb hc kind hk
    exact ⟨E, hE, hext, hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) herr)), hae⟩
  · obtain ⟨E, hE, hext, hnorm, hae⟩ := hT a b' c' hb hc kind hk
    exact ⟨E, hE, hext, hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) herr)), hae⟩

theorem MobTrialProjectedProof.assemble_trials (hValue : MobTrialValue.Stmt) (hGradient : MobTrialGradient.Stmt)
    (hDifference : MobTrialProjectedDifference.Stmt) (hProjected : MobTrialProjected.Stmt)
    (hPairing : MobTrialPairing.Stmt) : MobTrials.Stmt := by
  have h := trial_union (trial_union (trial_union (trial_union hValue hGradient)
    hDifference) hProjected) hPairing
  have he : ({.value} ∪ ({.gradient} : Set MobTrialEstimate) ∪ {.projectedDifference} ∪
      {.projected} ∪ {.pairing}) = Set.univ := by
    ext x
    cases x <;> simp
  rw [he] at h
  exact h

end SigmaModel
