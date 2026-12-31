module

public import SigmaModel.Proofs.Step.WindowRetained.OriginLabels
public import SigmaModel.Proofs.Step.WindowRetained.CalmMargins

/-! On the calm event, the finite physical singleton and ordered covariance
fields are the grouped unmasked exponents, and the repetition correction vanishes,
LowWindowRetainedBound, L2012–L2038. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The anchored order-two factor sum selects precisely the retained
order-two kinds at its origin. -/
theorem anchored_two_sum (L : Finset (StepLabel G G')) (s : StepState n G G') (o : G') :
    anchoredFactor X (L.filter (fun a => a.order = 2)) o s =
      ∑ a ∈ L.filter (fun a => ∃ k ∈ ordinaryKinds 0, ∃ R, a = .term k o R 0),
        X.factor s a := by
  unfold anchoredFactor
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.order = 2
  · obtain ⟨k,u,R,rfl,hk⟩ := order_two_label a ha
    have hks : k ≠ .smooth := by intro h; subst k; simp [TermKind.order] at hk
    have hm : k ∈ ordinaryKinds 0 := (ordinaryKinds_mem 0 k).mpr (by simpa using ⟨hk,hks⟩)
    by_cases hu : u = o
    · subst u
      simp [ha,hm,StepOn.anchor]
    · simp [ha,StepOn.anchor,hu]
  · have hn : ¬ ∃ k ∈ ordinaryKinds 0, ∃ R, a = .term k o R 0 := by
      rintro ⟨k,hk,R,rfl⟩
      have h := (ordinaryKinds_mem 0 k).mp hk
      exact ha (by simp [StepLabel.order,h.1])
    simp [ha,hn]

/-- The ordinary anchored first-power sum is the sum at orders two and four. -/
theorem anchored_first_sum (L : Finset (StepLabel G G')) (s : StepState n G G') (o : G')
    (hL : ∀ a ∈ L, a.order < 6) :
    anchoredFactor X (L.filter IsOrdinaryFirst) o s =
      (∑ a ∈ L.filter (fun a => ∃ k ∈ ordinaryKinds 0, ∃ R, a = .term k o R 0),
        X.factor s a) +
      ∑ a ∈ L.filter (fun a => ∃ k ∈ ordinaryKinds 1, ∃ R, a = .term k o R 0),
        X.factor s a := by
  unfold anchoredFactor
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases h : IsOrdinaryFirst a
  · obtain ⟨k,u,R,rfl,hk⟩ := h
    have hh : k.order < 6 := by simpa [StepLabel.order] using hL _ ha
    by_cases hu : u = o
    · subst u
      rcases kind_order_cases k with h₂ | h₄ | h₆
      · have h0 : k ∈ ordinaryKinds 0 := (ordinaryKinds_mem 0 k).mpr (by simpa using ⟨h₂,hk⟩)
        have h1 : k ∉ ordinaryKinds 1 := by
          intro h
          have H := (ordinaryKinds_mem 1 k).mp h
          norm_num [h₂] at H
        simp [IsOrdinaryFirst,hk,h0,h1,StepOn.anchor]
      · have h0 : k ∉ ordinaryKinds 0 := by
          intro h
          have H := (ordinaryKinds_mem 0 k).mp h
          norm_num [h₄] at H
        have h1 : k ∈ ordinaryKinds 1 := (ordinaryKinds_mem 1 k).mpr (by simpa using ⟨h₄,hk⟩)
        simp [IsOrdinaryFirst,hk,h0,h1,StepOn.anchor]
      · omega
    · simp [IsOrdinaryFirst,hk,StepOn.anchor,hu]
  · have hn (j : Fin 2) : ¬ ∃ k ∈ ordinaryKinds j, ∃ R, a = .term k o R 0 := by
      rintro ⟨k,hk,R,rfl⟩
      exact h ⟨k,o,R,rfl,((ordinaryKinds_mem j k).mp hk).2⟩
    simp [h,hn]

/-- On the calm event the correction to the repeated-label covariance is zero. -/
theorem calm_repetition_zero (P : Finset G') (L : Finset (StepLabel G G'))
    (hL : ∀ a ∈ L, X.supp a ⊆ P) (s : StepState n G G') (o : G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hKu : 0 < X.Kc * X.u)
    (hcalm : CalmReadMargins X s P) :
    repetitionCorrection X (L.filter (fun a => a.order = 2)) o s = 0 := by
  unfold repetitionCorrection
  apply sum_eq_zero
  intro a ha
  obtain ⟨k,u,R,rfl,hk⟩ := order_two_label a (mem_filter.mp ha).2
  have hs : wide X.g X.T' X.M 20 (insert u R) ⊆ P := by
    simpa [StepOn.supp,StepLabel.IsMark,StepOn.place] using
      hL (.term k u R 0) (mem_filter.mp ha).1
  have h := calm_att_one X s hg hc hM hKu hs hcalm
  simp [repeatedLabel,StepOn.factor,StepOn.powerPart,StepOn.place,h]
  right
  ring

end SigmaModel.WindowRetained
