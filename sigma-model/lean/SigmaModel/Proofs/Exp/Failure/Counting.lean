module

public import SigmaModel.Proofs.Exp.Failure.Witness
public import SigmaModel.Proofs.Exp.Failure.Gaussian

/-!
# Counting witnesses for FailureBound (L1585)

A site belongs to four bonds and to one block and its chart. Summing the local
energies therefore bounds the total number of failures by six times the energy
on their union of witness sites.
-/

public section

namespace SigmaModel.ExpFailure

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (B : Finset G') (μ : Finset (Mark G G'))

private def incident (x : G) : Finset (StepLabel G G') := by
  classical
  exact ((Finset.univ : Finset (Fin 2)).image (fun i => .prof (.inl (x, i)))) ∪
    ((Finset.univ : Finset (Fin 2)).image (fun i => .prof (.inl (x - X.T.step i, i)))) ∪
    {.prof (.inr (X.T.blockOf X.g X.T' x)), .chart (X.T.blockOf X.g X.T' x)}

private theorem incident_card (x : G) : (incident X x).card ≤ 6 := by
  classical
  unfold incident
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_union_le
    ((Finset.univ : Finset (Fin 2)).image fun i => StepLabel.prof (G' := G') (.inl (x, i)))
    ((Finset.univ : Finset (Fin 2)).image fun i =>
      StepLabel.prof (G' := G') (.inl (x - X.T.step i, i)))
  have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
    (f := fun i => StepLabel.prof (G' := G') (.inl (x, i)))
  have h₃ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
    (f := fun i => StepLabel.prof (G' := G') (.inl (x - X.T.step i, i)))
  have h₄ : ({StepLabel.prof (.inr (X.T.blockOf X.g X.T' x)),
      StepLabel.chart (G := G) (X.T.blockOf X.g X.T' x)} : Finset _).card ≤ 2 := by
    simp
  simp only [Finset.card_univ, Fintype.card_fin] at h₂ h₃
  omega

private theorem mem_incident (l : StepLabel G G') (x : X.free B μ)
    (h : x ∈ witnessSites X B μ l) : l ∈ incident X x := by
  classical
  cases l with
  | prof a =>
    cases a with
    | inl e =>
      simp only [witnessSites, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases h with h | h
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, by cases e; simp_all⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, ?_⟩
        have he : x.val - X.T.step e.2 = e.1 := by rw [h, Periods.tip]; abel
        cases e
        simp_all
    | inr o =>
      simp only [witnessSites, Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [incident, h]
  | chart o =>
    simp only [witnessSites, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp [incident, h]
  | _ => simp [witnessSites] at h

private theorem witness_card (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (l : StepLabel G G') :
    (witnessSites X B μ l).card ≤ max 2 X.g.block.card := by
  classical
  have block_bound (o : G') :
      (Finset.univ.filter fun x : X.free B μ => X.T.blockOf X.g X.T' x = o).card ≤
        X.g.block.card := by
    calc
      _ ≤ (X.g.block.image (X.T.siteOf X.g X.T' o)).card := by
        apply Finset.card_le_card_of_injOn Subtype.val
        · intro x hx
          have hxo : X.T.blockOf X.g X.T' x = o := (Finset.mem_filter.mp hx).2
          obtain ⟨k, hk, he⟩ := exists_siteOf hg hc x
          rw [hxo] at he
          exact Finset.mem_image.mpr ⟨k, hk, he⟩
        · exact Subtype.val_injective.injOn
      _ ≤ _ := Finset.card_image_le
  cases l with
  | prof a =>
    cases a with
    | inl e =>
      refine le_trans ?_ (le_max_left _ _)
      calc
        _ ≤ ({e.1, X.T.tip e} : Finset G).card := by
          apply Finset.card_le_card_of_injOn Subtype.val
          · intro x hx
            simpa [witnessSites] using hx
          · exact Subtype.val_injective.injOn
        _ ≤ 2 := by
          exact Finset.card_insert_le _ _
    | inr o => exact (block_bound o).trans (le_max_right _ _)
  | chart o => exact (block_bound o).trans (le_max_right _ _)
  | _ => simp [witnessSites]

/-- Union of the witness sites. -/
@[expose] def witnessUnion (J : Finset (StepLabel G G')) : Finset (X.free B μ) := by
  classical exact J.biUnion (witnessSites X B μ)

theorem witnessUnion_card (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (J : Finset (StepLabel G G')) :
    (witnessUnion X B μ J).card ≤ max 2 X.g.block.card * J.card := by
  classical
  calc
    _ ≤ ∑ l ∈ J, (witnessSites X B μ l).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ J, max 2 X.g.block.card := Finset.sum_le_sum fun l _ => witness_card X B μ hg hc l
    _ = _ := by simp [Nat.mul_comm]

theorem witness_energy (J : Finset (StepLabel G G')) (f : X.free B μ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (t : ℝ)
    (h : ∀ l ∈ J, ∃ x ∈ witnessSites X B μ l, t ≤ f x) :
    t * J.card ≤ 6 * ∑ x ∈ witnessUnion X B μ J, f x := by
  classical
  let U := witnessUnion X B μ J
  have hs (l : StepLabel G G') (hl : l ∈ J) : witnessSites X B μ l ⊆ U :=
    fun x hx => Finset.mem_biUnion.mpr ⟨l, hl, hx⟩
  have hlocal (l : StepLabel G G') (hl : l ∈ J) :
      t ≤ ∑ x ∈ witnessSites X B μ l, f x := by
    obtain ⟨x, hx, ht⟩ := h l hl
    exact ht.trans (Finset.single_le_sum (fun y _ => hf y) hx)
  calc
    _ = ∑ _l ∈ J, t := by simp [mul_comm]
    _ ≤ ∑ l ∈ J, ∑ x ∈ witnessSites X B μ l, f x :=
      Finset.sum_le_sum hlocal
    _ = ∑ x ∈ U, ∑ l ∈ J, if x ∈ witnessSites X B μ l then f x else 0 := by
      rw [← Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hs l hl hx, hx⟩, And.right⟩
    _ ≤ ∑ x ∈ U, 6 * f x := by
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hf x)
      exact_mod_cast (Finset.card_le_card (show J.filter
        (fun l => x ∈ witnessSites X B μ l) ⊆ incident X x from
        fun l hl => mem_incident X B μ l x (Finset.mem_filter.mp hl).2)).trans
          (incident_card X x)
    _ = _ := by rw [Finset.mul_sum]

end

end SigmaModel.ExpFailure
