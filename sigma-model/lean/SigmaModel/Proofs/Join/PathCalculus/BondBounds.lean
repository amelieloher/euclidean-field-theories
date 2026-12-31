module

public import SigmaModel.Defs.Join.Lattice

/-!
# Local energy increment bounds for JoinShortArcs (L2–L4, P2:L4070–4074)
An affected bond has energy in [0,2] and its variation is bounded by the sum
of the two endpoint chords. There are at most four incident bonds per site.
-/

public section

namespace SigmaModel.JoinPathCalculus

open scoped RealInnerProductSpace

/-- Characterization of incident bonds by their two endpoints. -/
theorem mem_bondsMeeting {t w : ℕ} {Q : Finset (Site t w)} {i : Fin 2} {x : Site t w} :
    x ∈ bondsMeeting Q i ↔ x ∈ Q ∨ x + step t w i ∈ Q := by
  simp only [bondsMeeting, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact Or.inl h
    · right; simpa using hy
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, by simp⟩

/-- At most two incident bonds in one direction per site of the support. -/
theorem card_bondsMeeting_le {t w : ℕ} (P : Finset (Site t w)) (i : Fin 2) :
    (bondsMeeting P i).card ≤ 2 * P.card := by
  unfold bondsMeeting
  exact (Finset.card_union_le _ _).trans (by
    simpa [two_mul] using Nat.add_le_add_left Finset.card_image_le P.card)

private theorem bondEnergy_inner {n t w : ℕ} (q : Config (Site t w) n)
    (x : Site t w) (i : Fin 2) :
    bondEnergy 1 q x i = 1 - ⟪(q x : Amb n), (q (x + step t w i) : Amb n)⟫ := by
  have hx : ‖(q x : Amb n)‖ = 1 := by simp
  have hy : ‖(q (x + step t w i) : Amb n)‖ = 1 := by simp
  rw [bondEnergy, norm_sub_sq_real, hx, hy]
  ring

private theorem bondEnergy_bounds {n t w : ℕ} (q : Config (Site t w) n)
    (x : Site t w) (i : Fin 2) : 0 ≤ bondEnergy 1 q x i ∧ bondEnergy 1 q x i ≤ 2 := by
  rw [bondEnergy_inner]
  have h := abs_real_inner_le_norm (q x : Amb n) (q (x + step t w i) : Amb n)
  have hx : ‖(q x : Amb n)‖ = 1 := by simp
  have hy : ‖(q (x + step t w i) : Amb n)‖ = 1 := by simp
  rw [hx, hy, mul_one, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Bond energy increment controlled by the sum of endpoint displacements and by two. -/
theorem bondEnergy_increment_le {n t w : ℕ} (q v : Config (Site t w) n)
    (x : Site t w) (i : Fin 2) :
    bondEnergy 1 v x i - bondEnergy 1 q x i ≤
      min 2 (‖(q x : Amb n) - (v x : Amb n)‖ +
        ‖(q (x + step t w i) : Amb n) - (v (x + step t w i) : Amb n)‖) := by
  apply le_min
  · linarith [(bondEnergy_bounds q x i).1, (bondEnergy_bounds v x i).2]
  · let y := x + step t w i
    rw [bondEnergy_inner, bondEnergy_inner]
    have hqx : ‖(v x : Amb n)‖ = 1 := by simp
    have hqy : ‖(q y : Amb n)‖ = 1 := by simp
    have h1 := (le_abs_self _).trans
      (abs_real_inner_le_norm ((q x : Amb n) - (v x : Amb n)) (q y : Amb n))
    have h2 := (le_abs_self _).trans
      (abs_real_inner_le_norm (v x : Amb n) ((q y : Amb n) - (v y : Amb n)))
    rw [hqy, mul_one, inner_sub_left] at h1
    rw [hqx, one_mul, inner_sub_right] at h2
    dsimp [y] at h1 h2
    linarith

/-- Changing spins on a finite support with chords at most d has a localized energy
increment at most 8 times the support cardinality times min(1,d). -/
theorem energyOn_increment_le {n t w : ℕ} {Q P : Finset (Site t w)}
    (hP : P ⊆ Q) (q v : Config (Site t w) n) {d : ℝ} (hd : 0 ≤ d)
    (hfix : ∀ x ∉ P, v x = q x)
    (hmove : ∀ x, ‖(q x : Amb n) - (v x : Amb n)‖ ≤ d) :
    energyOn 1 Q v ≤ energyOn 1 Q q + 8 * P.card * min 1 d := by
  have hdir (i : Fin 2) :
      (∑ x ∈ bondsMeeting Q i, (bondEnergy 1 v x i - bondEnergy 1 q x i))
        ≤ 4 * P.card * min 1 d := by
    have hsub : bondsMeeting P i ⊆ bondsMeeting Q i := by
      intro x hx
      rw [mem_bondsMeeting] at hx ⊢
      exact hx.imp (fun h => hP h) (fun h => hP h)
    have he : (∑ x ∈ bondsMeeting P i, (bondEnergy 1 v x i - bondEnergy 1 q x i)) =
        ∑ x ∈ bondsMeeting Q i, (bondEnergy 1 v x i - bondEnergy 1 q x i) := by
      apply Finset.sum_subset hsub
      intro x _ hx
      rw [mem_bondsMeeting, not_or] at hx
      simp [bondEnergy, hfix x hx.1, hfix _ hx.2]
    rw [← he]
    calc
      _ ≤ (bondsMeeting P i).card * (2 * min 1 d) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro x _
        refine (bondEnergy_increment_le q v x i).trans ?_
        by_cases h : d ≤ 1
        · rw [min_eq_right h]
          linarith [min_le_right (2 : ℝ)
            (‖(q x : Amb n) - (v x : Amb n)‖ +
              ‖(q (x + step t w i) : Amb n) - (v (x + step t w i) : Amb n)‖),
            hmove x, hmove (x + step t w i)]
        · rw [min_eq_left (le_of_not_ge h)]
          simp
      _ ≤ _ := by
        have hc : ((bondsMeeting P i).card : ℝ) ≤ 2 * P.card := by
          exact_mod_cast card_bondsMeeting_le P i
        have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * min 1 d by
          exact mul_nonneg (by norm_num) (le_min zero_le_one hd))
        linarith
  have he : energyOn 1 Q v - energyOn 1 Q q ≤ 8 * P.card * min 1 d := by
    unfold energyOn
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, Fin.sum_univ_two]
    linarith [hdir 0, hdir 1]
  linarith

end SigmaModel.JoinPathCalculus
