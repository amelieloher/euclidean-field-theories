module

public import SigmaModel.Proofs.Obs.EnergyLower.Geometry
public import SigmaModel.Proofs.Obs.EnergyLower.FiniteBounds

/-! The positive mark gains in EnergyLower (L1267–L1275, L1294). -/

public section

namespace SigmaModel.ObsEnergyLower

open Classical EnergyLowerAt

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ}

theorem mark_count : X.m.card ≤ X.markedFine.card + X.markedBlock.card + X.markedCoarse.card := by
  let F : Finset (Mark G G') := X.markedFine.image Sum.inl
  let Y : Finset (Mark G G') := X.markedBlock.image (fun Y => Sum.inr (Sum.inl Y))
  let E : Finset (Mark G G') := X.markedCoarse.image (fun f => Sum.inr (Sum.inr f))
  have hsub : X.m ⊆ F ∪ Y ∪ E := by
    intro k hk
    rcases k with e | y | f
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e, by simpa [Data.markedFine], rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y, by simpa [Data.markedBlock], rfl⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f, by simpa [Data.markedCoarse], rfl⟩)
  calc
    _ ≤ (F ∪ Y ∪ E).card := Finset.card_le_card hsub
    _ ≤ (F.card + Y.card) + E.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      Finset.card_image_le

omit [Fintype G'] in
theorem long_filter (h : Valid X A) :
    X.fine.filter (fun e => X.u < ‖X.T.diff X.q e‖) = X.longs := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hl⟩ := Finset.mem_filter.mp he
    exact long_of_near h e (near_mono (by linarith [M_pos h]) (Finset.mem_filter.mp he).2) hl
  · intro he
    have hm := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨fine_mem_of_mark e hm.1, hm.2⟩

theorem fine_gain (h : Valid X A) {a t : ℝ}
    (ha : a ≤ √X.c₀ / 8) (had : a * √X.c₀ ≤ X.d / 4)
    (ht : t ≤ min (X.c₀ / 128) (X.d / 4))
    (hz : ∀ e ∈ X.fine, ‖X.energy.zw (Sum.inl (0, e))‖ ≤ a * X.u) :
    t * X.u ^ 2 * X.markedFine.card + X.d / 2 * X.u *
      (∑ e ∈ X.longs, ‖X.T.diff X.q e‖) -
      (∑ e ∈ X.fine, if X.energy.mask e = 0 then
        ‖X.energy.zw (Sum.inl (1, e))‖ * ‖X.energy.X (1, e)‖ else 0) ≤
      ∑ e ∈ X.fine, X.energy.F e := by
  have hpt (e : EdgeOf G) (he : e ∈ X.fine) :
      (if e ∈ X.markedFine then t * X.u ^ 2 else 0) +
        (if X.u < ‖X.T.diff X.q e‖ then X.d / 2 * (X.u * ‖X.T.diff X.q e‖) else 0) -
        (if X.energy.mask e = 0 then
          ‖X.energy.zw (Sum.inl (1, e))‖ * ‖X.energy.X (1, e)‖ else 0) ≤
      X.energy.F e := by
    have hm : X.energy.mask e = 0 ∨ X.energy.mask e = 1 :=
      mask_binary X.T X.q X.u X.R e
    have hh := fine_ge X.energy e h.cpos.le h.dpos.le h.upos.le ha had ht
      (decide (e ∈ X.markedFine))
      (fun hh => h.marking.fine e (Finset.mem_filter.mp (of_decide_eq_true hh)).2)
      (hz e he) hm
    simp only [decide_eq_true_eq] at hh
    have hu : X.energy.u = X.u := rfl
    have hd : X.energy.d = X.d := rfl
    have hg : X.energy.grad e = X.T.diff X.q e := rfl
    simp only [hu, hd, hg] at hh
    by_cases hL : X.u < ‖X.T.diff X.q e‖ <;> by_cases hM : e ∈ X.markedFine <;>
      simpa only [hL, hM, ite_true, ite_false] using hh
  have hs := Finset.sum_le_sum hpt
  have hsub : X.markedFine ⊆ X.fine := fun e he =>
    fine_mem_of_mark e (Finset.mem_filter.mp he).2
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_indicator_const X.fine X.markedFine hsub (t * X.u ^ 2)] at hs
  rw [← Finset.sum_filter, long_filter h] at hs
  simp only [← Finset.mul_sum] at hs
  simpa only [mul_assoc] using hs

omit [Fintype G] in
theorem block_gain (h : Valid X A) {w t : ℝ} (ht : t ≤ 1 / 2) (hW : w + 1 ≤ X.W)
    (hz : ∀ Y ∈ X.blocks, ‖X.energy.zw (Sum.inr Y)‖ ≤ w * X.u) :
    t * X.u ^ 2 * X.markedBlock.card ≤ ∑ Y ∈ X.blocks, X.energy.B Y := by
  have hpt (Y : G') (hY : Y ∈ X.blocks) :
      (if Y ∈ X.markedBlock then t * X.u ^ 2 else 0) ≤ X.energy.B Y := by
    have hh := block_ge X.energy Y h.upos.le ht (decide (Y ∈ X.markedBlock))
      (fun hm => (mul_le_mul_of_nonneg_right hW h.upos.le).trans
        (h.marking.block Y (Finset.mem_filter.mp (of_decide_eq_true hm)).2)) (hz Y hY)
    simpa only [decide_eq_true_eq, Data.energy, energyData] using hh
  have hs := Finset.sum_le_sum hpt
  have hsub : X.markedBlock ⊆ X.blocks := fun i hi =>
    block_mem_of_mark i (Finset.mem_filter.mp hi).2
  rw [sum_indicator_const X.blocks X.markedBlock hsub] at hs
  exact hs

omit [Fintype G] in
theorem coarse_gain (h : Valid X A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ X.c₀ / 2 - X.d) :
    t * X.u ^ 2 * X.markedCoarse.card ≤ ∑ f ∈ X.coarse, X.energy.C f := by
  have hpt (f : EdgeOf G') (hf : f ∈ X.coarse) :
      (if f ∈ X.markedCoarse then t * X.u ^ 2 else 0) ≤ X.energy.C f := by
    have hl (hm : decide (f ∈ X.markedCoarse) = true) : X.energy.Long f := by
      have hmark := (Finset.mem_filter.mp (of_decide_eq_true hm)).2
      have hc : X.clip = true := by
        cases he : X.clip
        · exact (h.marking.noOutput he f hmark).elim
        · rfl
      have hnear : X.Near (14 * X.M) (X.base f.1) :=
        near_mono (by linarith [M_pos h]) (Finset.mem_filter.mp hf).2
      have hh := h.marking.output f hnear
      simp only [hc, ite_true] at hh
      exact ⟨hc, hh.mp hmark⟩
    simpa only [decide_eq_true_eq, Data.energy, energyData] using
      output_ge X.energy f h.upos.le h.ule ht h.dpos.le ht'
        (decide (f ∈ X.markedCoarse)) hl
  have hs := Finset.sum_le_sum hpt
  have hsub : X.markedCoarse ⊆ X.coarse := fun i hi =>
    coarse_mem_of_mark i (Finset.mem_filter.mp hi).2
  rw [sum_indicator_const X.coarse X.markedCoarse hsub (t * X.u ^ 2)] at hs
  exact hs

theorem assigned_ge :
    (∑ e ∈ X.fine, X.energy.F e) +
      (∑ Y ∈ X.blocks, X.energy.B Y) + (∑ f ∈ X.coarse, X.energy.C f) +
      ∑ f ∈ X.coarse, (X.energy.U f + X.energy.Z f) ≤
      assignedEnergy X.energy X.g X.T X.T' X.M X.m := by
  unfold assignedEnergy
  have hN : 0 ≤ ∑ h : RowOf G' ⊕ G',
      if NearMarks X.g X.T X.T' X.m (5 * X.M)
        (X.T.blockBase X.g X.T' (Sum.elim rowSite id h)) then X.energy.N h else 0 := by
    apply Finset.sum_nonneg
    intro h _
    split
    · unfold EnergyData.N
      positivity
    · exact le_rfl
  rw [Data.fine, Finset.sum_filter, Data.blocks, Finset.sum_filter,
    Data.coarse, Finset.sum_filter, Finset.sum_filter]
  have he : (∑ f : EdgeOf G', if X.Near (5 * X.M) (X.base f.1) then
      X.energy.C f else 0) + (∑ f : EdgeOf G', if X.Near (5 * X.M) (X.base f.1) then
      X.energy.U f + X.energy.Z f else 0) =
      ∑ f : EdgeOf G', if X.Near (5 * X.M) (X.base f.1) then
        X.energy.C f + X.energy.U f + X.energy.Z f else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by
      by_cases hf : X.Near (5 * X.M) (X.base f.1) <;> simp only [hf, ite_true, ite_false] <;> ring
  change _ ≤ (∑ e : EdgeOf G, if X.Near (5 * X.M / 2) e.1 then X.energy.F e else 0) +
    (∑ Y : G', if X.Near (5 * X.M / 2) (X.base Y) then X.energy.B Y else 0) +
    (∑ f : EdgeOf G', if X.Near (5 * X.M) (X.base f.1) then
      X.energy.C f + X.energy.U f + X.energy.Z f else 0) + _
  rw [← he]
  linarith

end SigmaModel.ObsEnergyLower


