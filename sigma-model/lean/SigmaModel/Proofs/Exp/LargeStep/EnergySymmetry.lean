module

public import SigmaModel.Defs.Obs.Energy

/-!
# Reindexing the physical rows of the quadratic energy (Margins, L1386–L1394)
-/

public section

namespace SigmaModel.Margins

variable {E F Y I E' F' Y' I' : Type} [Fintype E] [Fintype F] [Fintype Y] [Fintype I]
  [Fintype E'] [Fintype F'] [Fintype Y'] [Fintype I'] {n : ℕ}
  (D : EnergyData E F Y I n) (D' : EnergyData E' F' Y' I' n)

omit [Fintype F] [Fintype Y] [Fintype I] [Fintype F'] [Fintype Y'] [Fintype I'] in
theorem energy_x_turn (ef : E ≃ E') (hc : D'.c₀ = D.c₀)
    (hr : ∀ e f, D'.root (ef e) (ef f) = D.root e f)
    (hg : ∀ e, D'.grad (ef e) = -D.grad e) (i : Fin 2) (e : E) :
    D'.X (i,ef e) = -D.X (i,e) := by
  unfold EnergyData.X
  simp only [hc]
  split_ifs
  · rw [hg,smul_neg]
  · rw [← ef.sum_comp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    rw [hr,hg,smul_neg]

omit [Fintype E] [Fintype Y] [Fintype I] [Fintype E'] [Fintype Y'] [Fintype I'] in
theorem energy_x'_turn (ef : F ≃ F') (hc : D'.c₀ = D.c₀)
    (hr : ∀ e f, D'.root' (ef e) (ef f) = D.root' e f)
    (hg : ∀ e, D'.grad' (ef e) = -D.grad' e) (i : Fin 2) (e : F) :
    D'.X' (i,ef e) = -D.X' (i,e) := by
  unfold EnergyData.X'
  simp only [hc]
  split_ifs
  · rw [hg,smul_neg]
  · rw [← ef.sum_comp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    rw [hr,hg,smul_neg]

omit [Fintype E] [Fintype Y] [Fintype I] [Fintype E'] [Fintype Y'] [Fintype I'] in
theorem energy_zeta_turn (ef : F ≃ F') (hc : D'.c₀ = D.c₀)
    (hclip : D.clip = false) (hclip' : D'.clip = false)
    (hm : ∀ f, D.mask' f = 1) (hm' : ∀ f, D'.mask' f = 1)
    (hr : ∀ e f, D'.root' (ef e) (ef f) = D.root' e f)
    (hg : ∀ e, D'.grad' (ef e) = -D.grad' e) (i : Fin 2) (e : F) :
    D'.ζ (i,ef e) = -D.ζ (i,e) := by
  unfold EnergyData.ζ
  simp only [EnergyData.Long,hclip,hclip',Bool.false_eq_true,false_and,ite_false,hm,hm',
    one_smul,hc,hg,energy_x'_turn D D' ef hc hr hg]
  split_ifs <;> simp [smul_neg]

omit [Fintype E] [Fintype Y] [Fintype I] [Fintype E'] [Fintype Y'] [Fintype I'] in
theorem energy_zw_fine_turn (ef : E ≃ E') (ec : F ≃ F')
    (hM : ∀ i j e f, D'.isoM (.inl (i,ef e)) (j,ec f) = D.isoM (.inl (i,e)) (j,f))
    (hz : ∀ j f, D'.ζ (j,ec f) = -D.ζ (j,f)) (i : Fin 2) (e : E) :
    D'.zw (.inl (i,ef e)) = -D.zw (.inl (i,e)) := by
  unfold EnergyData.zw
  let rc : Fin 2 × F ≃ Fin 2 × F' := Equiv.prodCongr (Equiv.refl _) ec
  rw [← rc.sum_comp, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨j,f⟩ _
  change D'.isoM (.inl (i,ef e)) (j,ec f) • D'.ζ (j,ec f) = _
  rw [hM,hz,smul_neg]

omit [Fintype E] [Fintype Y] [Fintype I] [Fintype E'] [Fintype Y'] [Fintype I'] in
theorem energy_zw_coarse_turn (eb : Y ≃ Y') (ec : F ≃ F')
    (hM : ∀ j y f, D'.isoM (.inr (eb y)) (j,ec f) = -D.isoM (.inr y) (j,f))
    (hz : ∀ j f, D'.ζ (j,ec f) = -D.ζ (j,f)) (y : Y) :
    D'.zw (.inr (eb y)) = D.zw (.inr y) := by
  unfold EnergyData.zw
  let rc : Fin 2 × F ≃ Fin 2 × F' := Equiv.prodCongr (Equiv.refl _) ec
  rw [← rc.sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨j,f⟩ _
  change D'.isoM (.inr (eb y)) (j,ec f) • D'.ζ (j,ec f) = _
  rw [hM,hz,neg_smul,smul_neg,neg_neg]

end SigmaModel.Margins
