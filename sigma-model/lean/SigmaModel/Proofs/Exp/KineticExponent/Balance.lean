module

public import SigmaModel.Proofs.Exp.KineticExponent.Data
public import SigmaModel.Proofs.Exp.KineticExponent.Mask
public import SigmaModel.Proofs.Exp.KineticExponent.Anchors
import SigmaModel.Proofs.Obs.Energy.EnergyIdentity

/-!
# The finite subtraction of affine and stationary squares (L1433–L1456)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G') (s : StepState n G G')
variable (A : G' → Option Lattice)

private noncomputable def pick (h : RowOf G ⊕ G') (v : ℝ) : ℝ :=
  if h ∈ X.rows s.B s.m then v else 0

private theorem pick_sum (v : RowOf G ⊕ G' → ℝ) :
    (∑ h ∈ X.rows s.B s.m, v h) =
      ∑ e : X.edges s.B, ∑ i, pick X s (Sum.inl (i,e)) (v (Sum.inl (i,e))) +
      ∑ Y : s.B, pick X s (Sum.inr Y) (v (Sum.inr Y)) := by
  unfold StepOn.rows
  rw [sum_filter, sum_disjSum, sum_product, sum_comm]
  rw [← sum_attach (s := X.edges s.B), ← sum_attach (s := s.B)]
  congr 1
  · apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro i _
    simp [pick, StepOn.rows, e.property]
    split_ifs with h <;> simp [h]
  · apply sum_congr rfl
    intro Y _
    simp [pick, StepOn.rows, Y.property]
    split_ifs with h <;> simp [h]

private theorem selected_of_far {h : RowOf G ⊕ G'}
    (hh : h ∈ (Finset.univ ×ˢ X.edges s.B).disjSum s.B)
    {t : ℝ} (ht : 5 / 2 ≤ t)
    (hf : ¬ X.Near s.m t (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))) :
    h ∈ X.rows s.B s.m :=
  mem_filter.mpr ⟨hh, fun hn => hf (near_mono X s ht _ hn)⟩

@[expose] noncomputable def affineSq (h : RowOf G ⊕ G') : ℝ :=
  ‖X.affineAt s (X.coord s.V s.q) h‖ ^ 2 / 2

private theorem fine_split (e : X.edges s.B)
    (hF : ¬ X.Near s.m 5 (X.T.bondPlace e) →
      (activeData X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i,e))‖ ^ 2 / 2) :
    X.within s.m 5 (X.T.bondPlace e)
        ((activeData X s A).F e - ∑ i, pick X s (Sum.inl (i,e)) (affineSq X s (Sum.inl (i,e)))) +
      ∑ i : Fin 2, X.beyond s.m 5 (X.T.bondPlace e) (X.rowRest s (Sum.inl (i,e))) =
      (activeData X s A).F e - ∑ i, pick X s (Sum.inl (i,e)) (affineSq X s (Sum.inl (i,e))) := by
  by_cases hf : X.Near s.m 5 (X.T.bondPlace e)
  · simp [StepOn.within, StepOn.beyond, hf]
  · have hs (i : Fin 2) : Sum.inl (i,e.val) ∈ X.rows s.B s.m :=
      selected_of_far X s (by simp [e.property]) (by norm_num : (5 / 2 : ℝ) ≤ 5) hf
    simp only [StepOn.within, StepOn.beyond, hf, ite_false, zero_add, pick, hs, ite_true,
      StepOn.rowRest, affineSq]
    rw [hF hf, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring

private theorem block_split (Y : s.B)
    (hB : ¬ X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      (activeData X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y)‖ ^ 2 / 2) :
    X.within s.m 5 (X.g.blockPlace (X.T'.lift Y))
        ((activeData X s A).B Y - pick X s (Sum.inr Y) (affineSq X s (Sum.inr Y))) +
      X.beyond s.m 5 (X.g.blockPlace (X.T'.lift Y)) (X.rowRest s (Sum.inr Y)) =
      (activeData X s A).B Y - pick X s (Sum.inr Y) (affineSq X s (Sum.inr Y)) := by
  by_cases hf : X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y))
  · simp [StepOn.within, StepOn.beyond, hf]
  · have hs : Sum.inr (Y : G') ∈ X.rows s.B s.m :=
      selected_of_far X s (by simp [Y.property]) (by norm_num : (5 / 2 : ℝ) ≤ 5) hf
    simp [StepOn.within, StepOn.beyond, hf, pick, hs, hB hf, StepOn.rowRest, affineSq]
    ring

private theorem stat_split :
    (∑ h ∈ X.rows s.B s.m,
      X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat s h)) +
    (∑ e : X.edges s.B, ∑ i : Fin 2,
      X.beyond s.m 8 (X.T.bondPlace e) (X.rowStat s (Sum.inl (i,e)))) +
    (∑ Y : s.B,
      X.beyond s.m 8 (X.g.blockPlace (X.T'.lift Y)) (X.rowStat s (Sum.inr Y))) =
      ∑ h ∈ X.rows s.B s.m, X.rowStat s h := by
  have hsum := pick_sum X s (fun h =>
    X.beyond s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat s h))
  have he (e : X.edges s.B) (i : Fin 2) :
      pick X s (Sum.inl (i,e.val))
        (X.beyond s.m 8 (X.T.bondPlace e) (X.rowStat s (Sum.inl (i,e)))) =
      X.beyond s.m 8 (X.T.bondPlace e) (X.rowStat s (Sum.inl (i,e))) := by
    by_cases hh : X.Near s.m 8 (X.T.bondPlace e)
    · simp [pick, StepOn.beyond, hh]
    · have hsel := selected_of_far X s (h := Sum.inl (i,e.val))
        (by simp [e.property]) (by norm_num : (5 / 2 : ℝ) ≤ 8) hh
      simp [pick, hsel]
  have hY (Y : s.B) :
      pick X s (Sum.inr Y)
        (X.beyond s.m 8 (X.g.blockPlace (X.T'.lift Y)) (X.rowStat s (Sum.inr Y))) =
      X.beyond s.m 8 (X.g.blockPlace (X.T'.lift Y)) (X.rowStat s (Sum.inr Y)) := by
    by_cases hh : X.Near s.m 8 (X.g.blockPlace (X.T'.lift Y))
    · simp [pick, StepOn.beyond, hh]
    · have hsel := selected_of_far X s (h := Sum.inr Y.val)
        (by simp [Y.property]) (by norm_num : (5 / 2 : ℝ) ≤ 8) hh
      simp [pick, hsel]
  simp only [Sum.map_inl, Sum.map_inr, rowPlace, Sum.elim_inl, Sum.elim_inr, id_eq] at hsum
  simp_rw [he, hY] at hsum
  rw [add_assoc, ← hsum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  unfold StepOn.within StepOn.beyond
  change (if X.Near s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) then
      X.rowStat s h else 0) +
    (if X.Near s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) then
      0 else X.rowStat s h) = _
  split_ifs <;> simp

theorem balance [Fintype G'] (hc : 0 ≤ X.S.c₀) (hu : 0 ≤ X.u')
    (hF : ∀ e : X.edges s.B, ¬ X.Near s.m 5 (X.T.bondPlace e) →
      (activeData X s A).F e = ∑ i : Fin 2, ‖X.phys s.B s.q s.V (Sum.inl (i,e))‖ ^ 2 / 2)
    (hB : ∀ Y : s.B, ¬ X.Near s.m 5 (X.g.blockPlace (X.T'.lift Y)) →
      (activeData X s A).B Y = ‖X.phys s.B s.q s.V (Sum.inr Y)‖ ^ 2 / 2)
    (hbond : ∀ f : X.T'.bondsIn s.B,
      ¬ X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) →
      (activeData X s A).C f + (activeData X s A).U f + (activeData X s A).Z f +
        (∑ i, (activeData X s A).N (Sum.inl (i,f))) =
      (X.quad s.B s.q s.V).U f + (X.quad s.B s.q s.V).Z f +
        ∑ i, (X.quad s.B s.q s.V).N (Sum.inl (i,f)))
    (hplaq : ∀ Y : X.T'.plaquettesIn s.B,
      ¬ X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y)) →
      (activeData X s A).N (Sum.inr Y) = (X.quad s.B s.q s.V).N (Sum.inr Y)) :
    (activeData X s A).input + (∑ Y : s.B, ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2) / 2 -
      (activeData X s A).output =
      X.assigned s A +
      (∑ e : X.edges s.B, ∑ i, X.rowFar s (Sum.inl (i, e))) +
      (∑ Y : s.B, X.rowFar s (Sum.inr Y)) +
      (∑ f : X.T'.bondsIn s.B, X.bondFar s f) +
      (∑ Y : X.T'.plaquettesIn s.B, X.plaquetteFar s Y) +
      ∑ h ∈ X.rows s.B s.m, (affineSq X s h - X.rowStat s h) := by
  let D := activeData X s A
  have hm (f : X.T'.bondsIn s.B) : D.mask' f = 0 ∨ D.mask' f = 1 := by
    simp only [D, activeData, StepOn.energyIn]
    split
    · unfold Periods.mask
      split <;> simp
    · exact Or.inr rfl
  have hid := EnergyIdentity.proof _ _ _ _ n D hc hu hm
  change D.input + (∑ Y : s.B, ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ^ 2) / 2 -
    D.output = _ at hid
  rw [hid]
  have hf := sum_congr (s₁ := (Finset.univ : Finset (X.edges s.B))) rfl
    (fun e _ => fine_split X s A e (hF e))
  have hb := sum_congr (s₁ := (Finset.univ : Finset s.B)) rfl
    (fun Y _ => block_split X s A Y (hB Y))
  have hbo (f : X.T'.bondsIn s.B) :
      X.within s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2))
        (D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i,f))) + X.bondFar s f =
        D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i,f)) := by
    unfold StepOn.bondFar
    by_cases h : X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2))
    · simp [StepOn.within, StepOn.beyond, h]
    · simpa [StepOn.within, StepOn.beyond, h, D] using (hbond f h).symm
  have hpl (Y : X.T'.plaquettesIn s.B) :
      X.within s.m 5 (X.g.plaquettePlace (X.T'.lift Y)) (D.N (Sum.inr Y)) +
        X.plaquetteFar s Y = D.N (Sum.inr Y) := by
    unfold StepOn.plaquetteFar
    by_cases h : X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y))
    · simp [StepOn.within, StepOn.beyond, h]
    · simpa [StepOn.within, StepOn.beyond, h, D] using (hplaq Y h).symm
  have hbo' := sum_congr (s₁ := (Finset.univ : Finset (X.T'.bondsIn s.B))) rfl
    (fun f _ => hbo f)
  have hpl' := sum_congr (s₁ := (Finset.univ : Finset (X.T'.plaquettesIn s.B))) rfl
    (fun Y _ => hpl Y)
  have hstat := stat_split X s
  have hsel := pick_sum X s (affineSq X s)
  simp only [StepOn.assigned, StepOn.rowFar, Sum.map_inl, Sum.map_inr, rowPlace,
    Sum.elim_inl, Sum.elim_inr, id_eq]
  simp only [D, activeData, affineSq, pick, rowPlace, sum_add_distrib, sum_sub_distrib,
    Fintype.sum_sum_type, Fintype.sum_prod_type_right] at hf hb hbo' hpl' hstat hsel ⊢
  linarith only [hf, hb, hbo', hpl', hstat, hsel]

end SigmaModel.KineticExponentIdentity


