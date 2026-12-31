module

public import SigmaModel.Proofs.Excess.HilbertSchmidt.RowKernel

/-! The pointwise cyclic density and row coordinates for `CountStripLaw`, L7295–L7302.
The energy expansion follows the cyclic partition calculation of L275–L284. -/

public section

open MeasureTheory

namespace SigmaModel.ExcessHilbertSchmidt

noncomputable section

variable {n t w : ℕ} [NeZero t] [NeZero w]

private def siteEquiv (t w : ℕ) [NeZero t] [NeZero w] : Fin t × Fin w ≃ Site t w :=
  (ZMod.finEquiv t).toEquiv.prodCongr (ZMod.finEquiv w).toEquiv

/-- Put the two cyclic coordinates in their finite index order and group the sites by rows. -/
def torusRows (q : Config (Site t w) n) : Fin t → Row n w :=
  fun i j => q (ZMod.finEquiv t i, ZMod.finEquiv w j)

private theorem finEquiv_apply_val {m : ℕ} [NeZero m] (i : Fin m) :
    ZMod.finEquiv m i = (i.val : ZMod m) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact (Fin.cast_val_eq_self i).symm

theorem restrict_torusRows {a b : ℕ} [NeZero (a + b)] (h : a + 1 ≤ a + b) :
    countStripRestrict (n := n) (a := a) (b := b) (w := w) =
      fun q i j => torusRows q (i.castLE h) j := by
  funext q i j
  simp only [countStripRestrict, torusRows, finEquiv_apply_val, Fin.val_castLE]

omit [NeZero t] [NeZero w] in
private theorem measurePreserving_uncurry (hn : 0 < n) :
    MeasurePreserving (MeasurableEquiv.curry (Fin t) (Fin w) (Sph n)).symm
      (Measure.pi fun _ : Fin t => productUnif (Fin w) n)
      (productUnif (Fin t × Fin w) n) := by
  have := isProbabilityMeasure_sphUnif hn
  have := isProbabilityMeasure_rows hn w
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry (Fin t) (Fin w) (Sph n)).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext q
    simp [MeasurableEquiv.curry, Function.uncurry]
  rw [hpre, Measure.pi_pi]
  simp only [productUnif, Measure.pi_pi, Fintype.prod_prod_type]

theorem measurePreserving_torusRows (hn : 0 < n) :
    MeasurePreserving (torusRows (n := n) (t := t) (w := w))
      (productUnif (Site t w) n) (Measure.pi fun _ : Fin t => productUnif (Fin w) n) := by
  have := isProbabilityMeasure_sphUnif hn
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin t × Fin w => Sph n) (siteEquiv t w).symm
  let c := MeasurableEquiv.curry (Fin t) (Fin w) (Sph n)
  have h : torusRows (n := n) (t := t) (w := w) = c ∘ e := by
    funext q i j
    symm
    change Equiv.piCongrLeft (fun _ => Sph n) (siteEquiv t w).symm
      q (i, j) = q (siteEquiv t w (i, j))
    have h := Equiv.piCongrLeft_apply_apply (fun _ => Sph n) (siteEquiv t w).symm
      q (siteEquiv t w (i, j))
    rwa [Equiv.symm_apply_apply] at h
  rw [h]
  have hc : MeasurePreserving c (productUnif (Fin t × Fin w) n)
      (Measure.pi fun _ : Fin t => productUnif (Fin w) n) :=
    (measurePreserving_uncurry (t := t) (w := w) hn).symm c.symm
  exact hc.comp
    (measurePreserving_piCongrLeft (fun _ : Fin t × Fin w => sphUnif n) (siteEquiv t w).symm)

private theorem cycleNext_eq_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    Bg.cycleNext i = i + 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  apply Fin.ext
  simp [Bg.cycleNext, Fin.val_add]

private def rowInternalEnergy (r : Row n w) : ℝ :=
  ∑ j, ‖(r j : Amb n) - (r (Bg.cycleNext j) : Amb n)‖ ^ 2

private theorem torusEnergy_rows (β : ℝ) (q : Config (Site t w) n) :
    let r := torusRows q
    torusEnergy β q =
      β / 2 * (∑ i, ∑ j, ‖(r i j : Amb n) - (r (Bg.cycleNext i) j : Amb n)‖ ^ 2) +
      β / 2 * (∑ i, rowInternalEnergy (r i)) := by
  have htime (i : Fin t) (j : Fin w) :
      siteEquiv t w (i, j) + step t w 0 = siteEquiv t w (Bg.cycleNext i, j) := by
    change (ZMod.finEquiv t i + 1, ZMod.finEquiv w j + 0) = _
    simp [siteEquiv, cycleNext_eq_add_one]
  have hwidth (i : Fin t) (j : Fin w) :
      siteEquiv t w (i, j) + step t w 1 = siteEquiv t w (i, Bg.cycleNext j) := by
    change (ZMod.finEquiv t i + 0, ZMod.finEquiv w j + 1) = _
    simp [siteEquiv, cycleNext_eq_add_one]
  dsimp only
  rw [torusEnergy, energyOn, Fin.sum_univ_two, bondsMeeting_univ, bondsMeeting_univ,
    ← Equiv.sum_comp (siteEquiv t w) (fun x => bondEnergy β q x 0),
    ← Equiv.sum_comp (siteEquiv t w) (fun x => bondEnergy β q x 1)]
  simp only [Fintype.sum_prod_type, bondEnergy, htime, hwidth, rowInternalEnergy, Finset.mul_sum]
  rfl

theorem cyclic_row_weight (β : ℝ) (q : Config (Site t w) n) :
    let r := torusRows q
    (∏ i : Fin t, (rowTransferKernel β (r i, r (Bg.cycleNext i))).re) =
      Real.exp (-torusEnergy β q) := by
  let r := torusRows q
  have hshift : ∑ i : Fin t, rowInternalEnergy (r (Bg.cycleNext i)) =
      ∑ i : Fin t, rowInternalEnergy (r i) := by
    simp only [cycleNext_eq_add_one]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin t)) (fun i => rowInternalEnergy (r i))
  change (∏ i : Fin t, (rowTransferKernel β (r i, r (Bg.cycleNext i))).re) = _
  simp only [rowTransferKernel, Complex.ofReal_re]
  rw [← Real.exp_sum, torusEnergy_rows]
  congr 1
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    rowInternalEnergy] at *
  rw [hshift]
  ring

end

end SigmaModel.ExcessHilbertSchmidt