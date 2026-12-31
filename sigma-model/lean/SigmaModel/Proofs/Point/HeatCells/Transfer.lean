module

public import SigmaModel.Proofs.Point.HeatCells.Dyadic
public import SigmaModel.Proofs.Mass.LocalDirection.Period
public import SigmaModel.Proofs.Mass.LocalDirection.Transfer

/-! Transfer the cell errors and the derivative size at L7690–L7704. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The common comparison of scalar observables of one cell, supplied by MassSides. -/
@[expose] def CellTransfer {n R P ell : ℕ} [NeZero R] [NeZero P] (β p K : ℝ) : Prop :=
  ∀ (F : Config (MobOffset ell) n → ℝ), Measurable F →
    ∀ D : ℝ, 0 ≤ D →
      (∀ o : Site P P, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n) ≤ ENNReal.ofReal D) →
      ∀ o : Site R R, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal (K * D)

/-- Transfer a vector moment using the scalar norm of the local observable. -/
theorem CellTransfer.vector {n R P ell : ℕ} [NeZero R] [NeZero P] {β p K : ℝ}
    (transfer : CellTransfer (n := n) (R := R) (P := P) (ell := ell) β p K)
    {E : Type*} [NormedAddCommGroup E] (F : Config (MobOffset ell) n → E)
    (hF : StronglyMeasurable F) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ o : Site P P, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal (4 * p))
      (torusLaw β P P n) ≤ ENNReal.ofReal D) (o : Site R R) :
    eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal (K * D) := by
  have he {T : ℕ} [NeZero T] (a : Site T T) (r : ℝ) :
      eLpNorm (fun q => ‖F (mobCellSpins a q)‖) (ENNReal.ofReal r) (torusLaw β T T n) =
        eLpNorm (fun q => F (mobCellSpins a q)) (ENNReal.ofReal r) (torusLaw β T T n) :=
    eLpNorm_norm _
      ((hF.comp_measurable (MassLocalDirection.continuous_cell a).measurable).aestronglyMeasurable)
  rw [← he o p]
  exact transfer (fun q => ‖F q‖) hF.norm.measurable D hD
    (fun a => (he a (4 * p)).trans_le (h a)) o

/-- A pointwise Lipschitz comparison passes to a moment bound. -/
theorem moment_lipschitz {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {p : ℝ≥0∞} {f : Ω → E} {g : Ω → F} {A D : ℝ}
    (hA : 0 ≤ A) (hf : AEStronglyMeasurable f μ)
    (hg : eLpNorm g p μ ≤ ENNReal.ofReal D) (hle : ∀ q, ‖f q‖ ≤ A * ‖g q‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal (A * D) := by
  calc
    _ ≤ eLpNorm (A • g) p μ := by
      apply eLpNorm_mono_ae hf
      filter_upwards [] with q
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hA] using hle q
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hA, ENNReal.ofReal_mul hA]
      gcongr

private theorem direction_error {n l P ell : ℕ} [NeZero P] {β A D : ℝ}
    (y : (MobOffset ell → Amb n) → Amb n) (hy : Continuous y)
    (hyn : ∀ q : Config (MobOffset ell) n, ‖y (ambient q)‖ ≤ 1)
    (H : Amb n → Tensor n l) (hH : Continuous H) (hA : 0 ≤ A)
    (hlip : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖H z - H w‖ ≤ A * ‖z - w‖)
    (hclose : eLpNorm (fun q => y (ambient (mobCellSpins 0 q)) - meanDir q (square 0 ell))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal D) :
    eLpNorm (fun q => H (meanDir q (square 0 ell)) - H (y (ambient (mobCellSpins 0 q))))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal (A * D) := by
  have hC : Continuous (fun q : Config (Site P P) n => y (ambient (mobCellSpins 0 q))) :=
    (MassLocalDirection.continuous_direction hy).comp (MassLocalDirection.continuous_cell 0)
  have hM : Measurable (fun q : Config (Site P P) n => meanDir q (square 0 ell)) :=
    MassLocalDirection.measurable_mean _
  apply moment_lipschitz hA
    (((hH.measurable.comp hM).sub (hH.comp hC).measurable).aestronglyMeasurable) hclose
  intro q
  rw [norm_sub_rev (y (ambient (mobCellSpins 0 q))) (meanDir q (square 0 ell))]
  apply hlip _ _ _ (hyn _)
  unfold meanDir
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- Combine the two microscopic estimates on the comparison period and then transfer.
All of the tests read only the lifted cell. -/
theorem transfer_cell {n l R P ell : ℕ} [NeZero R] [NeZero P] (hn : 3 ≤ n)
    {β K S : ℝ}
    (transfer : CellTransfer (n := n) (R := R) (P := P) (ell := ell) β 2 K)
    (y : (MobOffset ell → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (hyn : ∀ q : Config (MobOffset ell) n, ‖y (ambient q)‖ ≤ 1)
    (H : Amb n → Tensor n l) (hH : Continuous H)
    {A Dlen Ddiff Dclose Dgrad : ℝ} (hA : 0 ≤ A)
    (hDlen : 0 ≤ Dlen) (hDdiff : 0 ≤ Ddiff) (hDclose : 0 ≤ Dclose) (hDgrad : 0 ≤ Dgrad)
    (hlip : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖H z - H w‖ ≤ A * ‖z - w‖)
    (hlen : eLpNorm (fun q => ‖cellAverage (ell := ell) l S (mobCellSpins 0 q)‖ - 1)
      8 (torusLaw β P P n) ≤ ENNReal.ofReal Dlen)
    (hdiff : eLpNorm (fun q => cellAverage (ell := ell) l S (mobCellSpins 0 q) -
      H (meanDir q (square 0 ell))) 8 (torusLaw β P P n) ≤ ENNReal.ofReal Ddiff)
    (hclose : eLpNorm (fun q => y (ambient (mobCellSpins 0 q)) - meanDir q (square 0 ell))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal Dclose)
    (hgrad : ∀ o : Site P P, eLpNorm
      (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q)) 8
        (torusLaw β P P n) ≤ ENNReal.ofReal Dgrad) :
    ∀ o : Site R R,
      eLpNorm (fun q => ‖cellAverage (ell := ell) l S (mobCellSpins o q)‖ - 1)
        2 (torusLaw β R R n) ≤ ENNReal.ofReal (K * Dlen) ∧
      eLpNorm (fun q => cellAverage (ell := ell) l S (mobCellSpins o q) -
        H (y (ambient (mobCellSpins o q)))) 2 (torusLaw β R R n) ≤
          ENNReal.ofReal (K * (Ddiff + A * Dclose)) ∧
      eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q)) 2
        (torusLaw β R R n) ≤ ENNReal.ofReal (K * Dgrad) := by
  let U := cellAverage (ell := ell) (n := n) l S
  let Y (q : Config (MobOffset ell) n) := H (y (ambient q))
  let fl (q : Config (MobOffset ell) n) := ‖U q‖ - 1
  let fd (q : Config (MobOffset ell) n) := U q - Y q
  have hU := continuous_cellAverage (by omega : 2 ≤ n) (ell := ell) l S
  have hY := hH.comp (MassLocalDirection.continuous_direction hy.continuous)
  have hfl : Continuous fl := hU.norm.sub continuous_const
  have hfd : Continuous fd := hU.sub hY
  have hLip := direction_error y hy.continuous hyn H hH hA hlip hclose
  have hFD : eLpNorm (fun q => fd (mobCellSpins 0 q)) 8
      (torusLaw β P P n) ≤ ENNReal.ofReal (Ddiff + A * Dclose) := by
    let F (q : Config (Site P P) n) := U (mobCellSpins 0 q) - H (meanDir q (square 0 ell))
    let G (q : Config (Site P P) n) := H (meanDir q (square 0 ell)) - Y (mobCellSpins 0 q)
    have he : (fun q => fd (mobCellSpins 0 q)) = F + G := by
      funext q
      simp [fd, F, G]
    rw [he, ENNReal.ofReal_add hDdiff (mul_nonneg hA hDclose)]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 8)).trans (add_le_add hdiff hLip)
  intro o
  refine ⟨?_, ?_, ?_⟩
  · have h := transfer fl hfl.measurable Dlen hDlen (fun a => by
      rw [show ENNReal.ofReal (4 * 2) = 8 by norm_num, translate_cell_moment (by omega : 0 < n)
        β fl hfl.stronglyMeasurable]
      exact hlen) o
    simpa only [ENNReal.ofReal_ofNat, fl, U] using h
  · have h := transfer.vector fd hfd.stronglyMeasurable
      (D := Ddiff + A * Dclose) (add_nonneg hDdiff (mul_nonneg hA hDclose))
      (fun a => by
        rw [show ENNReal.ofReal (4 * 2) = 8 by norm_num, translate_cell_moment (by omega : 0 < n)
          β fd hfd.stronglyMeasurable]
        exact hFD) o
    simpa only [ENNReal.ofReal_ofNat, fd, U, Y] using h
  · have h := transfer (MassLocalDirection.jacobianSize y)
      (MassLocalDirection.continuous_jacobianSize hy).measurable Dgrad hDgrad
      (fun a => by rw [show ENNReal.ofReal (4 * 2) = 8 by norm_num]; exact hgrad a) o
    simpa only [ENNReal.ofReal_ofNat] using h

end

end SigmaModel.PointHeatCells

