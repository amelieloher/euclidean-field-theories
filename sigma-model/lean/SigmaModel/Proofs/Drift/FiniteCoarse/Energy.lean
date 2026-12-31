module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Fold
public import SigmaModel.Proofs.Drift.Ward.Energy
public import SigmaModel.Proofs.Drift.MapContraction.MatchJets

/-! # Chart energy coefficients for DriftFiniteCoarseLaplace and DriftFinitePinnedBounds,
L2188–2192 and L2458–2470. -/

public section

open Filter Finset
open scoped Topology Matrix

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

def energySlice {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3)
    (v : X → Amb d) : ℝ :=
  DriftWard.gramEnergyCoeff P univ κ a j (DriftWard.chartGram v)

theorem energySlice_smooth {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef) (j : Fin 3)
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (energySlice (d := d) P κ a j) 0 :=
  (DriftWard.gramEnergyCoeff_smooth P _ κ a j).contDiffAt.comp 0
    (DriftWard.chartGram_smooth (by intro x; simp))

theorem energy_eq_slices {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C) (t : ℝ) :
    (fun v : X → Amb d =>
      driftFormalEnergy P univ κ a (fun x => driftChartSpin (v x)) t) =ᶠ[𝓝 0]
      fun v => ∑ j : Fin 3, t ^ j.val * energySlice P κ a j v := by
  filter_upwards [DriftWard.eventually_small_field (d := d) (X := X)] with v hv
  rw [DriftWard.formalEnergy_gram_coeffs P _ κ a ha]
  simp_rw [DriftWard.chartSpin_val (hv _), DriftWard.ambient_inner_chart]
  rfl

theorem derivative_energy_slices {d m : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    [DecidableEq X] (P : Periods X) (κ : Lattice → ℝ) (a : PolyCoef)
    {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (I : Fin m → X) (w : Fin m → Amb d) (t : ℝ) :
    driftDerivative (fun v => driftFormalEnergy P univ κ a
      (fun x => driftChartSpin (v x)) t) I w =
      ∑ j : Fin 3, t ^ j.val * driftDerivative (energySlice P κ a j) I w := by
  unfold driftDerivative
  rw [((energy_eq_slices (d := d) P κ a ha t).iteratedFDeriv ℝ m).eq_of_nhds]
  rw [iteratedFDeriv_fun_sum_apply
    (fun j _ => contDiffAt_const.mul (energySlice_smooth P κ a j)), _root_.sum_apply]
  apply sum_congr rfl
  intro j _
  change iteratedFDeriv ℝ m (fun v => t ^ j.val • energySlice P κ a j v) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (energySlice_smooth P κ a j)]
  rfl

def foldedSlice {d : ℕ} {X : Type} [AddCommGroup X]
    (T : DriftSeries d Lattice) (P : Periods X) (j : Fin 3) : DriftTensors d X :=
  ⟨foldKernel P.lift P.proj (T.K j),
    if hj : j.val < 2 then driftFoldTensor P (T.F ⟨j.val, hj⟩) else 0,
    if j = 0 then driftFoldTensor P T.G else 0⟩

theorem folded_entry_polynomial {d : ℕ} {X : Type} [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → X) (w : Fin m → Amb d) (t : ℝ) :
    ((T.eval t).fold P).entry m I w =
      ∑ j : Fin 3, t ^ j.val * (foldedSlice T P j).entry m I w := by
  rcases hm with rfl | rfl | rfl
  · simp [DriftTensors.entry, scalar_fold_eval hh hT, foldedSlice, sum_mul, mul_assoc]
  · rw [show ((T.eval t).fold P).entry 4 I w = ((T.eval t).fold P).F I w from rfl,
      quartic_fold_eval hh hT]
    simp [DriftTensors.entry, foldedSlice, Fin.sum_univ_three]
  · simp [DriftTensors.entry, foldedSlice, DriftSeries.eval, DriftTensors.fold,
      Fin.sum_univ_three]

theorem match_folded_slice {d s : ℕ} [NeZero s] {T : DriftSeries d Lattice}
    {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (hjet : IsDriftEnergyJet univ κ a T) (hs : 3 ≤ s)
    (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (j : Fin 3) (hj : j.val < 4 - m / 2) :
    let P := Periods.square s s
    (foldedSlice T P j).entry m = driftDerivative (energySlice P κ a j) := by
  intro P
  funext I w
  have he := hjet s hs m hm I w j.val hj
  change iteratedDeriv j.val (fun t => ((T.eval t).fold P).entry m I w) 0 =
    iteratedDeriv j.val (fun t => driftDerivative (fun v =>
      driftFormalEnergy P univ κ a (fun x => driftChartSpin (v x)) t) I w) 0 at he
  simp_rw [folded_entry_polynomial hh hT P m hm, derivative_energy_slices P κ a ha] at he
  simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    Fin.val_two, DriftMapContraction.quadratic_jet] at he
  have hfac : (j.val.factorial : ℝ) ≠ 0 := by positivity
  have h := mul_left_cancel₀ hfac he
  fin_cases j <;> exact h


end

end SigmaModel.DriftFiniteCoarseAux
