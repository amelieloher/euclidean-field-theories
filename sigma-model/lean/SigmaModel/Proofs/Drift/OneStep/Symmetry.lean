module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Drift.Ward.Fold
import SigmaModel.Proofs.Drift.Ward.Energy
import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Drift.Ward.Localization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Tensor permutation symmetry for `DriftMapOneStepBounds`

The symmetries of the chart derivatives in L2350–L2358 pass from the
finite energy jets to the plane. The argument applies before taking
the prediction, including to the order-one quartic.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

private theorem energy_jet_perm {d s m : ℕ} [NeZero s]
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {U : ℝ}
    (ha : CoefBound a σ U) (t : ℝ)
    (I : Fin m → Site s s) (w : Fin m → Amb d) (p : Equiv.Perm (Fin m)) :
    let f := fun v : Site s s → Amb d =>
      driftFormalEnergy (Periods.square s s) Finset.univ κ a (fun x => driftChartSpin (v x)) t
    driftDerivative f (I ∘ p) (w ∘ p) = driftDerivative f I w := by
  let P := Periods.square s s
  let E (j : Fin 3) := gramEnergyCoeff P Finset.univ κ a j ∘ (chartGram (d := d))
  let g (v : Site s s → Amb d) := ∑ j : Fin 3, t ^ (j : ℕ) * E j v
  have hg : ContDiffAt ℝ ⊤ g 0 := by
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_const.mul ((gramEnergyCoeff_smooth P _ κ a j).contDiffAt.comp 0
      (chartGram_smooth (by intro x; simp)))
  have he : (fun v : Site s s → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) =ᶠ[𝓝 0] g := by
    filter_upwards [eventually_small_field (d := d) (X := Site s s)] with v hv
    rw [formalEnergy_gram_coeffs P Finset.univ κ a ha]
    simp_rw [chartSpin_val (hv _), ambient_inner_chart]
    rfl
  change driftDerivative (fun v => driftFormalEnergy P Finset.univ κ a
    (fun x => driftChartSpin (v x)) t) (I ∘ p) (w ∘ p) =
      driftDerivative (fun v => driftFormalEnergy P Finset.univ κ a
        (fun x => driftChartSpin (v x)) t) I w
  unfold driftDerivative
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hg.iteratedFDeriv_comp_perm (fun i => Pi.single (I i) (w i)) p

private theorem folded_eval_four {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hF : ∀ j, IsDriftTensor h (T.F j)) {X : Type} [AddCommGroup X]
    (P : Periods X) (I : Fin 4 → X) (w : Fin 4 → Amb d) (t : ℝ) :
    ((T.eval t).fold P).entry 4 I w =
      driftFoldTensor P (T.F 0) I w + t * driftFoldTensor P (T.F 1) I w := by
  let Z := (i : Fin 3) → {x : Lattice // P.proj x = I i.succ}
  let J (z : Fin 3 → Lattice) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) z
  let S (z : Z) := J (fun i => (z i).val)
  have hs (j : Fin 2) : Summable (fun z : Z => T.F j (S z) w) := by
    have hsum := summable_anchored hh (hF j) w J 0 (P.lift (I 0))
      Fin.succ (fun _ => rfl) (fun _ _ => rfl)
    apply hsum.of_abs.comp_injective
      (i := fun z : Z => fun i => (z i).val)
    intro z z' he
    funext i
    exact Subtype.ext (congrFun he i)
  change (∑' z : Z, ∑ j : Fin 2, t ^ (j : ℕ) * T.F j (S z) w) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
  rw [(hs 0).tsum_add ((hs 1).mul_left t), tsum_mul_left]
  rfl

private theorem folded_coeff_perm {d s : ℕ} [NeZero s]
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {U : ℝ}
    {T : DriftSeries d Lattice} (ha : CoefBound a σ U)
    (hjet : IsDriftEnergyJet Finset.univ κ a T)
    (hs : 3 ≤ s) (m : ℕ) (hm : m = 4 ∨ m = 6) (j : ℕ) (hj : j < 4 - m / 2)
    (I : Fin m → Site s s) (w : Fin m → Amb d) (p : Equiv.Perm (Fin m)) :
    iteratedDeriv j (fun t => ((T.eval t).fold (Periods.square s s)).entry m
      (I ∘ p) (w ∘ p)) 0 =
      iteratedDeriv j (fun t => ((T.eval t).fold (Periods.square s s)).entry m I w) 0 := by
  have hm' : m = 2 ∨ m = 4 ∨ m = 6 := .inr hm
  rw [hjet s hs m hm' _ _ j hj, hjet s hs m hm' _ _ j hj]
  congr 1
  funext t
  exact energy_jet_perm ha t I w p

/-- The folded higher coefficients retain their numbered-argument symmetry. -/
theorem folded_higher_input_symmetry {d s : ℕ} [NeZero s] {h : ℝ}
    {κ : Lattice → ℝ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {U : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (ha : CoefBound a σ U) (hT : IsDriftJetLocal h T)
    (hJet : IsDriftEnergyJet Finset.univ κ a T) (hs : 3 ≤ s) :
    let P := Periods.square s s
    (∀ j I w (p : Equiv.Perm (Fin 4)),
      driftFoldTensor P (T.F j) (I ∘ p) (w ∘ p) = driftFoldTensor P (T.F j) I w) ∧
      ∀ I w (p : Equiv.Perm (Fin 6)),
        driftFoldTensor P T.G (I ∘ p) (w ∘ p) = driftFoldTensor P T.G I w := by
  constructor
  · intro j I w p
    have he := folded_coeff_perm ha hJet hs 4 (.inl rfl) j.val
      (by have hj := j.isLt; omega) I w p
    simp_rw [folded_eval_four hh hT.2.1] at he
    fin_cases j
    · simpa [iteratedDeriv_zero] using he
    · simp only [iteratedDeriv_one] at he
      rw [((hasDerivAt_id _).mul_const _ |>.const_add _).deriv,
        ((hasDerivAt_id _).mul_const _ |>.const_add _).deriv] at he
      simpa using he
  · intro I w p
    simpa [iteratedDeriv_zero, DriftSeries.eval, DriftTensors.fold, DriftTensors.entry] using
      folded_coeff_perm ha hJet hs 6 (.inr rfl) 0 (by decide) I w p

end SigmaModel.DriftMapOneStepBounds
