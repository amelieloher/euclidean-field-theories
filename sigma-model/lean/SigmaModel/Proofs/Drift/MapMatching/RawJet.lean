module

public import SigmaModel.Proofs.Drift.MapMatching.RawSeries
import SigmaModel.Proofs.Drift.MapMatching.RawRead
import SigmaModel.Proofs.Drift.MapMatching.TensorAlgebra
import SigmaModel.Proofs.Drift.MapFolding.FoldEntries
import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Energy-jet identity of the six common-chart coefficients, L2181–L2192

The spatial coefficient tensors fold exactly. Taking the time derivatives
of the finite polynomial yields the orders retained by the statement.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

private theorem time_poly_jet {n : ℕ} (b : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    iteratedDeriv j (fun t : ℝ => ∑ i : Fin n, t ^ i.val * b i) 0 =
      j.factorial * b ⟨j,hj⟩ := by
  rw [iteratedDeriv_fun_sum (fun i _ => (contDiffAt_id.pow _).mul contDiffAt_const)]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_pow]
  rw [Finset.sum_eq_single ⟨j,hj⟩]
  · simp [Nat.descFactorial_self]
  · intro i _ hi
    have hi' : i.val ≠ j := fun h => hi (Fin.ext h)
    by_cases hj' : j ≤ i.val
    · have hd : i.val-j ≠ 0 := by omega
      simp [zero_pow hd]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  · simp

private theorem finite_energy_derivative_poly {d m : ℕ} {X : Type} [AddCommGroup X]
    [Fintype X] [DecidableEq X] (P : Periods X) {κ : Lattice → ℝ}
    (hκ : Summable (fun z => |κ z|))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (I : Fin m → X) (w : Fin m → Amb d) (t : ℝ) :
    driftDerivative (fun v : X → Amb d =>
      driftFormalEnergy P Finset.univ κ a (fun x => driftChartSpin (v x)) t) I w =
      ∑ j : Fin 3, t ^ j.val * driftDerivative (finiteRawEnergyCoeff P κ a j.val) I w := by
  unfold driftDerivative
  rw [((finiteRawEnergy_read P hκ ha t).iteratedFDeriv ℝ m).eq_of_nhds]
  rw [iteratedFDeriv_fun_sum_apply
    (fun j _ => contDiffAt_const.mul (finiteRawEnergyCoeff_smooth P κ a j.val).contDiffAt),
    sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change iteratedFDeriv ℝ m (fun v => t ^ j.val • finiteRawEnergyCoeff P κ a j.val v) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (finiteRawEnergyCoeff_smooth P κ a j.val).contDiffAt]
  rfl

private theorem rawSeries_eval_two {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2) (t : ℝ) :
    ((rawSeries d hd κ a).eval t).entry 2 =
      ∑ j : Fin 3, t ^ j.val • rawEnergyTensor (m := 1) κ a j.val := by
  funext I w
  simp only [DriftTensors.entry, DriftSeries.eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [rawSeries_Hessian hd hκ ha hh hr hσ]
  ring

private theorem fold_raw_poly {d m n : ℕ} {X : Type} [AddCommGroup X]
    [Fintype X] [DecidableEq X] (P : Periods X) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 < h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) (t : ℝ) :
    driftFoldTensor P (∑ k : Fin n, t ^ k.val • rawEnergyTensor κ a k.val) I w =
      ∑ k : Fin n, t ^ k.val * driftDerivative (finiteRawEnergyCoeff P κ a k.val) I w := by
  let A (k : Fin n) : DriftTensor d Lattice (m+1) :=
    t ^ k.val • rawEnergyTensor κ a k.val
  have hA (k : Fin n) (_ : k ∈ (Finset.univ : Finset (Fin n))) :
      IsDriftTensor h (A k) :=
    local_smul (rawEnergyTensor_local (d := d) (m := m) hκ ha hh.le hr hσ k.val) _
  change driftFoldTensor P (∑ k, A k) I w = _
  rw [fold_local_sum P Finset.univ A hh hA]
  simp only [Finset.sum_apply, A, fold_local_smul, Pi.smul_apply, smul_eq_mul,
    finiteRawEnergyCoeff_jet P hκ ha hh hr hσ]

/-- The explicit six coefficient tensors have the prescribed energy jets.
No scalar moment identities are needed for this identification. -/
theorem rawSeries_jet {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 < h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2) :
    IsDriftEnergyJet Finset.univ κ a (rawSeries d hd κ a) := by
  intro s _ hs m hm P I w j hj
  have hsum := FreeStep.summable_abs_of_decay F.rate_pos.le hκ.decay
  simp_rw [finite_energy_derivative_poly P hsum ha I w]
  let T := rawSeries d hd κ a
  rcases hm with rfl | rfl | rfl
  · have he (t : ℝ) : ((T.eval t).fold P).entry 2 I w =
        ∑ k : Fin 3, t ^ k.val * driftDerivative (finiteRawEnergyCoeff P κ a k.val) I w := by
      rw [← DriftMapFold.fold_quadratic_entry P (T.eval t) I w,
        rawSeries_eval_two hd hκ ha hh.le hr hσ]
      exact fold_raw_poly (n := 3) P hκ ha hh hr hσ I w t
    change iteratedDeriv j (fun t => ((T.eval t).fold P).entry 2 I w) 0 = _
    rw [funext he]
  · have he (t : ℝ) : ((T.eval t).fold P).entry 4 I w =
        ∑ k : Fin 2, t ^ k.val * driftDerivative (finiteRawEnergyCoeff P κ a k.val) I w :=
      fold_raw_poly (n := 2) P hκ ha hh hr hσ I w t
    change iteratedDeriv j (fun t => ((T.eval t).fold P).entry 4 I w) 0 = _
    rw [funext he]
    rw [time_poly_jet _ j (by omega), time_poly_jet _ j (by omega)]
  · have hj0 : j = 0 := by omega
    subst j
    simp only [iteratedDeriv_zero, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, one_mul, zero_pow (by decide : 1 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero]
    exact (finiteRawEnergyCoeff_jet P hκ ha hh hr hσ 0 I w).symm

end SigmaModel.DriftMapMatching
