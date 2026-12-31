module

public import SigmaModel.Proofs.Drift.MapMatching.RawLocal
import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit
import all SigmaModel.Proofs.Drift.MapMatching.Upgrade

/-!
# The six coefficients of the common chart energy, L2181–L2192

Suppress the identity on the tangent coordinates of a rotationally
invariant Hessian. The higher tensors retain their numbered slots.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

@[expose] def rawSeries (d : ℕ) (hd : 0 < d) (κ : Lattice → ℝ) (a : PolyCoef) :
    DriftSeries d Lattice where
  K j x y := rawEnergyTensor (m := 1) κ a j.val ![x,y]
    (fun _ => EuclideanSpace.single ⟨0,hd⟩ 1)
  F j := rawEnergyTensor (m := 3) κ a j.val
  G := rawEnergyTensor (m := 5) κ a 0

theorem rawSeries_Hessian {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (j : Fin 3) (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) :
    rawEnergyTensor (d := d) (m := 1) κ a j.val I w =
      (rawSeries d hd κ a).K j (I 0) (I 1) * inner ℝ (w 0) (w 1) := by
  obtain ⟨A,hA⟩ := (rawEnergyTensor_local (d := d) (m := 1) hκ ha hh hr hσ j.val).2.1 I
  have hi (R : Amb d ≃ₗᵢ[ℝ] Amb d) (w : Fin 2 → Amb d) :
      A (fun i => R (w i)) = A w := by
    rw [← hA, ← hA]
    exact rawEnergyTensor_iso κ a j.val R I w
  have h := DriftPlaneMap.isotropic_bilinear ⟨0,hd⟩ A hi w
  rw [← hA, ← hA] at h
  simpa only [rawSeries, show (![I 0,I 1] : Fin 2 → Lattice) = I by
    funext i; fin_cases i <;> rfl] using h

theorem rawSeries_conv {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2) (j : Fin 3) :
    (rawSeries d hd κ a).K j = convKer ((rawSeries d hd κ a).K j 0) := by
  funext x y
  have ht := (rawEnergyTensor_local (d := d) (m := 1) hκ ha hh hr hσ j.val).2.2
    x (![0,y-x]) (fun _ => EuclideanSpace.single ⟨0,hd⟩ 1)
  have he : (fun i : Fin 2 => x + (![0,y-x] : Fin 2 → Lattice) i) = ![x,y] := by
    funext i
    fin_cases i
    · simp
    · simp
  rw [he] at ht
  exact ht

theorem rawSeries_weighted {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h h' : ℝ} (hh : 0 ≤ h) (hhr : 2*h < h') (hr : h' ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h' ≤ σ p.1 p.2) (j : Fin 3) :
    Summable (fun z => |(rawSeries d hd κ a).K j 0 z| *
      Real.exp (h * ∑ i, |(z i : ℝ)|)) := by
  let U := rawEnergyTensor (d := d) (m := 1) κ a j.val
  have hU := rawEnergyTensor_local (d := d) (m := 1) hκ ha (by linarith) hr hσ j.val
  let N := driftTensorNorm (fun x y => euclNorm (y-x)) h' U
  let B := N.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  apply weighted_of_exp_decay hhr hh _ hB
  intro x
  let v : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let I : Fin 2 → Lattice := ![0,x]
  have hdiam : euclNorm x ≤ ⨆ i, ⨆ l, euclNorm (I l-I i) := by
    simpa [I] using (Finite.le_ciSup (fun l : Fin 2 => euclNorm (I l-I 0)) 1).trans
      (Finite.le_ciSup (fun i : Fin 2 => ⨆ l, euclNorm (I l-I i)) 0)
  have hn : N ≤ ENNReal.ofReal B := (ENNReal.ofReal_toReal hU.1.ne).ge
  have hb := DriftMapRegularity.entry_abs_le hB hn I (fun _ => v) (fun _ => hv.le)
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hdiam (by linarith))) hB)

end
end SigmaModel.DriftMapMatching
