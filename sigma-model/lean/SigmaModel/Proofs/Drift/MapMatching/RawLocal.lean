module

public import SigmaModel.Proofs.Drift.MapMatching.RawEnergy
import SigmaModel.Proofs.Drift.MapMatching.TensorAlgebra

/-!
# Localization of the six unmasked energy tensors, L2182–L2192 and L2275
-/

public section

namespace SigmaModel.DriftMapMatching

theorem rawPolynomialFamily_local {d m : ℕ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {p : ℕ × ℕ} (hp : p ∈ polyOrders)
    {h : ℝ} (hh : 0 ≤ h) (hr : 2*h ≤ σ p.1 p.2) :
    IsDriftTensor h (rawPolynomialFamily (d := d) (m := m) a p) := by
  exact local_add
    (local_smul (local_sum Finset.univ (rawPoly a p) (fun g _ => rawPoly_local ha hp hh hr g)) _)
    (local_smul (rawCompensation_local a p hh) _)

theorem rawEnergyTensor_local {d m : ℕ} {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (j : ℕ) : IsDriftTensor h (rawEnergyTensor (d := d) (m := m) κ a j) := by
  unfold rawEnergyTensor
  apply local_add
  · split_ifs
    · exact rawKinetic_local hκ hh hr
    · exact local_const_zero _ _ _
  · exact local_sum _ _ (fun p hp => rawPolynomialFamily_local ha
      (Finset.mem_filter.mp hp).1 hh (hσ p (Finset.mem_filter.mp hp).1))

theorem rawEnergyTensor_iso {d m : ℕ} (κ : Lattice → ℝ) (a : PolyCoef) (j : ℕ) :
    IsDriftIsotropic (rawEnergyTensor (d := d) (m := m) κ a j) := by
  intro R I w
  unfold rawEnergyTensor rawPolynomialFamily
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hK : (if j = 0 then rawKinetic (d := d) (m := m) κ else 0) I (fun i => R (w i)) =
      (if j = 0 then rawKinetic κ else 0) I w := by
    split_ifs
    · exact rawKinetic_iso κ R I w
    · rfl
  rw [hK]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have hP (g : Bool × Bool × Bool) := rawPoly_iso a p g R I w
  simp only [hP, rawCompensation_iso a p R I w]

end SigmaModel.DriftMapMatching
