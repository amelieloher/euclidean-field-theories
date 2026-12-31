module

public import SigmaModel.Proofs.Drift.FoldedJets.Numerator
public import SigmaModel.Proofs.Drift.FoldedJets.EnergyRealization

/-!
# Removing the anchors from finite Step terms, L2219–2224 and L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
  {n : ℕ} (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

omit [Fintype X] in
theorem site_weight_sum (x : X) : ∑ y, I.siteWeight y x = 1 := by
  classical
  simp [SigmaModel.FormalInput.siteWeight]

omit [Fintype X] in
theorem row_weight_sum (r : RowOf X ⊕ Y) : ∑ y, I.rowWeight y r = 1 := by
  classical
  cases r with
  | inl r =>
    simp only [SigmaModel.FormalInput.rowWeight, Sum.elim_inl, endWeight]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    norm_num
  | inr y => simp [SigmaModel.FormalInput.rowWeight]

omit [Fintype X] in
theorem bond_weight_sum (r : RowOf Y) : ∑ y, I.bondWeight y r = 1 := by
  classical
  unfold SigmaModel.FormalInput.bondWeight coarseEndWeight
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  norm_num

omit [Fintype X] in
theorem normal_weight_sum (r : RowOf Y ⊕ Y) : ∑ y, I.normalWeight y r = 1 := by
  classical
  cases r with
  | inl r => exact bond_weight_sum I r
  | inr y =>
    simp only [SigmaModel.FormalInput.normalWeight, Sum.elim_inr, cornerWeight]
    rw [← Finset.sum_div]
    simp only [Finset.sum_add_distrib]
    norm_num

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] in
theorem weighted_total {A : Type} [Fintype A] (w : Y → A → ℝ)
    (hw : ∀ a, ∑ y, w y a = 1) (f : A → ℝ) :
    (∑ y, ∑' a, w y a * f a) = ∑ a, f a := by
  simp only [tsum_fintype]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hw a, one_mul]

theorem old_path_total (g : ℝ) :
    (∑ y, oldPath I φ y g) =
      ∑ p ∈ polyOrders, g ^ (2+2*p.1-2*p.2) *
        ∑ o, ∑' r : Fin p.2 → Site 0 0 × Site 0 0, I.poly p.1 p.2 r • polyPath I φ o r g := by
  unfold oldPath
  simp only [smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, weighted_total I.siteWeight (site_weight_sum I)]

theorem numerator_total (g : ℝ) :
    (∑ y, numeratorPath I φ y g) =
      g ^ 2 * (∑ x, pathArea I φ x g) -
      (∑ f, (pathCross I φ f g + pathDefect I φ f g)) -
      (∑ h, pathNormal I φ h g) -
      (∑ y, oldPath I φ y g) -
      (1/2 : ℝ) • (∑ h, pathSquares I φ h g) +
      (1/2 : ℝ) • (g ^ 2 * ∑ x, pathTrace I φ x g) -
      (1/2 : ℝ) • (∑ x,
        (pathTangent I φ (pathChart I φ) x g - pathTangent I φ (pathMean I φ) x g)) := by
  unfold numeratorPath
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_eq_mul,
    ← Finset.mul_sum]
  rw [weighted_total I.siteWeight (site_weight_sum I),
    weighted_total I.bondWeight (bond_weight_sum I),
    weighted_total I.normalWeight (normal_weight_sum I),
    weighted_total I.rowWeight (row_weight_sum I),
    weighted_total I.siteWeight (site_weight_sum I),
    weighted_total I.siteWeight (site_weight_sum I)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [Fintype X] in
theorem energy_total (g : ℝ) :
    (∑ y, energyPath I φ y g) = (1/2 : ℝ) * ∑ r, ‖pathDual I φ r g‖^2 := by
  unfold energyPath
  simp only [smul_eq_mul, ← Finset.mul_sum, real_inner_self_eq_norm_sq]
  rw [weighted_total I.bondWeight (bond_weight_sum I)]

end

end SigmaModel.DriftFoldedJets
