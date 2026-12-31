module

public import SigmaModel.Proofs.Exp.Energy.Masks
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Obs.Window.Decay

/-! Uniform counts of assigned bonds and mask weights (EnergyLowerAt, L1277, L1289). -/

public section

namespace SigmaModel.EnergyLowerAt

open Classical in
theorem edge_exp_budget (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] (T : Periods G)
      (S : Finset (EdgeOf G)) (f : EdgeOf G),
      ∑ e ∈ S, Real.exp (-a * T.placeDist (T.bondPlace e) (T.bondPlace f)) ≤ C := by
  obtain ⟨K, hK, hdist⟩ := TorusSiteDist.proof
  obtain ⟨C, hC, hbound⟩ := ObsWindow.exponential_ball_budget K a hK ha
  refine ⟨2 * Real.exp a * C, by positivity, ?_⟩
  intro G _ T S f
  let Q := S.image Prod.fst
  have hsub : S ⊆ Q ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro e he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩
  calc
    _ ≤ ∑ e ∈ S, Real.exp a * Real.exp (-a * T.dist e.1 f.1) := by
      apply Finset.sum_le_sum
      intro e he
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (fine_dist_le_place T e f) ha.le]
    _ ≤ ∑ e ∈ Q ×ˢ (Finset.univ : Finset (Fin 2)),
        Real.exp a * Real.exp (-a * T.dist e.1 f.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 * Real.exp a * ∑ x ∈ Q, Real.exp (-a * T.dist x f.1) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound G T.dist (hdist G T) Q f.1) (by positivity)

end SigmaModel.EnergyLowerAt
