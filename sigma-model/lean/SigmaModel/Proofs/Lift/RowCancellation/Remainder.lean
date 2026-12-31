module

public import SigmaModel.Proofs.Step.Array.Proof
public import SigmaModel.Proofs.Obs.Trace.Star
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Lift.FlatCost.PolySupport
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Prediction remainder after the linear term (L4184–L4188)
Uses the cubic Newton remainder of L1776–L1794, with the weight of TraceRows.
-/

public section

namespace SigmaModel.LiftRowCancellation

open ObsTrace ObsTorus

/-- The row after removing the constant and linear Newton terms.
The estimate holds uniformly over the positive rates below a common threshold. -/
theorem second_order_estimate {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
      ∀ c, 0 < c → c ≤ c₀ → ∀ g : StepGrid, g.IsLawful →
      ∀ P : Lattice → Lattice → ℝ,
        (∀ ds : List (Fin 2), ds.length ≤ 3 → ∀ x (S : Finset Lattice),
          ∑ Y ∈ S, Real.exp (a * (g.centreDist x Y / g.side)) *
            |latticeDiff ds (fun y => P y Y) x| ≤ B / (g.side : ℝ) ^ ds.length) →
        ∀ o r : Lattice, StarLe c (g.index o)
          (fun Y => predArray g P o r (Y - g.index o) -
            predLinear g P o r (Y - g.index o))
          (K * weight c (euclNorm r) / (g.side : ℝ) ^ 2) := by
  classical
  obtain ⟨σ₀, K, hσ, hK, hA⟩ := PredictionArray.proof a B ha hB
  refine ⟨σ₀, 2 * K, hσ, by positivity, ?_⟩
  intro c hc hcσ g hg P hrow o r S
  have h := hA g hg P hrow (fun r => polyWeight c (toPlane r))
    (Or.inr ⟨c, hc, hcσ, rfl⟩) o r (S.image fun Y => Y - g.index o)
  have hinj : Set.InjOn (fun Y : Lattice => Y - g.index o) S :=
    fun _ _ _ _ h => sub_left_injective h
  rw [Finset.sum_image hinj, Finset.sum_image hinj, Finset.sum_image hinj] at h
  obtain ⟨-, h₂, h₃⟩ := h
  have hw (r : Lattice) : polyWeight c (toPlane r) = weight c (euclNorm r) := by
    rw [polyWeight, ← LiftFlat.euclNorm_displacement, LocSiteSums.toLattice_toPlane]
    rfl
  simp only [hw] at h₂ h₃
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hr := euclNorm_nonneg r
  have hw₂ : euclNorm r ^ 2 ≤ weight c (euclNorm r) := by
    unfold weight
    calc
      _ ≤ (1 + euclNorm r) ^ 3 := by nlinarith [pow_nonneg hr 3]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have b₂ : K * (euclNorm r / g.side) ^ 2 ≤
      K * weight c (euclNorm r) / (g.side : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂ hK.le) (by positivity)
  have b₃ : K * weight c (euclNorm r) / (g.side : ℝ) ^ 3 ≤
      K * weight c (euclNorm r) / (g.side : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg hK.le (weight_nonneg _ hr)) (by positivity)
      (pow_le_pow_right₀ hs (by norm_num))
  change ∑ Y ∈ S, weight c (euclNorm (Y - g.index o)) *
    |predArray g P o r (Y - g.index o) - predLinear g P o r (Y - g.index o)| ≤ _
  calc
    _ ≤ ∑ Y ∈ S, (weight c (euclNorm (Y - g.index o)) *
          |predQuadratic g P o r (Y - g.index o)| +
        weight c (euclNorm (Y - g.index o)) *
          |predArray g P o r (Y - g.index o) - predLinear g P o r (Y - g.index o) -
            predQuadratic g P o r (Y - g.index o)|) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ (euclNorm_nonneg _))
      have := abs_add_le (predQuadratic g P o r (Y - g.index o))
        (predArray g P o r (Y - g.index o) - predLinear g P o r (Y - g.index o) -
          predQuadratic g P o r (Y - g.index o))
      rwa [add_sub_cancel] at this
    _ ≤ K * weight c (euclNorm r) / (g.side : ℝ) ^ 2 +
        K * weight c (euclNorm r) / (g.side : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (h₂.trans b₂) (h₃.trans b₃)
    _ = _ := by ring

end SigmaModel.LiftRowCancellation
