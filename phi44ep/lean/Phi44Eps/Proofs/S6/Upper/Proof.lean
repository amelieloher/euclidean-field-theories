module

public import Phi44Eps.Statements.S6.SignStatements
import Phi44Eps.Proofs.S6.Lower.Symmetry
import Phi44Eps.Proofs.S6.Removal.Proof
import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S6.Upper.Averages
import Mathlib.Tactic.Linarith

/-!
# The second inequality of Lemma 6.3 (paper, `l.bubble.signs`, line 1172; proof lines 1401–1447)

Step 3 of the proof at a fixed site `u`: `∑ V₂(u,v,w,w') ≤ 3 ∑_v [∑_{w,w'} (G - G^𝒯)(w,w')]_{uv} ≤ (12χ²/B) ∑_{v,w} [ρ'(w,𝒯)]_{uv}`, and the last sum is
`∑_{v,w} G(u,w)G(w,v) = χ²`. The paper sums over `u` as well and divides by `|𝒱|`; this is not needed.
-/

public section

open Finset

namespace Phi44Eps.Proofs

open SignsUpper

/-- **Lemma 6.3, the second inequality** (`l.bubble.signs`, line 1172): `∑ V₂(u,v₂,v₃,v₄) ≤ 12χ⁴/B`. -/
theorem signBoundsUpper : Phi44Eps.SignBounds.partUpper.Stmt := by
  intro V _ J hJ hT u
  classical
  have hZ := TwoCurrents.currentPartition_pos hJ.1
  let L (a b c : V) : ℝ := (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, a]) U * (signTwoPoint J b c - signTwoPointOff J U b c)
  set χ := ∑ v, signTwoPoint J u v with hχ
  set B := ∑ v, signTwoPoint J u v ^ 2 with hB
  have h₁ : ∑ a, ∑ b, ∑ c, signedCumulant (signLaw J) ![u, a, b, c] ≤ 3 * ∑ a, ∑ b, ∑ c, L a b c := by
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => cumulant_le hJ u a b c).trans (le_of_eq ?_)
    change ∑ a, ∑ b, ∑ c, (L a b c + L b a c + L c a b) = _
    simp only [sum_add_distrib]
    have e₂ : ∑ a, ∑ b, ∑ c, L b a c = ∑ a, ∑ b, ∑ c, L a b c := sum_comm
    have e₃ : ∑ a, ∑ b, ∑ c, L c a b = ∑ a, ∑ b, ∑ c, L a b c := (sum_congr rfl fun a _ => sum_comm).trans sum_comm
    rw [e₂, e₃]
    ring
  have h₂ (a : V) : ∑ b, ∑ c, L a b c ≤ 4 * χ ^ 2 / B * ∑ w, signTwoPoint J u w * signTwoPoint J w a := by
    have e : ∑ b, ∑ c, L a b c = (currentPartition J)⁻¹ * ∑ U, clusterMass J u (oddSites ![u, a]) U *
        ∑ b, ∑ c, (signTwoPoint J b c - signTwoPointOff J U b c) := by
      simp only [L, ← mul_sum]
      refine congrArg _ ?_
      rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
      simp only [← mul_sum]
    have hU (U : Finset V) : clusterMass J u (oddSites ![u, a]) U * ∑ b, ∑ c, (signTwoPoint J b c - signTwoPointOff J U b c) ≤
        clusterMass J u (oddSites ![u, a]) U * (4 * χ ^ 2 / B * ∑ w, hitProbability J U w) := by
      by_cases hu : u ∈ U ∧ a ∈ U
      · exact mul_le_mul_of_nonneg_left ((clusterHit V J hJ hT U ⟨u, hu.1⟩).2 u) (clusterMass_nonneg hJ u _ U)
      · rw [clusterMass_eq_zero hu, zero_mul, zero_mul]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun U _ => hU U) (inv_nonneg.2 hZ.le)).trans (le_of_eq ?_)
    have e' : ∑ U, clusterMass J u (oddSites ![u, a]) U * (4 * χ ^ 2 / B * ∑ w, hitProbability J U w) =
        4 * χ ^ 2 / B * ∑ w, ∑ U, clusterMass J u (oddSites ![u, a]) U * hitProbability J U w := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun U _ => ?_
      rw [← mul_sum]
      ring
    rw [e', sum_congr rfl fun w _ => sum_mass_hit hJ u a w, ← mul_sum, mul_left_comm, inv_mul_cancel_left₀ hZ.ne']
  have h₃ : ∑ a, ∑ w, signTwoPoint J u w * signTwoPoint J w a = χ ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun w _ => congrArg _ (SignsLower.sum_signTwoPoint_eq hT (fun t => t) u w), ← sum_mul, sq]
  have h₄ := sum_le_sum fun a (_ : a ∈ univ) => h₂ a
  rw [← mul_sum, h₃] at h₄
  calc _ ≤ 3 * ∑ a, ∑ b, ∑ c, L a b c := h₁
    _ ≤ 3 * (4 * χ ^ 2 / B * χ ^ 2) := mul_le_mul_of_nonneg_left h₄ (by norm_num)
    _ = 12 * χ ^ 4 / B := by ring

end Phi44Eps.Proofs
