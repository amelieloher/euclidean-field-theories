module

public import Phi44.Proofs.P1.OU.BackwardHeatPieces

/-!
# Telescoping the endpoint terms of the backward heat pieces

Summing the increments from the successive smooth pieces leaves the
observations, minus the initial value of the backward heat profile as
in paper line 4995.
-/

namespace Phi44.Proofs

/-- An endpoint sum of consecutive pieces is the sum of their jumps
plus the final value minus the initial value. -/
public theorem ou_piece_endpoint_sum {E : Type*} [AddCommGroup E]
    (K : ℕ) (u v : ℕ → E) :
    (∑ k ∈ Finset.range K, (v k - u k)) =
      (∑ k ∈ Finset.range K, (v k - u (k + 1))) + u K - u 0 := by
  calc
    _ = (∑ k ∈ Finset.range K, ((v k - u (k + 1)) + (u (k + 1) - u k))) :=
      Finset.sum_congr rfl fun _ _ => by abel
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub]; abel

/-- A finite family of Fourier coefficients can jump at each observation
time. Their piecewise increments telescope against any field trajectory. -/
public theorem ou_heat_piece_endpoint_sum {ι Ω : Type*} (J : Finset ι) (K : ℕ)
    (t : ℕ → ℝ) (d : ι → ℝ) (c : ℕ → ι → ℂ) (z : ℝ → Ω) (F : ι → Ω → ℂ) :
    let U := fun k s => ∑ i ∈ J, ouHeatPiece t K (d i) (fun j => c j i) k s * F i (z s)
    (∑ k ∈ Finset.range K, (U k (t (k + 1)) - U k (t k))) =
      (∑ k ∈ Finset.range K, ∑ i ∈ J, c k i * F i (z (t (k + 1)))) - U 0 (t 0) := by
  intro U
  have h := ou_piece_endpoint_sum K (fun k => U k (t k)) (fun k => U k (t (k + 1)))
  have ht : U K (t K) = 0 := by
    simp only [U, ou_heat_piece_terminal, zero_mul, Finset.sum_const_zero]
  have hj (k : ℕ) (hk : k ∈ Finset.range K) :
      U k (t (k + 1)) - U (k + 1) (t (k + 1)) =
        ∑ i ∈ J, c k i * F i (z (t (k + 1))) := by
    dsimp only [U]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, ou_heat_piece_jump t (Finset.mem_range.mp hk)]
  rw [ht, add_zero, Finset.sum_congr rfl hj] at h
  exact h

end Phi44.Proofs
