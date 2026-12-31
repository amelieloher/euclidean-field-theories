module

public import Phi44Eps.Proofs.S8.Replica.Sums
import Phi44Eps.Proofs.S5.Sources.Decay

/-!
# The two identities of integration by parts

Paper `paper/phi44eps.tex`, lines 2407–2414 and 2427, for the free state with an interaction kernel `J`; the sums over `m` contain the diagonal term `J(0)`.

* `parts_linear`: e.crit.parts1, from the derivative in `φ₋(j)`.
* `parts_cubic`: e.crit.parts2, from the derivative in `φ₊(0)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ReplicaWords

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem mean_two (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (k i : Site) :
    mean (freeState g b J 0) [(true, k), (true, i)] = pairMoment (freeState g b J 0) k i := by
  have hμ := hasExpMoments_free hgb hJ
  have hm := integral_free_spin hgb hJ
  rw [mean_eq hμ]
  set μ := freeState g b J 0
  have := hμ.1
  have h0 : moment μ [] = 1 := by simp [moment]
  have h1 (x : Site) : moment μ [x] = 0 := by simpa [moment] using hm x
  have h2 : moment μ [i, k] = pairMoment μ k i := by simp [moment, pairMoment, mul_comm]
  have hr : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  simp only [twoCopy, h0, h1, h2, sgn, div_eq_mul_inv (b := √2), ite_true]
  linear_combination 2 * pairMoment μ k i * hr

/-- `λ̄` is `-J(0)`: `(g/2) 𝒯_{ij}[φ₋(j)² + 3φ₊(j)²] = χ + ∑_m J(j-m) 𝒯_{im}[1]`. -/
theorem parts_linear (hgb : IsFerroParam g b) (ht : g < ⊤) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (i j : Site) :
    Summable (fun m => J (j - m) * cluster (freeState g b J 0) [(true, i), (false, m)]) ∧
    g.toReal / 2 * (cluster (freeState g b J 0) [(true, i), (false, j), (false, j), (false, j)] +
        3 * cluster (freeState g b J 0) [(true, i), (false, j), (true, j), (true, j)]) =
      ∑' z, twoPoint (freeState g b J 0) z + ∑' m, J (j - m) * cluster (freeState g b J 0) [(true, i), (false, m)] := by
  obtain ⟨h1, h2⟩ := cluster_byParts hgb ht hJ hχ false j [(true, i)] (by simp [wordSign, sgn])
  have e1 (m : Site) : cluster (freeState g b J 0) [(false, m), (true, i)] = cluster (freeState g b J 0) [(true, i), (false, m)] := cluster_perm _ (List.Perm.swap _ _ _)
  have e2 : cluster (freeState g b J 0) [(false, j), (false, j), (false, j), (true, i)] = cluster (freeState g b J 0) [(true, i), (false, j), (false, j), (false, j)] :=
    cluster_perm _ (List.perm_append_comm (l₁ := [(false, j), (false, j), (false, j)]) (l₂ := [(true, i)]))
  have e3 : cluster (freeState g b J 0) [(false, j), (!false, j), (!false, j), (true, i)] = cluster (freeState g b J 0) [(true, i), (false, j), (true, j), (true, j)] :=
    cluster_perm _ (List.perm_append_comm (l₁ := [(false, j), (true, j), (true, j)]) (l₂ := [(true, i)]))
  simp only [e1, e2, e3] at h1 h2
  refine ⟨h1, ?_⟩
  have h3 : HasSum (fun p : Site × Site => ((dropLetter false j [(true, p.1), (false, p.2), (true, i)]).map (mean (freeState g b J 0))).sum)
      (∑' z, twoPoint (freeState g b J 0) z) := by
    have hi : Function.Injective fun k : Site => (k, j) := fun k k' h => congrArg Prod.fst h
    refine (hi.hasSum_iff fun p hp => ?_).1 ((hasSum_pairMoment hgb hJ hχ i).congr_fun fun k => ?_)
    · have h4 : p.2 ≠ j := fun h => hp ⟨p.1, Prod.ext rfl h.symm⟩
      simp [dropLetter, h4]
    · simp [dropLetter, mean_two hgb hJ]
  linarith [h3.unique h2]

/-- `(g/2) 𝒯₀₀[φ₊(0)⁴] ≤ 3𝒯(0) + ∑_m J(m) 𝒯_{m0}[φ₊(0)²]`. The term `3 (g/2) 𝒯₀₀[φ₊(0)² φ₋(0)²] ≥ 0` is left out. -/
theorem parts_cubic (hgb : IsFerroParam g b) (ht : g < ⊤) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) :
    Summable (fun m => J (0 - m) * cluster (freeState g b J 0) [(true, m), (false, 0), (true, 0), (true, 0)]) ∧
    g.toReal / 2 * cluster (freeState g b J 0) [(true, 0), (false, 0), (true, 0), (true, 0), (true, 0), (true, 0)] ≤
      3 * cluster (freeState g b J 0) [(true, 0), (false, 0)] + ∑' m, J (0 - m) * cluster (freeState g b J 0) [(true, m), (false, 0), (true, 0), (true, 0)] := by
  obtain ⟨h1, h2⟩ := cluster_byParts hgb ht hJ hχ true 0 [(false, 0), (true, 0), (true, 0)] (by simp [wordSign, sgn])
  refine ⟨h1, ?_⟩
  have e2 : cluster (freeState g b J 0) [(true, 0), (true, 0), (true, 0), (false, 0), (true, 0), (true, 0)] =
      cluster (freeState g b J 0) [(true, 0), (false, 0), (true, 0), (true, 0), (true, 0), (true, 0)] :=
    cluster_perm _ ((List.perm_append_comm_assoc [(true, 0), (true, 0)] [(false, 0)] [(true, 0), (true, 0)]).cons _)
  rw [e2] at h2
  have h0 := cluster_nonneg hgb hJ [(true, 0), (!true, 0), (!true, 0), (false, 0), (true, 0), (true, 0)]
  obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hχ 2
  have h3 : HasSum _ (cluster (freeState g b J 0) [(true, 0), (false, 0)]) := (hK [(true, 0), (false, 0)] (by simp) (by simp [wordSign, sgn])).1.hasSum
  have h4 := hasSum_le (fun p => ?_) h2 (h3.mul_left 3)
  · nlinarith [mul_nonneg (div_nonneg g.toReal_nonneg two_pos.le) h0]
  have h5 := mean_free_nonneg hgb hJ [(true, p.1), (false, p.2), (true, 0), (false, 0)]
  have h6 : mean (freeState g b J 0) [(true, p.1), (false, p.2), (false, 0), (true, 0)] = mean (freeState g b J 0) [(true, p.1), (false, p.2), (true, 0), (false, 0)] :=
    mean_perm _ (((List.Perm.swap _ _ _).cons _).cons _)
  by_cases hp : p.1 = 0
  · have h7 : mean (freeState g b J 0) [(false, p.2), (false, 0), (true, 0), (true, 0)] = mean (freeState g b J 0) [(true, 0), (false, p.2), (true, 0), (false, 0)] :=
      mean_perm _ ((((List.perm_append_comm (l₁ := [(false, 0)]) (l₂ := [(true, 0), (true, 0)])).cons _)).trans (List.Perm.swap _ _ _))
    simp only [hp] at h6 h7 ⊢
    simp only [dropLetter, Prod.mk.injEq, Bool.false_eq_true, false_and, ite_true, ite_false, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, h6, h7]
    linarith
  · simp only [dropLetter, Prod.mk.injEq, Bool.false_eq_true, true_and, false_and, ite_true, ite_false, hp, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, h6]
    linarith

/-- `𝒯₀₀[φ₋(0)²] = 𝒯₀₀[φ₊(0)²]` (line 2427). -/
theorem cluster_exchange (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) :
    cluster (freeState g b J 0) [(true, 0), (false, 0), (false, 0), (false, 0)] = cluster (freeState g b J 0) [(true, 0), (false, 0), (true, 0), (true, 0)] := by
  rw [← cluster_flip hgb hJ [(true, 0), (false, 0), (false, 0), (false, 0)]]
  exact cluster_perm _ (List.Perm.swap _ _ _)

end Phi44Eps.Proofs.ReplicaWords
