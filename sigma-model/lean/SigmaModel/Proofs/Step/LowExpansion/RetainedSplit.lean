module

public import SigmaModel.Proofs.Step.LowExpansion.DisplacementTail
public import SigmaModel.Proofs.Step.LowExpansion.CutFormal

/-! Split a finite retained family into its short part and exterior part (L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

theorem retained_split {A : Type} (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (f : A → ℝ) (hP : {a | P a}.Finite) (hQ : ∀ a, Q a → P a) :
    (∑' a, if P a then f a else 0) =
      (∑' a, if Q a then f a else 0) +
      ∑ a ∈ hP.toFinset.filter (fun a => ¬ Q a), f a := by
  let S := hP.toFinset
  have hz (a : A) (ha : a ∉ S) : ¬ P a :=
    fun hp => ha ((Set.Finite.mem_toFinset hP).mpr hp)
  rw [tsum_eq_sum (s := S) (fun a ha => by simp [hz a ha]),
    tsum_eq_sum (s := S) (fun a ha => by
      have hq : ¬ Q a := fun hh => hz a ha (hQ a hh)
      simp [hq])]
  rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hp := (Set.Finite.mem_toFinset hP).mp ha
  change P a at hp
  by_cases hq : Q a <;> simp [hq,hp]

/-- Displacement truncation leaves each individual polynomial value identical. -/
theorem cut_pathPoly (I : FormalInput Lattice Lattice) (T : ℝ) {n k : ℕ}
    (φ : Leg Lattice Lattice → Amb n) (x : Lattice)
    (r : Fin k → Site 0 0 × Site 0 0) (t : ℝ) :
    FormalInput.pathPoly (cutFormal I T) φ x r t = FormalInput.pathPoly I φ x r t := by
  rfl

theorem cut_siteWeight (I : FormalInput Lattice Lattice) (T : ℝ) :
    (cutFormal I T).siteWeight = I.siteWeight := by
  rfl

end SigmaModel.LowExpansionAux
