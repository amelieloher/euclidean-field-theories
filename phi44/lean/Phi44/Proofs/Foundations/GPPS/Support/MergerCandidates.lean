module

public import Phi44.Proofs.Foundations.GPPS.Support.GluingClasses
public import Phi44.Proofs.Foundations.GPPS.Support.DegreeBound
public import Phi44.Proofs.Foundations.GPPS.Support.PathCounting
import Phi44.Proofs.Foundations.GPPS.Support.ComponentParity

/-! # Many bounded-degree choices for each joining vertex

A long path in the first current supplies vertices on marked paths of the
double current. The sum-of-degrees bound controls how many vertices must
be discarded because their degree is too high.
-/

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def joinChoices {V : Type} [Fintype V] (q : CurrentPair V)
    (S I : Finset V) (D : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun z =>
    z ∉ S ∧ degree (q.1 + q.2) z ≤ D ∧ onMarkedPath (currentGraph (q.1 + q.2)) I z

theorem mem_joinChoices {V : Type} [Fintype V] {q : CurrentPair V}
    {S I : Finset V} {D : ℕ} {z : V} :
    z ∈ joinChoices q S I D ↔
      z ∉ S ∧ degree (q.1 + q.2) z ≤ D ∧ onMarkedPath (currentGraph (q.1 + q.2)) I z := by
  classical
  simp [joinChoices]

theorem joinChoices_card {V : Type} [Fintype V] (q : CurrentPair V)
    (S I : Finset V) {u : V} (hu : u ∈ I) (huS : u ∈ S)
    (hsource : IsingSources S q.1)
    (hI : ∀ v ∈ S, IsingConnected Finset.univ q.1 u v → v ∈ I)
    {L D : ℕ} {H η R : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hL : η * R < (L : ℝ) + 1)
    (hShort : ∀ v ∈ S, u ≠ v → ¬ hasShortPath q.1 u v L)
    (hmult : (multiplicity q.1 : ℝ) + (multiplicity q.2 : ℝ) ≤ H * R)
    (hHD : 2 * H ≤ (D : ℝ) * (η / 4))
    (hS : (S.card : ℝ) ≤ η / 4 * R) :
    η / 2 * R ≤ ((joinChoices q S I D).card : ℝ) := by
  classical
  let n := q.1 + q.2
  obtain ⟨v, hv, huv, hconn⟩ := connected_other_source S hsource huS
  have hvI := hI v hv hconn
  obtain ⟨p, hp⟩ := ((reachable_currentGraph q.1 u v).mpr hconn).elim_path
    (p := ∃ p : (currentGraph q.1).Walk u v, p.IsPath) (fun p => ⟨p.val, p.property⟩)
  have hlen : L < p.length := lt_of_not_ge (fun h => hShort v hv huv ⟨p, hp, h⟩)
  let p' := p.mapLe (currentGraph_add_left q.1 q.2)
  have hf : p'.support = p.support := SimpleGraph.Walk.support_mapLe_eq_support _ _
  have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.mk' (hf.symm ▸ hp.support_nodup)
  let U := p.support.toFinset
  let Bad := (Finset.univ : Finset V).filter fun z => D < degree n z
  let Good := joinChoices q S I D
  have hU : (U.card : ℝ) > η * R := by
    have hh : U.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
    rw [hh, Nat.cast_add, Nat.cast_one]
    exact hL.trans_le (add_le_add_left (show (L : ℝ) ≤ p.length by exact_mod_cast hlen.le) 1)
  have hBad : (Bad.card : ℝ) ≤ η / 4 * R := by
    have hd : (0 : ℝ) < D := by exact_mod_cast hD
    have hbd : D * Bad.card ≤ ∑ z : V, degree n z := by
      calc
        _ = ∑ _z ∈ Bad, D := by simp [Nat.mul_comm]
        _ ≤ ∑ z ∈ Bad, degree n z := Finset.sum_le_sum fun z hz =>
          (Finset.mem_filter.mp hz).2.le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hbd' := (show (D : ℝ) * (Bad.card : ℝ) ≤ (2 * multiplicity n : ℕ) by
      exact_mod_cast (hbd.trans (sum_degree_le_multiplicity n)))
    rw [Nat.cast_mul, Nat.cast_ofNat, show multiplicity n = multiplicity q.1 + multiplicity q.2 from
      multiplicity_add q.1 q.2, Nat.cast_add] at hbd'
    apply le_of_mul_le_mul_left _ hd
    exact hbd'.trans ((mul_le_mul_of_nonneg_left hmult (by norm_num)).trans
      (by rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hHD hR))
  have hsub : U ⊆ Good ∪ (S ∪ Bad) := by
    intro z hz
    have hpz : z ∈ p.support := List.mem_toFinset.mp hz
    by_cases hzS : z ∈ S
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzS)))
    · by_cases hzd : degree n z ≤ D
      · exact Finset.mem_union.mpr (Or.inl (mem_joinChoices.mpr
          ⟨hzS, hzd, u, hu, v, hvI, huv, p', hp', hf.symm ▸ hpz⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hzd⟩))))
  have hCard : U.card ≤ Good.card + S.card + Bad.card := by
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add_left (Finset.card_union_le _ _) _).trans_eq (Nat.add_assoc _ _ _).symm))
  have hCard' : (U.card : ℝ) ≤ (Good.card : ℝ) + S.card + Bad.card := by exact_mod_cast hCard
  change η / 2 * R ≤ (Good.card : ℝ)
  linarith only [hU, hCard', hBad, hS]

end Phi44.Proofs.GPPSSupport
