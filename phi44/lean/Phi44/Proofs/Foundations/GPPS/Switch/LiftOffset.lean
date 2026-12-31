module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import all Phi44.Proofs.Foundations.GPPS.Switch.BlockMass
import all Phi44.Proofs.Foundations.GPPS.Switch.BlockTransport
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Shifting the microscopic source lists

For (3.6), the second source list starts after the last first-colour mark.
The full lift mass and each good or bad lift mass are unchanged by this
permutation of microscopic labels.
-/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

/-- Ordinary source parity using a specified offset at each site. -/
@[expose] public def HasOffsetSources {V : Type} {N : ℕ} (U : Finset V) (O A : Moment V)
    (m : Current (Option (V × Fin N))) : Prop :=
  ∀ x i, Odd (degree m (some (x, i))) ↔ x ∈ U ∧ O x ≤ i.val ∧ i.val < O x + A x

private def blockPerm {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N)) :
    Equiv.Perm (Option (V × Fin N)) :=
  Equiv.optionCongr
    { toFun := fun z => (z.1, σ z.1 z.2)
      invFun := fun z => (z.1, (σ z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((σ z.1).symm_apply_apply z.2)
      right_inv := fun z => Prod.ext rfl ((σ z.1).apply_symm_apply z.2) }

private theorem blockPerm_site {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N))
    (z : Option (V × Fin N)) : blockSite (blockPerm σ z) = blockSite z := by
  cases z <;> rfl

private theorem blockPerm_edge {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N))
    (e : Edge (Option (V × Fin N))) : (e.map (blockPerm σ)).map blockSite = e.map blockSite := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(blockSite (blockPerm σ u), blockSite (blockPerm σ v)) = s(blockSite u, blockSite v)
    rw [blockPerm_site, blockPerm_site]

private theorem relabel_bondWeight {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N))
    (g lam : ℝ) (U : Finset V) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (m : Current (Option (V × Fin N))) :
    bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost)
      (relabel (blockPerm σ) m) =
    bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) m := by
  classical
  rw [relabel_eq_map]
  unfold bondWeight
  have he : Function.Injective (Sym2.map (blockPerm σ)) := (edgeEquiv (blockPerm σ)).injective
  rw [Finsupp.prod_mapDomain_index_inj he]
  apply Finsupp.prod_congr
  intro e _
  have hv (z : Option (V × Fin N)) :
      (blockPerm σ z).elim (ghost = true) (· ∈ microVolume U N) ↔
      z.elim (ghost = true) (· ∈ microVolume U N) := by
    cases z with
    | none => rfl
    | some z => simp [blockPerm, microVolume]
  have hcut : (∀ y ∈ e.map (blockPerm σ), y.elim (ghost = true) (· ∈ microVolume U N)) ↔
      ∀ y ∈ e, y.elim (ghost = true) (· ∈ microVolume U N) := by
    refine ⟨fun h y hy => (hv y).mp (h _ (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)), ?_⟩
    intro h y hy
    obtain ⟨z, hz, rfl⟩ := Sym2.mem_map.mp hy
    exact (hv z).mpr (h z hz)
  by_cases hd : e.IsDiag <;>
    simp only [Sym2.isDiag_map (blockPerm σ).injective, cutCoupling, microCoupling, blockPerm_edge,
      hcut, hd, ite_true, ite_false]

private theorem relabel_projects {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N))
    (m : Current (Option (V × Fin N))) (n : Current (Option V)) :
    ProjectsTo (relabel (blockPerm σ) m) n ↔ ProjectsTo m n := by
  classical
  unfold ProjectsTo
  apply forall_congr'
  intro e
  rw [relabel_eq_map]
  have hi : Function.Injective (Sym2.map (blockPerm σ)) := (edgeEquiv (blockPerm σ)).injective
  rw [Finsupp.sum_mapDomain_index_inj hi]
  simp only [blockPerm_edge]

private theorem relabel_good {V : Type} {N : ℕ} (σ : V → Equiv.Perm (Fin N))
    (m : Current (Option (V × Fin N))) :
    IsGoodLift (relabel (blockPerm σ) m) ↔ IsGoodLift m := by
  classical
  have he (x : V) (i : Fin N) : (relabel (blockPerm σ) m).sum
      (fun e k => if some (x, σ x i) ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0) =
      m.sum (fun e k => if some (x, i) ∈ e ∧ ¬ (e.map blockSite).IsDiag then k else 0) := by
    rw [relabel_eq_map]
    have hi : Function.Injective (Sym2.map (blockPerm σ)) := (edgeEquiv (blockPerm σ)).injective
    rw [Finsupp.sum_mapDomain_index_inj hi]
    apply Finsupp.sum_congr
    intro e _
    have hm : some (x, σ x i) ∈ e.map (blockPerm σ) ↔ some (x, i) ∈ e := by
      change blockPerm σ (some (x, i)) ∈ e.map (blockPerm σ) ↔ _
      rw [Sym2.mem_map]
      exact ⟨fun ⟨u, hu, h⟩ => (blockPerm σ).injective h ▸ hu, fun h => ⟨_, h, rfl⟩⟩
    simp only [hm, blockPerm_edge]
  have hd (x : V) (i : Fin N) :
      degree (relabel (blockPerm σ) m) (some (x, σ x i)) = degree m (some (x, i)) :=
    degree_relabel (blockPerm σ) m (some (x, i))
  unfold IsGoodLift
  constructor
  · intro h x i
    simpa only [he, hd] using h x (σ x i)
  · intro h x i
    obtain ⟨j, rfl⟩ := (σ x).surjective i
    simpa only [he, hd] using h x j

private theorem exists_offset_perm {N o k : ℕ} (h : o + k ≤ N) :
    ∃ e : Equiv.Perm (Fin N), ∀ i : Fin N, i.val < k ↔
      o ≤ (e i).val ∧ (e i).val < o + k := by
  let f : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩,
    fun _ _ he => Fin.ext (congrArg (fun (i : Fin N) => i.val) he)⟩
  let g : Fin k ↪ Fin N := ⟨fun i => ⟨o + i.val, by have := i.isLt; omega⟩,
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  obtain ⟨e, he⟩ := exists_perm f g
  refine ⟨e, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hh := congrArg Fin.val (he ⟨i.val, hi⟩)
    change (e i).val = o + i.val at hh
    omega
  · let j : Fin k := ⟨(e i).val - o, by omega⟩
    have hj : g j = e i := Fin.ext (by change o + ((e i).val - o) = _; omega)
    have hji := e.injective ((he j).trans hj)
    exact hji ▸ j.isLt

/-- The good and bad renormalized lift masses for any prescribed source offset
agree with the unshifted masses in Proposition 3.28. -/
public theorem offset_liftMass {V : Type} {N : ℕ} (g lam : ℝ) (U : Finset V) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (O A : Moment V) (hN : ∀ x ∈ U, O x + A x ≤ N)
    (n : Current (Option V)) (good : Bool) :
    by
      classical
      exact ENNReal.ofReal (spinScale g N * N) ^ (∑ x ∈ U, A x) /
          blockMass g lam N ∅ ^ U.card *
        (∑' m : Current (Option (V × Fin N)),
          if HasOffsetSources U O A m ∧ ProjectsTo m n ∧ (IsGoodLift m ↔ good = true) then
            bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) m
          else 0) = liftMass g lam U ghost K A n good N := by
  classical
  let σ (x : V) := if h : x ∈ U then (exists_offset_perm (hN x h)).choose else Equiv.refl _
  have hσ (x : V) (hx : x ∈ U) (i : Fin N) :
      i.val < A x ↔ O x ≤ (σ x i).val ∧ (σ x i).val < O x + A x := by
    rw [show σ x = (exists_offset_perm (hN x hx)).choose by simp [σ, hx]]
    exact (exists_offset_perm (hN x hx)).choose_spec i
  have hS (m : Current (Option (V × Fin N))) :
      HasOffsetSources U O A (relabel (blockPerm σ) m) ↔ IsLiftSource U A m := by
    have hs (x : V) (i : Fin N) :
        (x ∈ U ∧ O x ≤ (σ x i).val ∧ (σ x i).val < O x + A x) ↔ x ∈ U ∧ i.val < A x :=
      and_congr_right (fun hx => (hσ x hx i).symm)
    have hd (x : V) (i : Fin N) :
        degree (relabel (blockPerm σ) m) (some (x, σ x i)) = degree m (some (x, i)) :=
      degree_relabel (blockPerm σ) m (some (x, i))
    refine ⟨fun h x i => ?_, fun h x i => ?_⟩
    · exact (hd x i ▸ h x (σ x i)).trans (hs x i)
    · obtain ⟨j, rfl⟩ := (σ x).surjective i
      rw [hd x j]
      exact (h x j).trans (hs x j).symm
  rw [liftMass]
  congr 1
  rw [← (relabel (blockPerm σ)).tsum_eq]
  exact tsum_congr fun m => by
    simp only [hS, relabel_projects, relabel_good, relabel_bondWeight]

end Phi44.Proofs.GPPS.Switch
