module

public import Phi44.Proofs.Foundations.GPPS.Limit.RawExpansion
public import Phi44.Proofs.Foundations.GPPS.Limit.BondTests
public import Phi44.Proofs.Foundations.GPPS.Limit.PlusConvergence
public import Phi44.Statements.Foundations.P1.Gibbs

/-! # Convergence of exact finite edge assignments in the two spin limits -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS RawExpansion

public theorem interior_coupling_local {U V : Finset Site} (hVU : V ⊆ U)
    (x y : V) :
    latticeInteriorCoupling U s(some x.val, some y.val) =
      latticeInteriorCoupling V s(some x.val, some y.val) := by
  classical
  unfold latticeInteriorCoupling
  symm
  rw [Finset.sum_subset hVU]
  · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : s(some x.val, some y.val) = s(some z, some (z + unitVec k))
    · have hlast : z + unitVec k ∈ V := by
        have hmem : some (z + unitVec k) ∈ s(some x.val, some y.val) := h ▸ Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem with he | he
        · exact Option.some.inj he ▸ x.property
        · exact Option.some.inj he ▸ y.property
      simp only [h, true_and, hlast, hVU hlast, ite_true]
    · simp only [h, false_and, ite_false]
  · intro z _ hnot
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    intro ⟨he, _⟩
    have hmem : some z ∈ s(some x.val, some y.val) := he ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with hh | hh
    · exact hnot (Option.some.inj hh ▸ x.property)
    · exact hnot (Option.some.inj hh ▸ y.property)

public theorem ordinary_lattice_coupling (U : Finset Site) (η : Field) (x y : Site) :
    latticeCoupling U η s(some x, some y) = latticeInteriorCoupling U s(some x, some y) := by
  unfold latticeCoupling
  rw [Finset.sum_eq_zero, add_zero]
  intro z _
  exact ite_eq_right (by simp)

public theorem ordinary_cut_coupling {U : Finset Site} {K : Edge (Option Site) → NNReal}
    {x y : Site} (hx : x ∈ U) (hy : y ∈ U) (ghost : Bool) :
    cutCoupling K U ghost s(some x, some y) = K s(some x, some y) := by
  unfold cutCoupling
  refine ite_eq_left ?_
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx
  · exact hy

private theorem interior_ghost_zero (U : Finset Site) (x : Option Site) :
    latticeInteriorCoupling U s(x, none) = 0 := by
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
  exact ite_eq_right (by simp)

private theorem lattice_zero_boundary (U : Finset Site) :
    latticeCoupling U 0 = latticeInteriorCoupling U := by
  funext e
  unfold latticeCoupling latticeGhostField
  simp

public theorem free_spinLaw (U : Finset Site) (η : Field) (g lam : ℝ) :
    spinLaw g lam U false (latticeCoupling U η) =
      spinLaw g lam U true (latticeCoupling U 0) := by
  have hc : cutCoupling (latticeCoupling U η) U false =
      cutCoupling (latticeCoupling U 0) U true := by
    funext e
    induction e using Sym2.ind with
    | _ a b =>
      cases a with
      | none =>
        rw [Sym2.eq_swap]
        have hf : ¬ ∀ z ∈ s(b, none), z.elim (false = true) (· ∈ U) :=
          fun h => Bool.noConfusion (h _ (Sym2.mem_mk_right _ _))
        unfold cutCoupling
        rw [ite_eq_right hf, lattice_zero_boundary, interior_ghost_zero, ite_self]
      | some x =>
        cases b with
        | none =>
          have hf : ¬ ∀ z ∈ s(some x, none), z.elim (false = true) (· ∈ U) :=
            fun h => Bool.noConfusion (h _ (Sym2.mem_mk_right _ _))
          unfold cutCoupling
          rw [ite_eq_right hf, lattice_zero_boundary, interior_ghost_zero, ite_self]
        | some y =>
          simp only [cutCoupling, Sym2.forall_mem_pair, Option.elim_some, ordinary_lattice_coupling]
  have hw : spinWeight g lam U false (latticeCoupling U η) =
      spinWeight g lam U true (latticeCoupling U 0) := by
    funext φ
    simp only [spinWeight, hc]
  simp only [spinLaw, hw]

private theorem degree_outside {V : Finset Site} {ι : Type*} (E : Finset ι) (u v : ι → V)
    (n : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image (fun i => s(some (u i).val, some (v i).val)))
    {x : Site} (hx : x ∉ V) :
    degree n (some x) = 0 := by
  classical
  unfold degree Finsupp.sum
  refine Finset.sum_eq_zero fun e he => ite_eq_right ?_
  intro h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hn e (Finsupp.mem_support_iff.mp he))
  rcases Sym2.mem_iff.mp h.1 with h | h
  · exact hx (Option.some.inj h ▸ (u i).property)
  · exact hx (Option.some.inj h ▸ (v i).property)

private theorem monomial_restrict_of_degree_zero {U V : Finset Site} (hVU : V ⊆ U)
    {n : Current (Option Site)} (hn : ∀ x ∉ V, degree n (some x) = 0) (φ : Field) :
    monomial U (fun x => degree n (some x)) (restrictTo U φ) =
      ∏ x : V, (restrictTo V φ x) ^ degree n (some x.val) := by
  classical
  unfold monomial restrictTo
  rw [← Finset.attach_eq_univ, ← Finset.attach_eq_univ,
    Finset.prod_attach U (fun x => φ x ^ degree n (some x)),
    Finset.prod_attach V (fun x => φ x ^ degree n (some x))]
  exact (Finset.prod_subset hVU (fun x _ hx => by rw [hn x hx, pow_zero])).symm

/-- The probability of any fixed assignment to distinct ordinary edges
converges for the plus current and the free current. The selected exponents
in the spin test are the degrees of the assignment. -/
public theorem exact_atoms_converge
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {V : Finset Site} {ι : Type*}
    (E : Finset ι) (u v : ι → V)
    (hne : ∀ i ∈ E, u i ≠ v i)
    (hinj : Set.InjOn (fun i => s(some (u i).val, some (v i).val)) E)
    (n : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image (fun i => s(some (u i).val, some (v i).val)))
    (ghost : Bool) :
    let F := E.image (fun i => s(some (u i).val, some (v i).val))
    let P (r : ℕ) :=
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      ((∑' m : {m : Current (Option Site) // selectCurrent F m = n},
        currentWeight g lam U ghost K 0 m.val) / currentMass g lam U ghost K 0).toReal
    ∃ p : ℝ, Tendsto P atTop (𝓝 p) := by
  classical
  intro F P
  let e (i : ι) := s(some (u i).val, some (v i).val)
  let J (i : ι) : ℝ := latticeInteriorCoupling V (e i)
  let A (x : V) := degree n (some x.val)
  let T (φ : Field) := bondRemovalTest E u v J A (restrictTo V φ)
  let η (r : ℕ) := if ghost then plusBoundary r else 0
  let L (r : ℕ) := specification g lam 0 (box r) (η r)
  let b := (bondWeight (latticeInteriorCoupling V) n).toReal
  have hV : ∀ᶠ r in atTop, V ⊆ box r :=
    (Filter.eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)
  have heq : ∀ᶠ r in atTop, P r = b * ∫ φ, T φ ∂L r := by
    filter_upwards [hV] with r hr
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    let u' (i : ι) : U := ⟨(u i).val, hr (u i).property⟩
    let v' (i : ι) : U := ⟨(v i).val, hr (v i).property⟩
    have hK (i : ι) : K (e i) = latticeInteriorCoupling V (e i) := by
      exact (ordinary_lattice_coupling U (plusBoundary r) _ _).trans (interior_coupling_local hr (u i) (v i))
    have hb : bondWeight (cutCoupling K U ghost) n = bondWeight (latticeInteriorCoupling V) n := by
      unfold bondWeight Finsupp.prod
      refine Finset.prod_congr rfl fun e' he' => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hn e' (Finsupp.mem_support_iff.mp he'))
      dsimp only
      rw [ordinary_cut_coupling (u' i).property (v' i).property, hK i]
    have hη : ∀ x ∉ U, 0 ≤ η r x := by
      intro x _
      cases ghost <;> simp [η, plusBoundary, Real.rpow_nonneg]
    have hmap := ((he g hg lam).2.2.2.1 U (η r) hη).2
    have hspin : spinLaw g lam U ghost K = (L r).map (restrictTo U) := by
      rw [hmap]
      cases ghost with
      | false => exact free_spinLaw U (plusBoundary r) g lam
      | true => rfl
    let G (z : U → ℝ) := monomial U (fun x => degree n (some x)) z *
      Real.exp (-removedBondEnergy U ghost F K z)
    have hT (φ : Field) : G (restrictTo U φ) = T φ := by
      unfold G T bondRemovalTest
      have hrem : removedBondEnergy U ghost F K (restrictTo U φ) =
          ∑ i ∈ E, (K (e i) : ℝ) * φ (u i).val * φ (v i).val := by
        convert removed_energy_indexed E ghost K u' v'
          (fun i hi h => hne i hi (Subtype.ext (congrArg (fun z : U => z.val) h)))
          hinj (restrictTo U φ) using 2
        · ext f
          simp only [F, Finset.mem_image, u', v']
        · rfl
      rw [monomial_restrict_of_degree_zero hr (fun _ hx => degree_outside E u v n hn hx), hrem]
      simp only [restrictTo, A]
      congr 3
      exact Finset.sum_congr rfl fun i _ => by rw [hK i]
    have hmass := (exact_assignment_spin_integral (U := U) hg lam ghost F K n hn).2
    change P r = (bondWeight (cutCoupling K U ghost) n).toReal * ∫ φ, G φ ∂spinLaw g lam U ghost K at hmass
    rw [hmass, hb, hspin]
    have hG := (exact_assignment_spin_integral (U := U) hg lam ghost F K n hn).1
    change Integrable G (spinLaw g lam U ghost K) at hG
    rw [hspin] at hG
    have hrestrict : Measurable (restrictTo U) := Measurable.of_eval fun x => measurable_pi_apply x.val
    rw [integral_map hrestrict.aemeasurable hG.aestronglyMeasurable]
    simp only [hT, b]
  cases ghost with
  | false =>
    have hF := (hfree g hg lam).2
    let : IsProbabilityMeasure (freeState g lam) := hF.1
    have h := (free_bond_removal_test_limit hm hg lam hF.2 E u v J A).2.2
    exact ⟨_, (h.const_mul b).congr' (heq.mono fun _ hr => hr.symm)⟩
  | true =>
    obtain ⟨γ, hγ, _⟩ := (hext g hg lam).2.1
    let : IsProbabilityMeasure γ := hγ.1.1.1
    have hc := plus_box_convergence he hm hext hfkg hg lam hγ
    have h := (plus_bond_removal_test_limit hm hg lam hc E u v J A).2.2
    exact ⟨_, (h.const_mul b).congr' (heq.mono fun _ hr => hr.symm)⟩

end Phi44.Proofs.GPPSLimit
