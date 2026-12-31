module

public import Phi44.Proofs.Foundations.GPPS.Limit.FreeFullTest
public import Phi44.Proofs.Foundations.GPPS.Limit.SpinAtoms
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Exact spin tests on positively oriented lattice bonds -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

@[expose] public def positiveBond (e : Site × Fin 4) : Edge (Option Site) :=
  s(some e.1, some (e.1 + unitVec e.2))

private theorem sum_unitVec (k : Fin 4) : (∑ i, unitVec k i) = 1 := by
  simp [unitVec, Pi.single_apply]

public theorem positiveBond_injective : Function.Injective positiveBond := by
  classical
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.mp h with h | h
  · have hxy : x = y := Option.some.inj h.1
    subst y
    have H : unitVec i = unitVec j := add_left_cancel (Option.some.inj h.2)
    have hij : i = j := by
      by_contra hn
      have hh := congrFun H i
      simp [unitVec, hn] at hh
    subst j
    rfl
  · have h₁ : x = y + unitVec j := Option.some.inj h.1
    have h₂ : x + unitVec i = y := Option.some.inj h.2
    have hh : unitVec j + unitVec i = 0 := by
      have hh' : y + (unitVec j + unitVec i) = y + 0 := by
        rw [← add_assoc, ← h₁, h₂, add_zero]
      exact add_left_cancel hh'
    have hsum := congrArg (fun z : Site => ∑ i, z i) hh
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unitVec, Pi.zero_apply, Finset.sum_const_zero] at hsum
    norm_num at hsum

public theorem positiveBond_not_diag (e : Site × Fin 4) : ¬ (positiveBond e).IsDiag := by
  intro h
  have he := Option.some.inj (Sym2.mk_isDiag_iff.mp h)
  have he' : unitVec e.2 = 0 :=
    add_left_cancel (show e.1 + unitVec e.2 = e.1 + 0 by rw [← he, add_zero])
  have hs := congrArg (fun z : Site => ∑ i, z i) he'
  simp [sum_unitVec] at hs

public theorem positiveBond_coupling {V : Finset Site} {e : Site × Fin 4}
    (hu : e.1 ∈ V) (hv : e.1 + unitVec e.2 ∈ V) :
    latticeInteriorCoupling V (positiveBond e) = 1 := by
  classical
  unfold latticeInteriorCoupling
  have H (x : Site) (k : Fin 4) :
      (positiveBond e = s(some x, some (x + unitVec k)) ∧ x + unitVec k ∈ V) ↔
      x = e.1 ∧ k = e.2 := by
    constructor
    · intro h
      have he : e = (x,k) := positiveBond_injective h.1
      exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, hv⟩
  simp_rw [H, ite_and]
  rw [Finset.sum_eq_single e.1]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    exact (hx hu).elim

@[expose] public noncomputable def orientedTest (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) (φ : Field) : ℝ :=
  (∏ e ∈ E, bondValue e φ ^ n (positiveBond e)) *
    Real.exp (weakeningLog E (fun _ => 1) φ)

@[expose] public noncomputable def orientedWeight (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) : ℝ :=
  ∏ e ∈ E, ((n (positiveBond e)).factorial : ℝ)⁻¹

/-- Each bond is copied exactly as many times as it occurs in the
assigned current. -/
@[expose] public noncomputable def assignedCopies (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) : Finset (Sigma fun _ : Site × Fin 4 => ℕ) :=
  E.sigma fun e => Finset.range (n (positiveBond e))

public theorem assignedCopies_mem {E : Finset (Site × Fin 4)} {n : Current (Option Site)}
    {i : Sigma fun _ : Site × Fin 4 => ℕ} (hi : i ∈ assignedCopies E n) : i.1 ∈ E :=
  (Finset.mem_sigma.mp hi).1

public theorem assignedCopies_prod (E : Finset (Site × Fin 4)) (n : Current (Option Site)) (φ : Field) :
    (∏ i ∈ assignedCopies E n, bondValue i.1 φ) = ∏ e ∈ E, bondValue e φ ^ n (positiveBond e) := by
  simp only [assignedCopies, Finset.prod_sigma, Finset.prod_const, Finset.card_range]

public theorem orientedTest_poly (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    (fun φ => ∏ e ∈ E, bondValue e φ ^ n (positiveBond e)) ∈ spinPolynomials := by
  simpa only [assignedCopies_prod] using spinPolynomial_bond_product (assignedCopies E n) Sigma.fst

private theorem eq_endpoint_power {V : Finset Site} {e : Site × Fin 4} (hu : e.1 ∈ V)
    (hv : e.1 + unitVec e.2 ∈ V) (m : ℕ) (φ : Field) :
    (∏ i : V, φ i.val ^ (if some i.val ∈ positiveBond e ∧ ¬ (positiveBond e).IsDiag then m else 0)) =
      (bondValue e φ) ^ m := by
  classical
  have huv : e.1 ≠ e.1 + unitVec e.2 := by
    intro hh
    exact positiveBond_not_diag e (Sym2.mk_isDiag_iff.mpr (congrArg some hh))
  let u : V := ⟨e.1, hu⟩
  let v : V := ⟨e.1 + unitVec e.2, hv⟩
  have huv' : u ≠ v := fun h => huv (congrArg Subtype.val h)
  have h (i : V) :
      (some i.val ∈ positiveBond e ∧ ¬ (positiveBond e).IsDiag) ↔ i = u ∨ i = v := by
    rw [and_iff_left (positiveBond_not_diag e)]
    simp only [positiveBond, Sym2.mem_iff, Option.some.injEq]
    change (i.val = u.val ∨ i.val = v.val) ↔ _
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  simp_rw [h]
  rw [← Finset.prod_subset (show ({u,v} : Finset V) ⊆ Finset.univ by exact Finset.subset_univ _)]
  · simp [huv', bondValue, u, v, mul_pow]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [ite_eq_right hx, pow_zero]

public theorem oriented_degree_monomial (E : Finset (Site × Fin 4)) (n : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) (φ : Field) :
    (∏ i : bondSites E, φ i.val ^ degree n (some i.val)) =
      ∏ e ∈ E, bondValue e φ ^ n (positiveBond e) := by
  classical
  have hs : n.support ⊆ E.image positiveBond := fun x hx => hn x (Finsupp.mem_support_iff.mp hx)
  have H (i : bondSites E) : degree n (some i.val) =
      ∑ e ∈ E, if some i.val ∈ positiveBond e ∧ ¬ (positiveBond e).IsDiag
        then n (positiveBond e) else 0 := by
    unfold degree
    rw [n.sum_of_support_subset hs _ (fun x _ => by simp),
      Finset.sum_image positiveBond_injective.injOn]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
  simp_rw [H, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun e he => eq_endpoint_power
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => e.1 + unitVec e.2) he)) _ φ

private theorem oriented_weight_eq (E : Finset (Site × Fin 4)) (n : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond) :
    (bondWeight (latticeInteriorCoupling (bondSites E)) n).toReal = orientedWeight E n := by
  classical
  have hs : n.support ⊆ E.image positiveBond := fun x hx => hn x (Finsupp.mem_support_iff.mp hx)
  unfold bondWeight orientedWeight
  rw [n.prod_of_support_subset hs _ (fun x hx => ?_), ENNReal.toReal_prod,
    Finset.prod_image positiveBond_injective.injOn]
  · refine Finset.prod_congr rfl fun e he => ?_
    have h₁ : e.1 ∈ bondSites E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have h₂ : e.1 + unitVec e.2 ∈ bondSites E :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => e.1 + unitVec e.2) he)
    simp [positiveBond_not_diag e, positiveBond_coupling h₁ h₂, one_div]
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    simp [positiveBond_not_diag e]

/-- The probability of a bare atom written with positively oriented
bonds, so that both translated and disjoint unions use the same test. -/
public theorem mixed_limit_oriented_atom_data
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (E : Finset (Site × Fin 4))
    (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond)
    (hm' : ∀ e, m e ≠ 0 → e ∈ E.image positiveBond) :
    (P {q | q.1 ∈ bareAtom (E.image positiveBond) n m} =
      ENNReal.ofReal (orientedWeight E n * ∫ φ, orientedTest E n φ ∂γ) *
        ENNReal.ofReal (orientedWeight E m * ∫ φ, orientedTest E m φ ∂freeState g lam)) ∧
      0 ≤ (∫ φ, orientedTest E n φ ∂γ) ∧
      0 ≤ ∫ φ, orientedTest E m φ ∂freeState g lam := by
  classical
  let V := bondSites E
  let u (e : E) : V := ⟨e.val.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)⟩
  let v (e : E) : V := ⟨e.val.1 + unitVec e.val.2, Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun e => e.1 + unitVec e.2) e.property)⟩
  have hne (e : E) (_ : e ∈ Finset.univ) : u e ≠ v e := by
    intro H
    exact positiveBond_not_diag e.val
      (Sym2.mk_isDiag_iff.mpr (congrArg (fun x : V => some x.val) H))
  have hi : Set.InjOn (fun e : E => s(some (u e).val, some (v e).val)) (↑(Finset.univ : Finset E) : Set E) :=
    fun x _ y _ h => Subtype.ext (positiveBond_injective h)
  have heq : (Finset.univ : Finset E).image (fun e => s(some (u e).val, some (v e).val)) =
      E.image positiveBond := by
    change (Finset.univ : Finset E).image (fun i => positiveBond i.val) = _
    ext e
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists] using
      (show (∃ i : E, positiveBond i.val = e) ↔ ∃ i ∈ E, positiveBond i = e from
        ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hi, hh⟩ => ⟨⟨i, hi⟩, hh⟩⟩)
  have hJ (e : E) :
      latticeInteriorCoupling V s(some (u e).val, some (v e).val) = 1 :=
    positiveBond_coupling (u e).property (v e).property
  have ht (k : Current (Option Site)) (hk : ∀ e, k e ≠ 0 → e ∈ E.image positiveBond) (φ : Field) :
      bondRemovalTest (Finset.univ : Finset E) u v
        (fun i => (latticeInteriorCoupling V s(some (u i).val, some (v i).val) : ℝ))
        (fun x => degree k (some x.val)) (restrictTo V φ) = orientedTest E k φ := by
    unfold bondRemovalTest orientedTest
    simp only [hJ, NNReal.coe_one, one_mul, restrictTo]
    rw [oriented_degree_monomial E k hk]
    congr 2
    unfold weakeningLog
    simp only [one_mul]
    rw [← Finset.attach_eq_univ]
    exact congrArg Neg.neg (Finset.sum_attach E (fun e => φ e.1 * φ (e.1 + unitVec e.2)))
  have H := mixed_limit_bare_atom_spin he hm hext hfkg hfree hg lam hγ hρ hP
    (Finset.univ : Finset E) u v hne hi n m
    (fun e he' => heq.symm ▸ hn e he') (fun e he' => heq.symm ▸ hm' e he')
  dsimp only at H
  rw [heq, oriented_weight_eq E n hn, oriented_weight_eq E m hm'] at H
  let J (i : E) := (latticeInteriorCoupling V s(some (u i).val, some (v i).val) : ℝ)
  let : IsProbabilityMeasure γ := hγ.1.1.1
  let : IsProbabilityMeasure (freeState g lam) := (hfree g hg lam).2.1
  have ha (k : Current (Option Site)) (hk : ∀ e, k e ≠ 0 → e ∈ E.image positiveBond)
      (ghost : Bool) : ∀ᶠ r in atTop, 0 ≤ ∫ φ, orientedTest E k φ
        ∂specification g lam 0 (box r) (if ghost then plusBoundary r else 0) := by
    have H' := exact_atoms_spin_eventually he hg lam (Finset.univ : Finset E) u v hne hi
      k (fun e he' => heq.symm ▸ hk e he') ghost
    filter_upwards [H'] with r hr
    dsimp only at hr
    simp only [ht k hk] at hr
    rw [oriented_weight_eq E k hk] at hr
    have hb : 0 < orientedWeight E k := by
      unfold orientedWeight
      exact Finset.prod_pos fun i _ => inv_pos.mpr (by exact_mod_cast Nat.factorial_pos (k (positiveBond i)))
    exact nonneg_of_mul_nonneg_right (hr ▸ ENNReal.toReal_nonneg) hb
  refine ⟨by simpa only [ht n hn, ht m hm'] using H, ?_, ?_⟩
  · have hh := (plus_bond_removal_test_limit hm hg lam
      (plus_box_convergence he hm hext hfkg hg lam hγ) (Finset.univ : Finset E) u v J
      (fun x => degree n (some x.val))).2.2
    exact ge_of_tendsto (by simpa only [J, ht n hn] using hh)
      (by simpa only [ite_true] using ha n hn true)
  · have hh := (free_bond_removal_test_limit hm hg lam (hfree g hg lam).2.2
      (Finset.univ : Finset E) u v J (fun x => degree m (some x.val))).2.2
    exact ge_of_tendsto (by simpa only [J, ht m hm'] using hh)
      (by simpa only [Bool.false_eq_true, ite_false, boxGibbs] using ha m hm' false)

end Phi44.Proofs.GPPSLimit
