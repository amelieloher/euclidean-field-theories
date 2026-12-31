module

public import Phi44.Proofs.Foundations.GPPS.Limit.BareAtoms

/-! # Spin-test values of limiting exact current atoms -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS RawExpansion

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

/-- The locally fixed spin-test identity before taking the volume limit. -/
public theorem exact_atoms_spin_eventually
    (he : GPPSCurrentExpansion.Stmt)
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
    let J (i : ι) : ℝ := latticeInteriorCoupling V s(some (u i).val, some (v i).val)
    let A (x : V) := degree n (some x.val)
    let T (φ : Field) := bondRemovalTest E u v J A (restrictTo V φ)
    let b := (bondWeight (latticeInteriorCoupling V) n).toReal
    ∀ᶠ r in atTop, P r = b *
      ∫ φ, T φ ∂specification g lam 0 (box r) (if ghost then plusBoundary r else 0) := by
  classical
  intro F P J A T b
  let e (i : ι) := s(some (u i).val, some (v i).val)
  let η (r : ℕ) := if ghost then plusBoundary r else 0
  let L (r : ℕ) := specification g lam 0 (box r) (η r)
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
  exact heq

/-- The explicit value of the limiting probability for a bare mixed
atom. The two exact assignment tests are evaluated in the plus Gibbs
state and the free Gibbs state, respectively. -/
public theorem mixed_limit_bare_atom_spin
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt) (hfree : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P)
    {V : Finset Site} {ι : Type*} (E : Finset ι) (u v : ι → V)
    (hne : ∀ i ∈ E, u i ≠ v i)
    (hinj : Set.InjOn (fun i => s(some (u i).val, some (v i).val)) E)
    (n m : Current (Option Site))
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image (fun i => s(some (u i).val, some (v i).val)))
    (hm' : ∀ e, m e ≠ 0 → e ∈ E.image (fun i => s(some (u i).val, some (v i).val))) :
    let F := E.image (fun i => s(some (u i).val, some (v i).val))
    let J (i : ι) : ℝ := latticeInteriorCoupling V s(some (u i).val, some (v i).val)
    let T (k : Current (Option Site)) (φ : Field) :=
      bondRemovalTest E u v J (fun x => degree k (some x.val)) (restrictTo V φ)
    let b (k : Current (Option Site)) := (bondWeight (latticeInteriorCoupling V) k).toReal
    P {q | q.1 ∈ bareAtom F n m} =
      ENNReal.ofReal (b n * ∫ φ, T n φ ∂γ) *
        ENNReal.ofReal (b m * ∫ φ, T m φ ∂freeState g lam) := by
  intro F J T b
  let : IsProbabilityMeasure γ := hγ.1.1.1
  let : IsProbabilityMeasure (freeState g lam) := (hfree g hg lam).2.1
  let A (r : ℕ) (c : Bool) (k : Current (Option Site)) :=
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    ((∑' j : {j : Current (Option Site) // selectCurrent F j = k}, currentWeight g lam U c K 0 j.val) /
      currentMass g lam U c K 0)
  have hfin (r : ℕ) (c : Bool) (k : Current (Option Site)) : A r c k ≠ ⊤ := by
    obtain ⟨_, _, h0, htop, _, _⟩ := (he g hg lam).2.2.1 Site (box r) c
      (latticeCoupling (box r) (plusBoundary r)) 0
    apply ENNReal.div_ne_top _ h0.ne'
    refine ne_top_of_le_ne_top htop.ne ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (currentWeight g lam (box r) c (latticeCoupling (box r) (plusBoundary r)) 0)
  have hp := (plus_bond_removal_test_limit hm hg lam
    (plus_box_convergence he hm hext hfkg hg lam hγ) E u v J (fun x => degree n (some x.val))).2.2
  have hf := (free_bond_removal_test_limit hm hg lam (hfree g hg lam).2.2
    E u v J (fun x => degree m (some x.val))).2.2
  have hp' : Tendsto (fun r => (A r true n).toReal) atTop (𝓝 (b n * ∫ φ, T n φ ∂γ)) := by
    exact (hp.const_mul (b n)).congr'
      ((exact_atoms_spin_eventually he hg lam E u v hne hinj n hn true).mono fun _ h => h.symm)
  have hf' : Tendsto (fun r => (A r false m).toReal) atTop (𝓝 (b m * ∫ φ, T m φ ∂freeState g lam)) := by
    exact (hf.const_mul (b m)).congr'
      ((exact_atoms_spin_eventually he hg lam E u v hne hinj m hm' false).mono fun _ h => h.symm)
  have hpe : Tendsto (fun r => A r true n) atTop (𝓝 (ENNReal.ofReal (b n * ∫ φ, T n φ ∂γ))) :=
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hp').congr fun r => ENNReal.ofReal_toReal (hfin r true n)
  have hfe : Tendsto (fun r => A r false m) atTop
      (𝓝 (ENNReal.ofReal (b m * ∫ φ, T m φ ∂freeState g lam))) :=
    (ENNReal.continuous_ofReal.tendsto _ |>.comp hf').congr fun r => ENNReal.ofReal_toReal (hfin r false m)
  let Q : Set (TangledPair Site) := {q | q.1 ∈ bareAtom F n m}
  have ht : Tendsto (fun r => mixedLaw g lam ρ r Q) atTop
      (𝓝 (ENNReal.ofReal (b n * ∫ φ, T n φ ∂γ) *
        ENNReal.ofReal (b m * ∫ φ, T m φ ∂freeState g lam))) :=
    (ENNReal.Tendsto.mul hpe (Or.inr ENNReal.ofReal_ne_top) hfe (Or.inr ENNReal.ofReal_ne_top)).congr
      fun r => (mixed_law_bare_atom he hg hρ r F n m hn hm').symm
  have hQ : MeasurableSet Q := measurable_fst (measurable_bareAtom F n m)
  have hQc : IsCurrentCylinder Q := by
    refine ⟨F, ∅, fun p q h _ => ?_⟩
    change ((∀ e ∈ F, p.1.1 e = n e) ∧ (∀ e ∈ F, p.1.2 e = m e)) ↔
      ((∀ e ∈ F, q.1.1 e = n e) ∧ (∀ e ∈ F, q.1.2 e = m e))
    exact and_congr (forall₂_congr fun e he' => by rw [(h e he').1])
      (forall₂_congr fun e he' => by rw [(h e he').2])
  exact tendsto_nhds_unique (hP.2.2 Q hQ hQc) ht

end Phi44.Proofs.GPPSLimit
