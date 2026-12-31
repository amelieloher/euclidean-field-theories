module

public import SigmaModel.Statements.Step.Poly
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Reconstruction of homogeneous coefficient families (L1964–L1968). -/

public section

namespace SigmaModel.ExactMatch

open Classical

abbrev Monomial := Sym2 (Leg Lattice Lattice) →₀ ℕ
abbrev Pairs (h : ℕ) := Fin h → Site 0 0 × Site 0 0

@[expose] noncomputable def degree : Monomial →+ ℕ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℕ)

theorem degree_eq (m : Monomial) : degree m = m.sum (fun _ k => k) := by
  rw [degree, Finsupp.liftAddHom_apply]
  rfl

theorem degree_pair (h : ℕ) (r : Pairs h) : degree (pairMonomial r) = h := by
  simp [pairMonomial, degree, Finsupp.liftAddHom_apply]

theorem pair_support {h : ℕ} (r : Pairs h) (i : Fin h) :
    s(Leg.out (X := Lattice) (toLattice (r i).1), Leg.out (toLattice (r i).2)) ∈
      (pairMonomial r).support := by
  rw [Finsupp.mem_support_iff, pairMonomial, Finsupp.finsetSum_apply]
  have hle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun k : Fin h => (Finsupp.single
      s(Leg.out (X := Lattice) (toLattice (r k).1), Leg.out (toLattice (r k).2)) 1)
        s(Leg.out (X := Lattice) (toLattice (r i).1), Leg.out (toLattice (r i).2)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Finsupp.single_eq_same] at hle
  omega

private noncomputable def sites (m : Monomial) : Finset (Site 0 0) :=
  (m.support.biUnion fun s => {s.out.1, s.out.2}).image fun a =>
    match a with
    | .out Y => toPlane Y
    | _ => 0

private theorem pair_mem_sites {h : ℕ} {m : Monomial} {r : Pairs h}
    (hr : pairMonomial r = m) (i : Fin h) :
    (r i).1 ∈ sites m ∧ (r i).2 ∈ sites m := by
  have hs := hr ▸ pair_support r i
  let s := s(Leg.out (X := Lattice) (toLattice (r i).1), Leg.out (toLattice (r i).2))
  have hl (a : Leg Lattice Lattice) (ha : a ∈ s) :
      a ∈ m.support.biUnion (fun s => {s.out.1, s.out.2}) := by
    apply Finset.mem_biUnion.mpr
    refine ⟨s, hs, ?_⟩
    have he : s(s.out.1, s.out.2) = s := Quot.out_eq s
    rw [← he] at ha
    simpa only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff] using ha
  have h₁ := hl _ (Sym2.mem_mk_left (Leg.out (X := Lattice) (toLattice (r i).1))
    (Leg.out (toLattice (r i).2)))
  have h₂ := hl _ (Sym2.mem_mk_right (Leg.out (X := Lattice) (toLattice (r i).1))
    (Leg.out (toLattice (r i).2)))
  have hInv (x : Site 0 0) : toPlane (toLattice x) = x := by
    apply toLattice_injective
    exact LocSiteSums.toLattice_toPlane _
  constructor <;> unfold sites
  · exact Finset.mem_image.mpr ⟨.out (toLattice (r i).1), h₁, hInv _⟩
  · exact Finset.mem_image.mpr ⟨.out (toLattice (r i).2), h₂, hInv _⟩

theorem pair_fiber_finite (h : ℕ) (m : Monomial) :
    Set.Finite {r : Pairs h | pairMonomial r = m} := by
  let S := sites m
  let f : {r : Pairs h // pairMonomial r = m} → (Fin h → S × S) :=
    fun r i => (⟨(r.val i).1, (pair_mem_sites r.property i).1⟩,
      ⟨(r.val i).2, (pair_mem_sites r.property i).2⟩)
  have hf : Function.Injective f := by
    intro r t he
    apply Subtype.ext
    funext i
    exact Prod.ext (congrArg (fun z => (z i).1.val) he) (congrArg (fun z => (z i).2.val) he)
  exact @Set.toFinite _ _ (Finite.of_injective f hf)

private theorem sum_singletons {α : Type} {h : ℕ} (f : Fin h → α) :
    (∑ i, ({f i} : Multiset α)) = (List.ofFn f : Multiset α) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, ← Multiset.cons_coe, ← ih, Multiset.singleton_add]

theorem pair_fiber_nonempty {h : ℕ} {m : Monomial}
    (hm : degree m = h)
    (hout : ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)) :
    ∃ r : Pairs h, pairMonomial r = m := by
  let l := m.toMultiset.toList
  have hl : l.length = h := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    change m.sum (fun _ k => k) = h
    exact (degree_eq m).symm.trans hm
  let f (i : Fin h) := l.get (Fin.cast hl.symm i)
  have hf (i : Fin h) : f i ∈ m.support := by
    rw [← Finsupp.mem_toMultiset]
    exact Multiset.mem_toList.mp (List.get_mem l (Fin.cast hl.symm i))
  choose Y Z he using fun i : Fin h => hout (f i) (hf i)
  refine ⟨fun i => (toPlane (Y i), toPlane (Z i)), ?_⟩
  simp only [pairMonomial, LocSiteSums.toLattice_toPlane, ← he]
  apply Multiset.toFinsupp.symm.injective
  change Finsupp.toMultiset (∑ i, Finsupp.single (f i) 1) = m.toMultiset
  rw [Finsupp.toMultiset_sum]
  simp only [Finsupp.toMultiset_single, one_nsmul, sum_singletons]
  have he' : List.ofFn f = l := by
    exact (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get l)
  rw [he', Multiset.coe_toList]

/-- The coefficient of the monomial contributed by a list of displacement pairs. -/
theorem coeff_pair_prod (h : ℕ) (r : Pairs h) (m : Monomial) :
    MvPowerSeries.coeff m (∏ i, letter (.out (toLattice (r i).1))
      (.out (toLattice (r i).2)) : Gram Lattice Lattice) =
      if pairMonomial r = m then 1 else 0 := by
  let s (i : Fin h) : Monomial := Finsupp.single
    s(Leg.out (toLattice (r i).1), Leg.out (toLattice (r i).2)) 1
  have hp (S : Finset (Fin h)) :
      (∏ i ∈ S, MvPowerSeries.monomial (s i) (1 : ℝ)) =
        MvPowerSeries.monomial (∑ i ∈ S, s i) (1 : ℝ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPowerSeries.monomial_mul_monomial,
        one_mul]
  simp only [letter, letterPoly, MvPolynomial.coe_X, MvPowerSeries.X]
  change MvPowerSeries.coeff m (∏ i, MvPowerSeries.monomial (s i) 1) = _
  rw [hp, MvPowerSeries.coeff_monomial]
  simp [pairMonomial, s, eq_comm]

end SigmaModel.ExactMatch
