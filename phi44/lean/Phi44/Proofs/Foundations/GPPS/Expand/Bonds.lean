module

public import Phi44.Proofs.Foundations.GPPS.Expand.Volume
import Mathlib.Data.Sym.Sym2

/-! Unordered bonds in a finite volume, and their inclusion in the ambient current space. -/

public noncomputable section

open scoped BigOperators

namespace Phi44.Proofs.GPPSExpand

open GPPS

/-- Nondiagonal unordered bonds on the ordinary vertices and the ghost. -/
abbrev Bond (I : Type*) := {e : Sym2 (Option I) // ¬ e.IsDiag}

instance {I : Type*} [Finite I] : Fintype (Bond I) := Fintype.ofFinite _

/-- The first endpoint of a representative of the unordered pair. -/
@[expose] def left {I : Type*} (e : Bond I) : Option I := e.val.out.1

/-- The second endpoint of the same representative. -/
@[expose] def right {I : Type*} (e : Bond I) : Option I := e.val.out.2

theorem bond_mk_endpoints {I : Type*} (e : Bond I) : s(left e, right e) = e.val := Quot.out_eq _

theorem left_ne_right {I : Type*} (e : Bond I) : left e ≠ right e := by
  intro h
  exact e.property (bond_mk_endpoints e ▸ Sym2.mk_isDiag_iff.mpr h)

variable {V : Type} {U : Finset V}

theorem map_val_injective : Function.Injective (Option.map (Subtype.val : U → V)) := by
  intro x y h
  cases x with
  | none => cases y with
    | none => rfl
    | some y => cases h
  | some x => cases y with
    | none => cases h
    | some y => exact congrArg some (Subtype.ext (Option.some.inj h))

/-- View the finite unordered bonds as ambient unordered bonds. -/
@[expose] def bondEmbedding (U : Finset V) : Bond U ↪ Edge (Option V) where
  toFun e := e.val.map (Option.map Subtype.val)
  inj' := fun _ _ h => Subtype.ext (Sym2.map.injective map_val_injective h)

theorem bondEmbedding_not_diag (e : Bond U) : ¬ (bondEmbedding U e).IsDiag :=
  fun h => e.property ((Sym2.isDiag_map map_val_injective).mp h)

private theorem range_map_val (x : Option V) :
    x ∈ Set.range (Option.map (Subtype.val : U → V)) ↔ x.elim True (· ∈ U) := by
  cases x with
  | none => exact iff_true_intro ⟨none, rfl⟩
  | some x =>
    constructor
    · rintro ⟨(_ | y), hy⟩
      · cases hy
      · exact Option.some.inj hy ▸ y.property
    · intro hx
      exact ⟨some ⟨x, hx⟩, rfl⟩

theorem mem_range_bondEmbedding (e : Edge (Option V)) :
    e ∈ Set.range (bondEmbedding U) ↔ ¬ e.IsDiag ∧ ∀ z ∈ e, z.elim True (· ∈ U) := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨bondEmbedding_not_diag b, ?_⟩
    intro z hz
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hz
    exact (range_map_val _).mp ⟨x, rfl⟩
  · rcases e with ⟨⟨x, y⟩⟩
    rintro ⟨hd, hm⟩
    obtain ⟨a, ha⟩ := (range_map_val (U := U) x).mpr (hm x (Sym2.mem_mk_left _ _))
    obtain ⟨b, hb⟩ := (range_map_val (U := U) y).mpr (hm y (Sym2.mem_mk_right _ _))
    have hmap : s(a, b).map (Option.map (Subtype.val : U → V)) = s(x, y) := by
      rw [Sym2.map_mk, ha, hb]
    have hab : ¬ s(a, b).IsDiag := fun h => hd (show s(x, y).IsDiag from hmap ▸ h.map)
    exact ⟨⟨s(a, b), hab⟩, hmap⟩

/-- Extend finite bond occupations by zero on the ambient graph. -/
@[expose] def toCurrent (U : Finset V) (n : Bond U → ℕ) : Current (Option V) :=
  Finsupp.embDomain (bondEmbedding U) (Finsupp.equivFunOnFinite.symm n)

theorem toCurrent_injective (U : Finset V) : Function.Injective (toCurrent U) :=
  (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective

theorem mem_range_toCurrent (n : Current (Option V)) :
    n ∈ Set.range (toCurrent U) ↔ ↑n.support ⊆ Set.range (bondEmbedding U) := by
  constructor
  · rintro ⟨m, rfl⟩ e he
    rw [SetLike.mem_coe, toCurrent, Finsupp.support_embDomain, Finset.mem_map] at he
    obtain ⟨b, _, rfl⟩ := he
    exact ⟨b, rfl⟩
  · intro hn
    refine ⟨Finsupp.comapDomain (bondEmbedding U) n (bondEmbedding U).injective.injOn, ?_⟩
    rw [toCurrent, Finsupp.equivFunOnFinite_symm_coe, Finsupp.embDomain_comapDomain hn]

theorem toCurrent_degree [DecidableEq U] (n : Bond U → ℕ) (i : U) :
    degree (toCurrent U n) (some i.val) = endpointCount left right n i := by
  classical
  rw [degree, toCurrent, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  unfold endpointCount
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm]
  have hm : some i.val ∈ bondEmbedding U e ↔ some i = left e ∨ some i = right e := by
    change some i.val ∈ e.val.map (Option.map Subtype.val) ↔ _
    rw [← bond_mk_endpoints e]
    rw [Sym2.map_mk, Sym2.mem_iff]
    exact or_congr (map_val_injective.eq_iff (a := some i)) (map_val_injective.eq_iff (a := some i))
  simp only [bondEmbedding_not_diag, not_false_eq_true, and_true, hm]
  by_cases hl : some i = left e <;> by_cases hr : some i = right e
  · exact (left_ne_right e (hl.symm.trans hr)).elim
  · simp [hl, left_ne_right e]
  · simp [hr, (left_ne_right e).symm]
  · simp [hl, hr]

/-- Each nondiagonal unordered pair has exactly two ordered representatives. -/
theorem sum_unordered {X : Type*} [Fintype X] [DecidableEq X] (F : Sym2 X → ℝ)
    [Fintype {e : Sym2 X // ¬ e.IsDiag}] :
    (∑ e : {e : Sym2 X // ¬ e.IsDiag}, F e.val) =
      (∑ p ∈ Finset.univ.filter (fun p : X × X => p.1 ≠ p.2), F s(p.1, p.2)) / 2 := by
  classical
  let : Fintype (Sym2 X) := Fintype.ofFinite _
  let S := (Finset.univ : Finset (Sym2 X)).filter fun e => ¬ e.IsDiag
  let m := fun p : X × X => s(p.1, p.2)
  have he (e : Sym2 X) (h : e ∈ S) :
      ∑ p ∈ Finset.univ.filter (fun p => m p = e), F e = 2 * F e := by
    obtain ⟨⟨a, b⟩⟩ := e
    have h' : s(a, b) ∈ S := h
    have hab := mt Sym2.mk_isDiag_iff.mpr (Finset.mem_filter.mp h').2
    have hf : Finset.univ.filter (fun p => m p = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp [m]
    rw [hf, Finset.sum_insert (by simp [hab])]
    simp only [Finset.sum_singleton, two_mul]
  have h := Finset.sum_fiberwise_eq_sum_filter' (Finset.univ : Finset (X × X)) S m F
  have hf : Finset.univ.filter (fun p => m p ∈ S) =
      Finset.univ.filter (fun p : X × X => p.1 ≠ p.2) := by
    ext p
    simp [S, m]
  rw [hf] at h
  have h₂ : (∑ e ∈ S, 2 * F e) = ∑ p ∈ Finset.univ.filter
      (fun p : X × X => p.1 ≠ p.2), F s(p.1, p.2) :=
    (Finset.sum_congr rfl fun e he' => (he e he').symm).trans h
  rw [← h₂, ← Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (Finset.sum_subtype S (by simp [S]) F).symm

end Phi44.Proofs.GPPSExpand
