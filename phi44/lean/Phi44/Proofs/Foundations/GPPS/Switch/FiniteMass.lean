module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Finiteness of the two tangled sums in GPPS Theorem 3.12 -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS

private theorem current_sources {g lam : ℝ} {V : Type} {U : Finset V} {ghost : Bool}
    {K : Edge (Option V) → ℝ≥0} {A : Moment V} {n : Current (Option V)}
    (hn : currentWeight g lam U ghost K A n ≠ 0) : HasSources U A n := by
  classical
  by_contra hf
  exact hn (by simp [currentWeight, hf])

private theorem current_endpoint {g lam : ℝ} {V : Type} {U : Finset V} {ghost : Bool}
    {K : Edge (Option V) → ℝ≥0} {A : Moment V} {n : Current (Option V)}
    (hn : currentWeight g lam U ghost K A n ≠ 0)
    {e : Edge (Option V)} (he : n e ≠ 0) :
    ∀ z ∈ e, z.elim (ghost = true) (· ∈ U) := by
  classical
  by_contra hf
  have hb : bondWeight (cutCoupling K U ghost) n = 0 := by
    apply Finsupp.prod_eq_zero_iff.mpr
    refine ⟨e, Finsupp.mem_support_iff.mpr he, ?_⟩
    by_cases hd : e.IsDiag
    · simp [hd]
    · simp [hd, cutCoupling, hf, zero_pow he]
  exact hn (by simp [currentWeight, hb])

private theorem length_ports {V : Type} [Encodable V]
    (U : Finset V) (n : Current (Option V)) (x : V)
    (hN : ∀ e, n e ≠ 0 → ∀ z ∈ e, z.elim True (· ∈ U)) :
    (portList U n 0 x).length = degree n (some x) := by
  classical
  let S := insert (none : Option V) (U.image some)
  let L := ((S.image Encodable.encode).sort (· ≤ ·)).filterMap
    (Encodable.decode (α := Option V))
  let f (y : Option V) : ℕ := if y = some x then 0 else n s(some x, y)
  have hL : L.Perm S.toList := by
    have hp : ((S.image Encodable.encode).sort (· ≤ ·)).Perm (S.toList.map Encodable.encode) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (S.nodup_toList.map Encodable.encode_injective)).mpr fun a => ?_
      simp only [Finset.mem_sort, Finset.mem_image, List.mem_map, Finset.mem_toList]
    simpa [L, List.filterMap_map, Function.comp_def, Encodable.encodek] using
      hp.filterMap (Encodable.decode (α := Option V))
  have hl : (portList U n 0 x).length = (L.map f).sum := by
    unfold portList
    simp only [Pi.zero_apply, List.range_zero, List.map_nil, List.append_nil, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro y _
    by_cases h : y = some x <;> simp [h, f]
  rw [hl, (hL.map f).sum_eq, Finset.sum_map_toList]
  unfold degree Finsupp.sum
  let T := n.support.filter (fun e => some x ∈ e ∧ ¬ e.IsDiag)
  have ht : (∑ e ∈ n.support, if some x ∈ e ∧ ¬ e.IsDiag then n e else 0) =
      ∑ e ∈ T, n e := (Finset.sum_filter _ _).symm
  trans ∑ e ∈ T, n e
  swap
  · rw [← ht]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : some x ∈ e ∧ ¬ e.IsDiag <;> simp only [he, ite_false]
  let S' := S.filter fun y => y ≠ some x ∧ n s(some x, y) ≠ 0
  have heq : ∑ y ∈ S, f y = ∑ y ∈ S', n s(some x, y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = some x <;> by_cases hz : n s(some x, y) = 0 <;> simp [f, hy, hz]
  rw [heq]
  refine Finset.sum_bij (fun y _ => s(some x, y)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨_, hy', hn'⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn', Sym2.mem_iff.mpr (Or.inl rfl),
      fun hd => hy' (Sym2.mk_isDiag_iff.mp hd).symm⟩
  · intro y _ z _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  · intro e he
    obtain ⟨he', hx, hd⟩ := Finset.mem_filter.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    have hz := Finsupp.mem_support_iff.mp he'
    have hy : y ∈ S := by
      have hh := hN _ hz _ (Sym2.mem_iff.mpr (Or.inr rfl))
      cases y with
      | none => exact Finset.mem_insert_self _ _
      | some y => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hh)
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, fun h => hd (Sym2.mk_isDiag_iff.mpr h.symm), hz⟩, rfl⟩


private theorem even_ports {g lam : ℝ} {V : Type} [Encodable V]
    {U U' : Finset V} (hsub : U' ⊆ U) {ghost : Bool} {K : Edge (Option V) → ℝ≥0}
    {A : Moment V} (hA : ∀ x ∈ U, x ∉ U' → A x = 0) {n : Current (Option V)}
    (hn : currentWeight g lam U' ghost K A n ≠ 0) (x : U) :
    Even (portList U n A x).length := by
  have hN (e : Edge (Option V)) (he : n e ≠ 0) : ∀ z ∈ e, z.elim True (· ∈ U) := by
    intro z hz
    cases z with
    | none => exact True.intro
    | some z => exact hsub (current_endpoint hn he _ hz)
  have hl : (portList U n A x).length = degree n (some x.val) + A x := by
    have hl := length_ports U n x hN
    unfold portList at hl ⊢
    simpa using congrArg (· + A x) hl
  rw [hl, Nat.even_iff]
  by_cases hx : x.val ∈ U'
  · have hs := current_sources hn x hx
    omega
  · have hz : degree n (some x.val) = 0 := by
      classical
      unfold degree Finsupp.sum
      refine Finset.sum_eq_zero fun e he => ?_
      refine ite_eq_right fun h => ?_
      exact hx (current_endpoint hn (Finsupp.mem_support_iff.mp he) _ h.1)
    rw [hz, hA x x.property hx]

private theorem sum_tanglingWeight {g lam : ℝ} {V : Type} [Encodable V]
    {U U' : Finset V} (hsub : U' ⊆ U) {ghost ghost' : Bool} {K : Edge (Option V) → ℝ≥0}
    {A B : Moment V} (hB : ∀ x ∉ U', B x = 0) {n m : Current (Option V)}
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (hn : currentWeight g lam U ghost K A n ≠ 0)
    (hm : currentWeight g lam U' ghost' K B m ≠ 0) :
    (∑' τ : LocalTanglings U n m A B, tanglingWeight ρ U n m A B τ) = 1 := by
  classical
  obtain ⟨_, _, h⟩ := hρ
  rw [tsum_fintype]
  unfold tanglingWeight
  rw [← Fintype.prod_sum]
  have hsum (x : U) := (h _ _ (even_ports (Finset.Subset.refl U) (fun _ hx hnx =>
      (hnx hx).elim) hn x) (even_ports hsub (fun x _ hx => hB x hx) hm x)).1
  simp only [hsum, Finset.prod_const_one]

/-- A bounded nonnegative test has finite unnormalized tangled integral. -/
public theorem tangledSum_lt_top (he : GPPSCurrentExpansion.Stmt)
    {g lam : ℝ} (hg : 0 < g) {V : Type} [Encodable V] {U U' : Finset V} (hsub : U' ⊆ U)
    {ghost ghost' : Bool} {K : Edge (Option V) → ℝ≥0} {A B : Moment V}
    (hB : ∀ x ∉ U', B x = 0) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (F : TangledPair V → ℝ≥0∞) {C : ℝ≥0} (hF : ∀ q, F q ≤ C) :
    tangledSum g lam ρ U U' ghost ghost' K A B F < ⊤ := by
  let w₁ := currentWeight g lam U ghost K A
  let w₂ := currentWeight g lam U' ghost' K B
  have hb : tangledSum g lam ρ U U' ghost ghost' K A B F ≤
      ∑' n, ∑' m, w₁ n * w₂ m * C := by
    unfold tangledSum
    apply ENNReal.tsum_le_tsum
    intro n
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases hn : w₁ n = 0
    · simp [w₁] at hn
      simp [hn, w₁]
    by_cases hm : w₂ m = 0
    · simp [w₂] at hm
      simp [hm, w₂]
    have hinner : (∑' τ : LocalTanglings U n m A B,
        tanglingWeight ρ U n m A B τ * F (labelTanglings U n m A B τ)) ≤ C := by
      calc
        _ ≤ ∑' τ : LocalTanglings U n m A B, tanglingWeight ρ U n m A B τ * C :=
          ENNReal.tsum_le_tsum (fun τ => by gcongr; exact hF _)
        _ = C := by rw [ENNReal.tsum_mul_right, sum_tanglingWeight hsub hB hρ hn hm, one_mul]
    gcongr
  have h₁ := ((he g hg lam).2.2.1 V U ghost K A).2.2.2.2.1
  have h₂ := ((he g hg lam).2.2.1 V U' ghost' K B).2.2.2.2.1
  have hsum : (∑' n, ∑' m, w₁ n * w₂ m * C) =
      currentMass g lam U ghost K A * currentMass g lam U' ghost' K B * C := by
    simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rfl
  rw [hsum] at hb
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top h₁ h₂) ENNReal.coe_lt_top)

end Phi44.Proofs.GPPS.Switch
