module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Mathlib.Algebra.BigOperators.Ring.Finset
import Phi44.Proofs.Foundations.GPPS.Limit.Box

/-! # Finite mixed current normalization -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

public theorem current_sources_of_weight_ne_zero {g lam : ℝ} {V : Type}
    {U : Finset V} {ghost : Bool} {K : Edge (Option V) → NNReal}
    {n : Current (Option V)} (hn : currentWeight g lam U ghost K 0 n ≠ 0) :
    HasSources U 0 n := by
  classical
  by_contra hf
  exact hn (by simp [currentWeight, hf])

public theorem current_endpoint_of_weight_ne_zero {g lam : ℝ} {V : Type}
    {U : Finset V} {ghost : Bool} {K : Edge (Option V) → NNReal}
    {n : Current (Option V)} (hn : currentWeight g lam U ghost K 0 n ≠ 0)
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

public theorem even_ports_of_weight_ne_zero {g lam : ℝ} {V : Type} [Encodable V]
    {U : Finset V} {ghost : Bool} {K : Edge (Option V) → NNReal}
    {n : Current (Option V)} (hn : currentWeight g lam U ghost K 0 n ≠ 0)
    (x : U) : Even (portList U n 0 x).length := by
  have he (e : Edge (Option V)) (he : n e ≠ 0) : ∀ z ∈ e, z.elim True (· ∈ U) := by
    intro z hz
    cases z with
    | none => exact True.intro
    | some z => exact current_endpoint_of_weight_ne_zero hn he _ hz
  rw [length_ports U n x he]
  exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (current_sources_of_weight_ne_zero hn x x.property))

public theorem sum_tanglingWeight {g lam : ℝ} {V : Type} [Encodable V]
    {U : Finset V} {K : Edge (Option V) → NNReal} {n m : Current (Option V)}
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (hn : currentWeight g lam U true K 0 n ≠ 0) (hm : currentWeight g lam U false K 0 m ≠ 0) :
    (∑' τ : LocalTanglings U n m 0 0, tanglingWeight ρ U n m 0 0 τ) = 1 := by
  classical
  obtain ⟨_, _, h⟩ := hρ
  rw [tsum_fintype]
  unfold tanglingWeight
  rw [← Fintype.prod_sum]
  have hsum (x : U) := (h _ _ (even_ports_of_weight_ne_zero hn x)
    (even_ports_of_weight_ne_zero hm x)).1
  simp only [hsum, Finset.prod_const_one]

/-- The two current normalizers are finite and positive, and the prescribed
weight of the mixed law has mass one in each finite volume. -/
public theorem mixed_law_is_probability (he : GPPSCurrentExpansion.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (r : ℕ) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    0 < currentMass g lam U true K 0 ∧ currentMass g lam U true K 0 < ⊤ ∧
    0 < currentMass g lam U false K 0 ∧ currentMass g lam U false K 0 < ⊤ ∧
    IsProbabilityMeasure (mixedLaw g lam ρ r) := by
  intro U K
  obtain ⟨_, _, hplus0, hplusTop, _, _⟩ := (he g hg lam).2.2.1 Site U true K 0
  obtain ⟨_, _, hfree0, hfreeTop, _, _⟩ := (he g hg lam).2.2.1 Site U false K 0
  refine ⟨hplus0, hplusTop, hfree0, hfreeTop, ⟨?_⟩⟩
  let wp := currentWeight g lam U true K 0
  let wf := currentWeight g lam U false K 0
  let Z := currentMass g lam U true K 0 * currentMass g lam U false K 0
  unfold mixedLaw
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  change Z⁻¹ * ∑' n, (∑' m, (∑' τ : LocalTanglings U n m 0 0,
    wp n * wf m * tanglingWeight ρ U n m 0 0 τ)) = 1
  have hsum (n m : Current (Option Site)) :
      (∑' τ : LocalTanglings U n m 0 0, wp n * wf m * tanglingWeight ρ U n m 0 0 τ) = wp n * wf m := by
    rw [ENNReal.tsum_mul_left]
    by_cases hn : wp n = 0
    · simp [hn]
    by_cases hm : wf m = 0
    · simp [hm]
    rw [sum_tanglingWeight hρ hn hm, mul_one]
  simp only [hsum, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change Z⁻¹ * Z = 1
  exact ENNReal.inv_mul_cancel (mul_ne_zero hplus0.ne' hfree0.ne')
    (ENNReal.mul_ne_top hplusTop.ne hfreeTop.ne)

public theorem current_weight_zero_of_coupling_zero {g lam : ℝ} {V : Type}
    {U : Finset V} {ghost : Bool} {K : Edge (Option V) → NNReal}
    {n : Current (Option V)} {e : Edge (Option V)} (he : n e ≠ 0) (hK : K e = 0) :
    currentWeight g lam U ghost K 0 n = 0 := by
  classical
  have hc : cutCoupling K U ghost e = 0 := by simp [cutCoupling, hK]
  have hb : bondWeight (cutCoupling K U ghost) n = 0 := by
    refine Finsupp.prod_eq_zero_iff.mpr ⟨e, Finsupp.mem_support_iff.mpr he, ?_⟩
    by_cases hd : e.IsDiag <;> simp [hd, hc, zero_pow he]
  simp [currentWeight, hb]

public theorem eventually_zero_off_lattice (e : Edge (Option Site))
    (he : ¬ ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k))) :
    ∀ᶠ r in atTop, latticeCoupling (box r) (plusBoundary r) e = 0 := by
  classical
  have hi (r : ℕ) : latticeInteriorCoupling (box r) e = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    exact ite_eq_right fun h => he ⟨x, k, h.1⟩
  have hg (r : ℕ) (h : ∀ x : Site, e = s(some x, none) →
      latticeGhostField (box r) (plusBoundary r) 0 x = 0) :
      latticeCoupling (box r) (plusBoundary r) e = 0 := by
    unfold latticeCoupling
    rw [hi, zero_add]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : e = s(some x, none)
    · simp [hx, h x hx]
    · exact ite_eq_right hx
  by_cases h : ∃ x : Site, e = s(some x, none)
  · obtain ⟨y, hy⟩ := h
    have H (k : Fin 4) : ∀ᶠ r in atTop, y + unitVec k ∈ box r ∧ y - unitVec k ∈ box r :=
      (eventually_mem_box (y + unitVec k)).and (eventually_mem_box (y - unitVec k))
    filter_upwards [eventually_all.mpr H] with r hr
    refine hg r fun x hx => ?_
    have hxy : x = y := by simpa [Sym2.eq_iff] using hx.symm.trans hy
    subst x
    simp [latticeGhostField, fun k => (hr k).1, fun k => (hr k).2]
  · exact Eventually.of_forall fun r => hg r fun x hx => (h ⟨x, hx⟩).elim

private theorem measurable_used_edge (e : Edge (Option Site)) :
    MeasurableSet {q : TangledPair Site | q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0} := by
  have hfst : Measurable (fun q : TangledPair Site => q.1.1 e) :=
    (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)
  have hsnd : Measurable (fun q : TangledPair Site => q.1.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)
  exact
    (hfst (measurableSet_singleton 0)).compl.union (hsnd (measurableSet_singleton 0)).compl

public theorem mixed_law_used_edge_zero {g lam : ℝ} {ρ : TanglingFamily} {r : ℕ}
    (e : Edge (Option Site)) (h : latticeCoupling (box r) (plusBoundary r) e = 0) :
    mixedLaw g lam ρ r {q | q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0} = 0 := by
  let S : Set (TangledPair Site) := {q | q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0}
  have hS : MeasurableSet S := measurable_used_edge e
  change mixedLaw g lam ρ r S = 0
  unfold mixedLaw
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS]
  rw [ENNReal.tsum_eq_zero.mpr ?_, mul_zero]
  intro n
  apply ENNReal.tsum_eq_zero.mpr
  intro m
  apply ENNReal.tsum_eq_zero.mpr
  intro τ
  by_cases hn : n e = 0
  · by_cases hm : m e = 0
    · have hnot : labelTanglings (box r) n m 0 0 τ ∉ S := by
        change ¬ (n e ≠ 0 ∨ m e ≠ 0)
        exact fun h => h.elim (fun h => h hn) (fun h => h hm)
      rw [Measure.dirac_apply' _ hS, Set.indicator_of_notMem hnot, mul_zero]
    · rw [current_weight_zero_of_coupling_zero hm h, mul_zero, zero_mul, zero_mul]
  · rw [current_weight_zero_of_coupling_zero hn h, zero_mul, zero_mul, zero_mul]

/-- Cylinder convergence removes ghost and non-lattice bonds from the limit. -/
public theorem mixed_limit_lattice_support {g lam : ℝ} {ρ : TanglingFamily}
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P) :
    ∀ᵐ q ∂P, HasLatticeSupport q := by
  let S (e : Edge (Option Site)) : Set (TangledPair Site) := {q | q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0}
  have hm (e : Edge (Option Site)) : MeasurableSet (S e) := measurable_used_edge e
  have hc (e : Edge (Option Site)) : IsCurrentCylinder (S e) := by
    refine ⟨{e}, ∅, fun p q h _ => ?_⟩
    have hh := h e (Finset.mem_singleton_self e)
    change p.1.1 e ≠ 0 ∨ p.1.2 e ≠ 0 ↔ q.1.1 e ≠ 0 ∨ q.1.2 e ≠ 0
    rw [hh.1, hh.2]
  have hae (e : Edge (Option Site)) : ∀ᵐ q ∂P, q ∈ S e →
      ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k)) := by
    by_cases he : ∃ (x : Site) (k : Fin 4), e = s(some x, some (x + unitVec k))
    · exact Eventually.of_forall fun _ _ => he
    · have hz : ∀ᶠ r in atTop, mixedLaw g lam ρ r (S e) = 0 :=
        (eventually_zero_off_lattice e he).mono fun _ hr => mixed_law_used_edge_zero e hr
      have ht : Tendsto (fun r => mixedLaw g lam ρ r (S e)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (hz.mono fun _ hr => hr.symm)
      have hzero := tendsto_nhds_unique (hP.2.2 (S e) (hm e) (hc e)) ht
      have hnull : ∀ᵐ q ∂P, q ∉ S e := ae_iff.mpr (by
        rw [show {a | ¬ a ∉ S e} = S e by ext; simp]; exact hzero)
      filter_upwards [hnull] with q hq hmem
      exact (hq hmem).elim
  exact ae_all_iff.mpr hae

end Phi44.Proofs.GPPSLimit
