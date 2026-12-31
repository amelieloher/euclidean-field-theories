module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Graph
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Splitting a microscopic current by internal block and exterior bundle -/

open Finset Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

public abbrev Axis (U : Finset V) (n : Current (Option V)) := U ⊕ n.support

public abbrev AxisEdge (N : ℕ) : Axis U n → Type
  | .inl _ => Edge (Fin N)
  | .inr e => Fiber N e.val

public abbrev Axes (N : ℕ) (U : Finset V) (n : Current (Option V)) :=
  (j : Axis U n) → AxisEdge N j →₀ ℕ

@[expose] public def inBlock (x : V) (i : Fin N) : Option (V × Fin N) := some (x, i)

private theorem inBlock_injective (x : V) : Function.Injective (inBlock (N := N) x) :=
  fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2

@[expose] public def place : (Σ j : Axis U n, AxisEdge N j) → Edge (Option (V × Fin N))
  | ⟨.inl x, e⟩ => e.map (inBlock x.val)
  | ⟨.inr _, e⟩ => e.val

@[simp] public theorem place_inl_proj (x : U) (e : Edge (Fin N)) :
    (place (n := n) ⟨.inl x, e⟩).map blockSite = s(some x.val, some x.val) := by
  induction e using Sym2.ind
  rfl

@[simp] public theorem place_inr_proj (e : n.support) (b : Fiber N e.val) :
    (place (U := U) ⟨.inr e, b⟩).map blockSite = e.val := b.property

private theorem place_injective (hn : Supported U ghost n) :
    Function.Injective (place (N := N) (U := U) (n := n)) := by
  rintro ⟨x | e, f⟩ ⟨y | e', f'⟩ h
  · have hx : x = y := by
      apply Subtype.ext
      have hh := congrArg (Sym2.map blockSite) h
      rw [place_inl_proj (n := n) x f, place_inl_proj (n := n) y f'] at hh
      exact Option.some.inj (Sym2.diag_injective hh)
    subst y
    have hf := Sym2.map.injective (inBlock_injective x.val) h
    subst f'
    rfl
  · have hh := congrArg (Sym2.map blockSite) h
    rw [place_inl_proj (n := n) x f, place_inr_proj (U := U) e' f'] at hh
    exact ((hn e'.val e'.property).1 (hh ▸ Sym2.diag_isDiag _)).elim
  · have hh := congrArg (Sym2.map blockSite) h
    rw [place_inr_proj (U := U) e f, place_inl_proj (n := n) y f'] at hh
    exact ((hn e.val e.property).1 (hh.symm ▸ Sym2.diag_isDiag _)).elim
  · have he : e = e' := by
      apply Subtype.ext
      exact f.property.symm.trans ((congrArg (Sym2.map blockSite) h).trans f'.property)
    subst e'
    have h' : f = f' := Subtype.ext h
    subst f'
    rfl

private theorem live_in_range (m : Current (Option (V × Fin N)))
    (hm : Supported (microVolume U N) ghost m) (hp : ProjectsTo m n) :
    ∀ f ∈ m.support, f ∈ Set.range (place (U := U) (n := n)) := by
  classical
  intro f hf
  by_cases hd : (f.map blockSite).IsDiag
  · induction f using Sym2.ind with
    | _ y z =>
      have hyz : blockSite y = blockSite z := hd
      cases y with
      | none =>
        have hz : z = none := by cases z <;> simp_all [blockSite]
        subst z
        exact ((hm _ hf).1 (Sym2.diag_isDiag _)).elim
      | some a =>
        cases z with
        | none => simp [blockSite] at hyz
        | some b =>
          have hab : a.1 = b.1 := Option.some.inj hyz
          have ha : a.1 ∈ U := by
            simpa [InVolume, microVolume] using (hm _ hf).2 _ (Sym2.mem_mk_left _ _)
          exact ⟨⟨.inl ⟨a.1, ha⟩, s(a.2, b.2)⟩, by
            change s(some (a.1, a.2), some (a.1, b.2)) = s(some a, some b)
            congr 2
            exact Prod.ext hab rfl⟩
  · let e := f.map blockSite
    have hne : 0 < n e := by
      rw [hp e, Finsupp.sum]
      apply lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hf))
      simpa [e, hd] using
        (Finset.single_le_sum (f := fun b => if ¬ e.IsDiag ∧ b.map blockSite = e then m b else 0)
          (fun _ _ => Nat.zero_le _) hf)
    exact ⟨⟨.inr ⟨e, Finsupp.mem_support_iff.mpr hne.ne'⟩, ⟨f, rfl⟩⟩, rfl⟩

private noncomputable def axisJoin (a : Axes N U n) :
    (Σ j : Axis U n, AxisEdge N j) →₀ ℕ :=
  Finsupp.sigmaFinsuppEquivPiFinsupp.symm a

private theorem axisJoin_apply (a : Axes N U n) (j : Axis U n) (e : AxisEdge N j) :
    axisJoin a ⟨j, e⟩ = a j e := by
  unfold axisJoin
  rw [← Finsupp.sigmaFinsuppEquivPiFinsupp_apply, Equiv.apply_symm_apply]

private theorem axisJoin_support (a : Axes N U n) :
    (axisJoin a).support = univ.sigma fun j => (a j).support := by
  classical
  ext ⟨j, e⟩
  simp [axisJoin_apply]

/-- Assemble the microscopic current from its disjoint families of bonds. -/
public noncomputable def pack (a : Axes N U n) : Current (Option (V × Fin N)) :=
  (axisJoin a).mapDomain place

private theorem pack_sum {M : Type} [AddCommMonoid M] (a : Axes N U n)
    (F : Edge (Option (V × Fin N)) → ℕ → M) (h0 : ∀ f, F f 0 = 0)
    (hadd : ∀ f i j, F f (i + j) = F f i + F f j) :
    (pack a).sum F = ∑ j : Axis U n, (a j).sum (fun e k => F (place ⟨j, e⟩) k) := by
  classical
  unfold pack
  rw [Finsupp.sum_mapDomain_index h0 hadd, Finsupp.sum, axisJoin_support, Finset.sum_sigma]
  simp only [axisJoin_apply, Finsupp.sum]

private theorem pack_prod {M : Type} [CommMonoid M] (hn : Supported U ghost n) (a : Axes N U n)
    (F : Edge (Option (V × Fin N)) → ℕ → M) :
    (pack a).prod F = ∏ j : Axis U n, (a j).prod (fun e k => F (place ⟨j, e⟩) k) := by
  classical
  unfold pack
  rw [Finsupp.prod_mapDomain_index_inj (place_injective hn), Finsupp.prod, axisJoin_support,
    Finset.prod_sigma]
  simp only [axisJoin_apply, Finsupp.prod]

private theorem pack_injective (hn : Supported U ghost n) :
    Function.Injective (pack (N := N) (U := U) (n := n)) :=
  (Finsupp.mapDomain_injective (place_injective hn)).comp
    Finsupp.sigmaFinsuppEquivPiFinsupp.symm.injective

private theorem exists_pack (m : Current (Option (V × Fin N)))
    (hm : Supported (microVolume U N) ghost m) (hp : ProjectsTo m n) :
    ∃ a : Axes N U n, pack a = m := by
  let hn := projection_supported hm hp
  let a := m.comapDomain place (place_injective hn).injOn
  refine ⟨Finsupp.sigmaFinsuppEquivPiFinsupp a, ?_⟩
  unfold pack axisJoin
  rw [Equiv.symm_apply_apply]
  exact Finsupp.mapDomain_comapDomain place (place_injective hn) m (live_in_range m hm hp)

public theorem tsum_pack (hn : Supported U ghost n)
    (F : Current (Option (V × Fin N)) → ℝ≥0∞)
    (hF : ∀ m, F m ≠ 0 → Supported (microVolume U N) ghost m ∧ ProjectsTo m n) :
    (∑' m, F m) = ∑' a : Axes N U n, F (pack a) := by
  classical
  let S := Set.range (pack (N := N) (U := U) (n := n))
  have hf : ∀ m, F m = S.indicator F m := by
    intro m
    by_cases hm : F m = 0
    · simp [Set.indicator, hm]
    · have hmem : m ∈ S := exists_pack m (hF m hm).1 (hF m hm).2
      exact (Set.indicator_of_mem hmem F).symm
  rw [tsum_congr hf, ← _root_.tsum_subtype]
  exact ((Equiv.ofInjective pack (pack_injective hn)).tsum_eq (fun m => F m.val)).symm

public theorem pack_projects (hn : Supported U ghost n) (a : Axes N U n) :
    ProjectsTo (pack a) n ↔ ∀ e : n.support, (a (.inr e)).sum (fun _ k => k) = n e.val := by
  classical
  have hs (e : Edge (Option V)) :
      (pack a).sum (fun f k => if ¬ e.IsDiag ∧ f.map blockSite = e then k else 0) =
        if he : e ∈ n.support then (a (.inr ⟨e, he⟩)).sum (fun _ k => k) else 0 := by
    rw [pack_sum _ _ (by simp) (by intro; split <;> simp)]
    rw [Fintype.sum_sum_type]
    have hz : (∑ x : U, (a (.inl x)).sum
        (fun f k => if ¬ e.IsDiag ∧ (place ⟨.inl x, f⟩).map blockSite = e then k else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun f _ => ?_
      dsimp only
      rw [place_inl_proj (n := n) x f]
      exact ite_eq_right fun h => h.1 (h.2 ▸ Sym2.diag_isDiag _)
    rw [hz, zero_add]
    let F (f : n.support) := (a (.inr f)).sum
      (fun b k => if ¬ e.IsDiag ∧ (place (U := U) ⟨.inr f, b⟩).map blockSite = e then k else 0)
    have hzero (f : n.support) (hne : f.val ≠ e) : F f = 0 := by
      unfold F Finsupp.sum
      apply Finset.sum_eq_zero
      intro b _
      dsimp only
      rw [place_inr_proj (U := U) f b]
      exact ite_eq_right fun h => hne h.2
    change (∑ f, F f) = _
    by_cases he : e ∈ n.support
    · have hnd := (hn e he).1
      rw [dite_eq_left he, Finset.sum_eq_single (⟨e, he⟩ : n.support)]
      · unfold F Finsupp.sum
        apply Finset.sum_congr rfl
        intro b _
        dsimp only
        rw [place_inr_proj (U := U) ⟨e, he⟩ b]
        simp [hnd]
      · exact fun f _ hf => hzero f (fun h => hf (Subtype.ext h))
      · simp
    · rw [dite_eq_right he]
      exact Finset.sum_eq_zero fun f _ => hzero f (fun h => he (h ▸ f.property))
  unfold ProjectsTo
  simp only [hs]
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · simpa only [dite_eq_left e.property] using (h e.val).symm
  · by_cases he : e ∈ n.support
    · simpa only [dite_eq_left he] using (h ⟨e, he⟩).symm
    · rw [dite_eq_right he, Finsupp.notMem_support_iff.mp he]

/-- The number of exterior endpoints assigned to one microscopic vertex. -/
@[expose] public noncomputable def extDegree (b : (e : n.support) → Fiber N e.val →₀ ℕ)
    (x : V) (i : Fin N) : ℕ := by
  classical
  exact ∑ e : n.support, (b e).sum fun f k => if inBlock x i ∈ f.val then k else 0

private theorem extDegree_outside (hn : Supported U ghost n)
    (b : (e : n.support) → Fiber N e.val →₀ ℕ) {x : V} (hx : x ∉ U) (i : Fin N) :
    extDegree b x i = 0 := by
  classical
  unfold extDegree Finsupp.sum
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro f _
  apply ite_eq_right
  intro hf
  apply hx
  have he : some x ∈ e.val := by
    rw [← f.property]
    exact Sym2.mem_map.mpr ⟨inBlock x i, hf, rfl⟩
  exact (hn e.val e.property).2 _ he

private theorem ext_pack (hn : Supported U ghost n) (a : Axes N U n) (x : V) (i : Fin N) : by
  classical
  exact (pack a).sum (fun f k => if inBlock x i ∈ f ∧ ¬ (f.map blockSite).IsDiag then k else 0) =
      extDegree (fun e => a (.inr e)) x i := by
  classical
  rw [pack_sum _ _ (by simp) (by intro; split <;> simp), Fintype.sum_sum_type]
  have h₀ : (∑ y : U, (a (.inl y)).sum (fun f k => if inBlock x i ∈ place ⟨.inl y, f⟩ ∧
      ¬ ((place ⟨.inl y, f⟩).map blockSite).IsDiag then k else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun f _ => ?_
    dsimp only
    rw [place_inl_proj (n := n) y f]
    simp
  rw [h₀, zero_add]
  unfold extDegree
  apply Finset.sum_congr rfl
  intro e _
  apply Finsupp.sum_congr
  intro f _
  rw [place_inr_proj (U := U) e f]
  simp [place, (hn e.val e.property).1]

private theorem inside_degree (b : Current (Fin N)) (x y : V) (i : Fin N) : by
  classical
  exact b.sum (fun f k => if inBlock x i ∈ f.map (inBlock y) ∧
        ¬ (f.map (inBlock y)).IsDiag then k else 0) =
      if y = x then degree b i else 0 := by
  classical
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl]
    unfold degree
    apply Finsupp.sum_congr
    intro f _
    simp [Sym2.isDiag_map (inBlock_injective x), (inBlock_injective x).eq_iff]
  · rw [ite_eq_right h]
    unfold Finsupp.sum
    refine Finset.sum_eq_zero fun f _ => ?_
    apply ite_eq_right
    intro hf
    obtain ⟨j, _, hj⟩ := Sym2.mem_map.mp hf.1
    exact h (congrArg Prod.fst (Option.some.inj hj))

private theorem sum_inside (a : Axes N U n) (x : V) (i : Fin N) : by
  classical
  exact (∑ y : U, (a (.inl y)).sum (fun f k => if inBlock x i ∈ place ⟨.inl y, f⟩ ∧
      ¬ (place ⟨.inl y, f⟩).IsDiag then k else 0)) =
    if hx : x ∈ U then degree (a (.inl ⟨x, hx⟩)) i else 0 := by
  classical
  have hh (y : U) : (a (.inl y)).sum (fun f k => if inBlock x i ∈ place ⟨.inl y, f⟩ ∧
      ¬ (place ⟨.inl y, f⟩).IsDiag then k else 0) =
      if y.val = x then degree (a (.inl y)) i else 0 := inside_degree (a (.inl y)) x y.val i
  simp_rw [hh]
  by_cases hx : x ∈ U
  · rw [dite_eq_left hx, sum_eq_single (⟨x, hx⟩ : U)]
    · simp
    · intro y _ hy
      exact ite_eq_right fun h => hy (Subtype.ext h)
    · simp
  · rw [dite_eq_right hx]
    apply sum_eq_zero
    intro y _
    apply ite_eq_right
    intro h
    exact hx (h ▸ y.property)

private theorem sum_outside (hn : Supported U ghost n) (a : Axes N U n)
    (x : V) (i : Fin N) : by
  classical
  exact (∑ e : n.support, (a (.inr e)).sum (fun f k => if inBlock x i ∈ place ⟨.inr e, f⟩ ∧
      ¬ (place ⟨.inr e, f⟩).IsDiag then k else 0)) =
    extDegree (fun e => a (.inr e)) x i := by
  classical
  unfold extDegree
  apply Finset.sum_congr rfl
  intro e _
  apply Finsupp.sum_congr
  intro f _
  have hn' : ¬ (place (U := U) ⟨.inr e, f⟩).IsDiag := fiber_nondiag (hn e.val e.property).1 f
  simp only [hn', not_false_eq_true, and_true]
  rfl

private theorem degree_pack (hn : Supported U ghost n) (a : Axes N U n) (x : V) (i : Fin N) : by
  classical
  exact degree (pack a) (inBlock x i) =
      (if hx : x ∈ U then degree (a (.inl ⟨x, hx⟩)) i else 0) +
        extDegree (fun e => a (.inr e)) x i := by
  classical
  let F (e : Edge (Option (V × Fin N))) (k : ℕ) :=
    if inBlock x i ∈ e ∧ ¬ e.IsDiag then k else 0
  have hz (e : Edge (Option (V × Fin N))) : F e 0 = 0 := by simp [F]
  have ha (e : Edge (Option (V × Fin N))) (k l : ℕ) : F e (k + l) = F e k + F e l := by
    unfold F
    split <;> simp
  have hdeg : degree (pack a) (inBlock x i) = (pack a).sum F := by
    unfold degree
    congr 1
    funext e k
    by_cases h : inBlock x i ∈ e ∧ ¬ e.IsDiag <;> simp [F, h]
  rw [hdeg, pack_sum a F hz ha, Fintype.sum_sum_type]
  have h₁ := sum_inside a x i
  have h₂ := sum_outside hn a x i
  exact congrArg₂ (· + ·) h₁ h₂

private theorem internal_sources_iff (d k : ℕ) (p : Prop) [Decidable p] :
    (Odd (d + k) ↔ p) ↔ (Odd d ↔ Odd ((if p then 1 else 0) + k)) := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false, Nat.odd_iff, iff_true, iff_false] <;> omega

/-- At fixed exterior current the internal source sets are obtained by
toggling the marked sites with the exterior endpoint parities. -/
@[expose] public noncomputable def internalMarks (A : Moment V)
    (b : (e : n.support) → Fiber N e.val →₀ ℕ) (x : V) : Finset (Fin N) := by
  classical
  exact univ.filter fun i => Odd ((if i.val < A x then 1 else 0) + extDegree b x i)

@[expose] public def ExtGood (A : Moment V)
    (b : (e : n.support) → Fiber N e.val →₀ ℕ) (U : Finset V) : Prop :=
  ∀ (x : U) (i : Fin N), extDegree b x.val i ≤ 1 ∧ (i.val < A x.val → extDegree b x.val i = 0)

public theorem pack_source (hn : Supported U ghost n) (a : Axes N U n) (A : Moment V) :
    IsLiftSource U A (pack a) ↔
      ∀ x : U, IsingSources (internalMarks A (fun e => a (.inr e)) x.val) (a (.inl x)) := by
  classical
  constructor
  · intro h x i
    have ht := h x.val i
    change (Odd (degree (pack a) (inBlock x.val i)) ↔ x.val ∈ U ∧ i.val < A x.val) at ht
    rw [degree_pack hn, dite_eq_left x.property] at ht
    simp only [x.property, true_and] at ht
    simpa [internalMarks] using (internal_sources_iff _ _ _).mp ht
  · intro h x i
    change Odd (degree (pack a) (inBlock x i)) ↔ _
    rw [degree_pack hn]
    by_cases hx : x ∈ U
    · rw [dite_eq_left hx, and_iff_right hx]
      apply (internal_sources_iff _ _ _).mpr
      simpa [internalMarks] using h ⟨x, hx⟩ i
    · simp [hx, extDegree_outside hn _ hx]

public theorem pack_good (hn : Supported U ghost n) (a : Axes N U n) (A : Moment V)
    (hs : IsLiftSource U A (pack a)) :
    IsGoodLift (pack a) ↔ ExtGood A (fun e => a (.inr e)) U := by
  classical
  unfold IsGoodLift ExtGood
  change (∀ x i, (pack a).sum (fun f k => if inBlock x i ∈ f ∧
      ¬ (f.map blockSite).IsDiag then k else 0) ≤ 1 ∧
      (Odd (degree (pack a) (inBlock x i)) → (pack a).sum (fun f k =>
        if inBlock x i ∈ f ∧ ¬ (f.map blockSite).IsDiag then k else 0) = 0)) ↔ _
  have hsi (x : V) (i : Fin N) : Odd (degree (pack a) (inBlock x i)) ↔
      x ∈ U ∧ i.val < A x := hs x i
  simp only [ext_pack hn, hsi]
  constructor
  · intro h x i
    simpa [x.property] using h x.val i
  · intro h x i
    by_cases hx : x ∈ U
    · simpa [hx] using h ⟨x, hx⟩ i
    · simp [extDegree_outside hn _ hx]

/-- Exterior edge intensity, with one power of the spin scale for each
ordinary endpoint. -/
@[expose] public noncomputable def extIntensity (g : ℝ) (N : ℕ)
    (K : Edge (Option V) → ℝ≥0) (e : Edge (Option V)) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (spinScale g N) ^ (if none ∈ e then 1 else 2) * K e

private theorem cut_eq {W : Type} (K : Edge (Option W) → ℝ≥0) (U' : Finset W)
    (b : Bool) (e : Edge (Option W)) (h : ∀ z ∈ e, z.elim (b = true) (· ∈ U')) :
    cutCoupling K U' b e = K e := by
  unfold cutCoupling
  exact ite_eq_left h

/-- Bond factors on the split current, before imposing parity at the sites. -/
public theorem pack_weight (hn : Supported U ghost n) (a : Axes N U n)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) :
    bondWeight (cutCoupling (microCoupling g lam N K) (microVolume U N) ghost) (pack a) =
      (∏ x : U, bondWeight (blockCoupling g lam N) (a (.inl x))) *
      ∏ e : n.support, (a (.inr e)).prod
        (fun _ k => extIntensity g N K e.val ^ k / (k.factorial : ℝ≥0∞)) := by
  classical
  unfold bondWeight
  rw [pack_prod hn, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro x _
    apply Finsupp.prod_congr
    intro f _
    have hv : ∀ a ∈ place (n := n) ⟨.inl x, f⟩, a.elim (ghost = true) (· ∈ microVolume U N) := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Sym2.mem_map.mp hy
      simp [microVolume, inBlock]
    have hd : (place (n := n) ⟨.inl x, f⟩).IsDiag ↔ f.IsDiag :=
      Sym2.isDiag_map (inBlock_injective x.val)
    have hp := place_inl_proj (n := n) x f
    by_cases hf : f.IsDiag
    · simp [hf, hd.mpr hf]
    · rw [cut_eq _ _ _ _ hv]
      simp [microCoupling, hf, hd.not.mpr hf, hp, blockCoupling]
  · apply Finset.prod_congr rfl
    intro e _
    apply Finsupp.prod_congr
    intro f _
    have hn' := (hn e.val e.property).1
    have hfd := fiber_nondiag hn' f
    have hv : ∀ a ∈ f.val, a.elim (ghost = true) (· ∈ microVolume U N) := by
      intro y hy
      have hy' : blockSite y ∈ e.val :=
        f.property ▸ (Sym2.mem_map.mpr ⟨y, hy, rfl⟩)
      have hh := (hn e.val e.property).2 _ hy'
      cases y with
      | none => exact hh
      | some z => simpa [InVolume, microVolume, blockSite] using hh
    have hv' : ∀ z ∈ place (U := U) ⟨.inr e, f⟩, z.elim (ghost = true) (· ∈ microVolume U N) := hv
    rw [cut_eq _ _ _ _ hv']
    by_cases hnone : none ∈ e.val <;>
      simp [place, microCoupling, hfd, f.property, hn', extIntensity, hnone, ENNReal.ofNNReal_toNNReal]

end Phi44.Proofs.GPPS.Lifts
