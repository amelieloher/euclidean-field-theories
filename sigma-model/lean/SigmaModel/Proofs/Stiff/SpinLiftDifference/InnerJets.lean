module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.InnerMap

/-!
# The mixed derivatives of the inner map at one field and at two fields

`SpinLiftDifference` (P2:L2643, L2684–2691). Each derivative of `(V', z) ↦ (q(V', z), V')` in a
block of directions is bounded at every label, by a weight which decays in the distance to the
coarse labels of the block, and its change between the two base fields has also the decay in the
distance to the changed set. The bounds for the jets of the predictions and frames are the input
`FrameBounds`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SigmaModel.SpinLiftDifference

open SigmaModel.Compact SigmaModel.Stiff

/-- The jet along a mapped list is the jet along the images of its entries. -/
theorem iteratedFDeriv_list_map {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (L : List α) (h : α → E)
    {M : List E} (hM : M = L.map h) :
    iteratedFDeriv ℝ M.length f x M.get =
      iteratedFDeriv ℝ L.length f x fun i => h (L.get i) := by
  subst hM
  have key : ∀ (k : ℕ) (hk : k = L.length) (e : Fin k → E),
      (∀ i, e i = h (L.get (Fin.cast hk i))) →
      iteratedFDeriv ℝ k f x e = iteratedFDeriv ℝ L.length f x fun i => h (L.get i) := by
    intro k hk e he
    subst hk
    exact congrArg _ (funext he)
  exact key _ (List.length_map h) _ fun i => by simp

/-- A product over the entries selected from a tuple. -/
@[to_additive]
theorem prod_filterMap_ofFn {α β M : Type*} [CommMonoid M] (f : α → Option β) (h : β → M)
    {n : ℕ} (e : Fin n → α) :
    (((List.ofFn e).filterMap f).map h).prod = ∏ i, ((f (e i)).map h).getD 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.prod_univ_succ, List.filterMap_cons]
    cases hf : f (e 0) with
    | none => simpa [hf] using ih fun i => e i.succ
    | some b => simp [ih fun i => e i.succ]

variable {g : Grid} {d m n : ℕ} (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb d × Amb (d+1))

/-- The directions of `conditionalJet`. -/
def mixedDir (i : Fin m) : (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
  match I i with
  | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
  | .inr Y => (Pi.single Y (v i).2, 0)

private def sumDir (i : Fin m) : (g.Y → Amb (d+1)) ⊕ EuclidCoords g.X d :=
  match I i with
  | .inl x => .inr (fineDir x (v i).1)
  | .inr Y => .inl (Pi.single Y (v i).2)

private def coarseOf (i : Fin m) : Option (g.Y × Amb (d+1)) :=
  (I i).elim (fun _ => none) fun Y => some (Y, (v i).2)

private def fineOf (i : Fin m) : Option (g.X × Amb d) :=
  (I i).elim (fun x => some (x, (v i).1)) fun _ => none

private theorem pureDir_sumDir (i : Fin m) : pureDir (sumDir I v i) = mixedDir I v i := by
  unfold sumDir mixedDir
  cases I i <;> rfl

/-- The total distance from a fine site to the coarse labels of a block. -/
noncomputable def near (e : Fin n → Fin m) (x : g.X) : ℝ :=
  ∑ i, (I (e i)).elim (fun _ => 0) fun Y => (siteDist (g.index x) Y : ℝ)

/-- The weight of a block of derivatives at a label. -/
noncomputable def blockWeight (σ : ℝ) (e : Fin n → Fin m) (a : g.X ⊕ g.Y) : ℝ := by
  classical
  exact a.elim
    (fun x => if ∀ i x', I (e i) = .inl x' → x' = x then Real.exp (-σ * near I e x) else 0)
    (fun Y => if n = 1 ∧ ∀ i, I (e i) = .inr Y then 1 else 0)

/-- The cost of the cutoff for one direction. -/
noncomputable def cost (τ : ℝ) (z : EuclidCoords g.X d) (i : Fin m) : ℝ :=
  (I i).elim (fun x => fineCost τ (euclidSite z x)) fun _ => 1

theorem one_le_cost {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords g.X d) (i : Fin m) :
    1 ≤ cost I τ z i := by
  unfold cost
  cases I i with
  | inl x => exact one_le_fineCost hτ hτ1 _
  | inr Y => exact le_rfl

theorem blockWeight_nonneg (σ : ℝ) (e : Fin n → Fin m) (a : g.X ⊕ g.Y) :
    0 ≤ blockWeight I σ e a := by
  unfold blockWeight
  cases a with
  | inl x =>
    simp only [Sum.elim_inl]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  | inr Y =>
    simp only [Sum.elim_inr]
    split
    · exact zero_le_one
    · exact le_rfl

variable (D : ConditionalData g d)

/-- Bounds through order eight for the predictions and frames at two fields. -/
structure FrameBounds (V₀ : Config g.Y (d+1)) (E₀ : Stiff.Frame d g.X)
    (V₁ : Config g.Y (d+1)) (E₁ : Stiff.Frame d g.X) (C ρ : ℝ) : Prop where
  nonneg : 0 ≤ C
  size₀ : ∀ (x : g.X) (o : Option (Fin d)) (L : List (g.Y × Amb (d+1))), (∀ a ∈ L, ‖a.2‖ ≤ 1) →
    L.length ≤ 8 →
    ‖iteratedFDeriv ℝ L.length (frameFun D V₀ E₀ x o) (fun Y => (V₀ Y : Amb (d+1)))
        (fun i => Pi.single (L.get i).1 (L.get i).2)‖ ≤
      C * Real.exp (-ρ * (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum)
  size₁ : ∀ (x : g.X) (o : Option (Fin d)) (L : List (g.Y × Amb (d+1))), (∀ a ∈ L, ‖a.2‖ ≤ 1) →
    L.length ≤ 8 →
    ‖iteratedFDeriv ℝ L.length (frameFun D V₁ E₁ x o) (fun Y => (V₁ Y : Amb (d+1)))
        (fun i => Pi.single (L.get i).1 (L.get i).2)‖ ≤
      C * Real.exp (-ρ * (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum)
  diff : ∀ (x : g.X) (o : Option (Fin d)) (L : List (g.Y × Amb (d+1))), (∀ a ∈ L, ‖a.2‖ ≤ 1) →
    L.length ≤ 8 →
    ‖iteratedFDeriv ℝ L.length (frameFun D V₁ E₁ x o) (fun Y => (V₁ Y : Amb (d+1)))
          (fun i => Pi.single (L.get i).1 (L.get i).2) -
        iteratedFDeriv ℝ L.length (frameFun D V₀ E₀ x o) (fun Y => (V₀ Y : Amb (d+1)))
          (fun i => Pi.single (L.get i).1 (L.get i).2)‖ ≤
      C * Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) +
        (L.map fun a => (siteDist (g.index x) a.1 : ℝ)).sum))

private noncomputable abbrev coarseList (e : Fin n → Fin m) : List (g.Y × Amb (d+1)) :=
  (List.ofFn e).filterMap (coarseOf I v)

private noncomputable abbrev fineList (e : Fin n → Fin m) : List (g.X × Amb d) :=
  (List.ofFn e).filterMap (fineOf I v)

/-- The factor of one term which depends on the fine coordinates. -/
private noncomputable def fineJet (e : Fin n → Fin m) (z : EuclidCoords g.X d) (x : g.X)
    (o : Option (Fin d)) : ℝ :=
  iteratedFDeriv ℝ (fineList I v e).length
    (fun w => fineFun D.trunc D.tests.τ o (readSite x w)) z
    fun j => fineDir ((fineList I v e).get j).1 ((fineList I v e).get j).2

/-- The factor of one term which depends on the coarse field. -/
private noncomputable def coarseJet (e : Fin n → Fin m) (V : Config g.Y (d+1))
    (E : Stiff.Frame d g.X) (x : g.X) (o : Option (Fin d)) : Amb (d+1) :=
  iteratedFDeriv ℝ (coarseList I v e).length (frameFun D V E x o) (fun Y => (V Y : Amb (d+1)))
    fun j => Pi.single ((coarseList I v e).get j).1 ((coarseList I v e).get j).2

private theorem spin_jet (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (e : Fin n → Fin m)
    (z : EuclidCoords g.X d) (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X)
    (hV : (fun Y => (V Y : Amb (d+1))) ∈ goodSet D V) (x : g.X) :
    iteratedFDeriv ℝ n (spinMap D V E x) (fun Y => (V Y : Amb (d+1)), z)
        (fun k => mixedDir I v (e k)) =
      ∑ o, fineJet I v D e z x o • coarseJet I v D e V E x o := by
  set p₀ : (g.Y → Amb (d+1)) × EuclidCoords g.X d := (fun Y => (V Y : Amb (d+1)), z) with hp₀
  have hsm (o : Option (Fin d)) : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : EuclidCoords g.X d => fineFun D.trunc D.tests.τ o (readSite x w)) :=
    (fineFun_smooth D.trunc hτ hτ1 o).comp (readSite x).contDiff
  have hcd (o : Option (Fin d)) : ContDiffAt ℝ n
      (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        fineFun D.trunc D.tests.τ o (readSite x q.2) • frameFun D V E x o q.1) p₀ := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        fineFun D.trunc D.tests.τ o (readSite x q.2)) p₀ :=
      ((hsm o).comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        frameFun D V E x o q.1) p₀ :=
      ((frameFun_contDiffOn D V E x o).contDiffAt ((isOpen_goodSet D V).mem_nhds hV)).comp p₀
        contDiffAt_fst
    exact (h1.smul h2).of_le (by exact_mod_cast le_top)
  have hsum : spinMap D V E x = fun q => ∑ o,
      fineFun D.trunc D.tests.τ o (readSite x q.2) • frameFun D V E x o q.1 := rfl
  rw [hsum, iteratedFDeriv_fun_sum_apply fun o _ => hcd o, _root_.sum_apply]
  refine Finset.sum_congr rfl fun o _ => ?_
  set l := List.ofFn (fun k => sumDir I v (e k)) with hl
  have hdir : List.ofFn (fun k => mixedDir I v (e k)) = l.map pureDir := by
    rw [hl, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => (pureDir_sumDir I v (e k)).symm)
  have hl' : l = (List.ofFn e).map (sumDir I v) := by
    rw [hl, List.map_ofFn]
    rfl
  have hc : l.filterMap Sum.getLeft? = (coarseList I v e).map fun a => Pi.single a.1 a.2 := by
    rw [hl', List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    simp only [Function.comp_apply, sumDir, coarseOf]
    cases I i <;> rfl
  have hf : l.filterMap Sum.getRight? = (fineList I v e).map fun a => fineDir a.1 a.2 := by
    rw [hl', List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun i _ => ?_
    simp only [Function.comp_apply, sumDir, fineOf]
    cases I i <;> rfl
  rw [iteratedFDeriv_separate (f := fun w => fineFun D.trunc D.tests.τ o (readSite x w))
    (g := frameFun D V E x o) (isOpen_goodSet D V) isOpen_univ (frameFun_contDiffOn D V E x o)
    (hsm o).contDiffOn l (p := p₀) hV (mem_univ _) (fun k => mixedDir I v (e k)) hdir]
  rw [iteratedFDeriv_list_map _ _ (fineList I v e) (fun a => fineDir a.1 a.2) hf,
    iteratedFDeriv_list_map _ _ (coarseList I v e) (fun a => Pi.single a.1 a.2) hc]
  rfl

private theorem fineList_mem (e : Fin n → Fin m) {a : g.X × Amb d} (ha : a ∈ fineList I v e) :
    ∃ i, I (e i) = .inl a.1 ∧ a.2 = (v (e i)).1 := by
  obtain ⟨j, hj, h⟩ := List.mem_filterMap.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  refine ⟨i, ?_⟩
  unfold fineOf at h
  cases hI : I (e i) with
  | inl x =>
    rw [hI] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl⟩
  | inr Y =>
    rw [hI] at h
    exact (Option.some_ne_none a h.symm).elim

private theorem coarseList_mem (e : Fin n → Fin m) {a : g.Y × Amb (d+1)}
    (ha : a ∈ coarseList I v e) : ∃ i, a.2 = (v (e i)).2 := by
  obtain ⟨j, hj, h⟩ := List.mem_filterMap.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  refine ⟨i, ?_⟩
  unfold coarseOf at h
  cases hI : I (e i) with
  | inl x =>
    rw [hI] at h
    exact (Option.some_ne_none a h.symm).elim
  | inr Y =>
    rw [hI] at h
    obtain rfl := Option.some.inj h
    rfl

private theorem coarseList_length (e : Fin n → Fin m) : (coarseList I v e).length ≤ n :=
  (List.length_filterMap_le _ _).trans_eq List.length_ofFn

private theorem fineList_length (e : Fin n → Fin m) : (fineList I v e).length ≤ n :=
  (List.length_filterMap_le _ _).trans_eq List.length_ofFn

private theorem coarseList_near (e : Fin n → Fin m) (x : g.X) :
    ((coarseList I v e).map fun a => (siteDist (g.index x) a.1 : ℝ)).sum = near I e x := by
  rw [sum_filterMap_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coarseOf
  cases I (e i) <;> rfl

private theorem fineList_cost (e : Fin n → Fin m) (τ : ℝ) (z : EuclidCoords g.X d) :
    ((fineList I v e).map fun a => fineCost τ (euclidSite z a.1)).prod =
      ∏ i, cost I τ z (e i) := by
  rw [prod_filterMap_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold fineOf cost
  cases I (e i) <;> rfl

private theorem fineJet_le {K : ℝ} (hK : 1 ≤ K)
    (hfine : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ o : Option (Fin d), ∀ y : Amb d, ∀ k ≤ 8,
      ‖iteratedFDeriv ℝ k (fineFun D.trunc τ o) y‖ ≤ K * fineCost τ y ^ k)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1) (hv : ∀ i, ‖(v i).1‖ ≤ 1) (e : Fin n → Fin m)
    (hn : n ≤ 8) (z : EuclidCoords g.X d) (x : g.X) (o : Option (Fin d)) :
    |fineJet I v D e z x o| ≤ K * ∏ i, cost I D.tests.τ z (e i) ∧
      ((¬ ∀ i x', I (e i) = .inl x' → x' = x) → fineJet I v D e z x o = 0) := by
  set L := fineList I v e with hL
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fineFun D.trunc D.tests.τ o) :=
    fineFun_smooth D.trunc hτ hτ1 o
  have he : fineJet I v D e z x o = iteratedFDeriv ℝ L.length (fineFun D.trunc D.tests.τ o)
      (euclidSite z x) (fun j => readSite x (fineDir (L.get j).1 (L.get j).2)) := by
    unfold fineJet
    change iteratedFDeriv ℝ L.length (fineFun D.trunc D.tests.τ o ∘ ⇑(readSite x)) z _ = _
    rw [(readSite x).iteratedFDeriv_comp_right hsm z
      (by exact_mod_cast le_top (a := (L.length : ℕ∞)))]
    rfl
  have hzero : (∃ a ∈ L, a.1 ≠ x) → fineJet I v D e z x o = 0 := by
    rintro ⟨a, ha, hax⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
    rw [he]
    refine ContinuousMultilinearMap.map_coord_zero _ j ?_
    rw [hj, readSite_fineDir, ite_eq_right fun h => hax h.symm]
  have hcost0 : 0 ≤ ∏ i, cost I D.tests.τ z (e i) := Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (one_le_cost I hτ hτ1 z _)
  refine ⟨?_, fun hne => hzero ?_⟩
  · by_cases hall : ∃ a ∈ L, a.1 ≠ x
    · rw [hzero hall, abs_zero]
      exact mul_nonneg (zero_le_one.trans hK) hcost0
    push Not at hall
    have hmap : (L.map fun a => fineCost D.tests.τ (euclidSite z a.1)) =
        List.replicate L.length (fineCost D.tests.τ (euclidSite z x)) := by
      rw [← List.map_const']
      exact List.map_congr_left fun a ha => by rw [hall a ha]
    have hpow : fineCost D.tests.τ (euclidSite z x) ^ L.length =
        ∏ i, cost I D.tests.τ z (e i) := by
      rw [← fineList_cost I v e, ← hL, hmap, List.prod_replicate]
    rw [he, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h1 : ∏ j, ‖readSite x (fineDir (L.get j).1 (L.get j).2)‖ ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      have hmem := List.get_mem L j
      obtain ⟨i, _, hi⟩ := fineList_mem I v e hmem
      rw [readSite_fineDir, ite_eq_left (hall _ hmem).symm, hi]
      exact hv _
    refine (mul_le_mul (hfine _ hτ hτ1 o _ _ ((fineList_length I v e).trans hn)) h1
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_).trans_eq ?_
    · exact mul_nonneg (zero_le_one.trans hK)
        (pow_nonneg (zero_le_one.trans (one_le_fineCost hτ hτ1 _)) _)
    · rw [mul_one, ← hL, hpow]
  · push Not at hne
    obtain ⟨i, x', hI, hx⟩ := hne
    refine ⟨(x', (v (e i)).1), List.mem_filterMap.mpr ⟨e i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩, hx⟩
    unfold fineOf
    rw [hI]
    rfl

/-- The derivative of the inner map in a block of directions. -/
noncomputable def blockJet (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X)
    (z : EuclidCoords g.X d) (e : Fin n → Fin m) : g.X ⊕ g.Y → Amb (d+1) :=
  iteratedFDeriv ℝ n (innerMap D V E) (fun Y => (V Y : Amb (d+1)), z)
    fun k => mixedDir I v (e k)

private theorem blockJet_apply (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (V : Config g.Y (d+1)) (E : Stiff.Frame d g.X)
    (hV : (fun Y => (V Y : Amb (d+1))) ∈ goodSet D V) (z : EuclidCoords g.X d)
    (e : Fin n → Fin m) (a : g.X ⊕ g.Y) :
    blockJet I v D V E z e a =
      iteratedFDeriv ℝ n (fun p => innerMap D V E p a) (fun Y => (V Y : Amb (d+1)), z)
        fun k => mixedDir I v (e k) := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.X ⊕ g.Y => Amb (d+1))
    a).iteratedFDeriv_comp_left (f := innerMap D V E)
    (x := (fun Y => (V Y : Amb (d+1)), z))
    (innerMap_contDiffAt D hτ hτ1 V E hV) (i := n) (by exact_mod_cast le_top (a := (n : ℕ∞)))
  exact (congrArg (fun A => A fun k => mixedDir I v (e k)) h).symm

private theorem coarse_jet_linear (e : Fin n → Fin m) (hn : 1 ≤ n) (Y : g.Y)
    (hv : ∀ i, ‖(v i).2‖ ≤ 1) :
    ∃ c : Amb (d+1), (∀ p, iteratedFDeriv ℝ n
        (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) p
        (fun k => mixedDir I v (e k)) = c) ∧
      ‖c‖ ≤ 1 ∧ ((¬ (n = 1 ∧ ∀ i, I (e i) = .inr Y)) → c = 0) := by
  set L : (g.Y → Amb (d+1)) × EuclidCoords g.X d →L[ℝ] Amb (d+1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : g.Y => Amb (d+1)) Y).comp
      (ContinuousLinearMap.fst ℝ _ _) with hL
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hf : (fderiv ℝ fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1 Y) =
      fun _ => L := by
    funext p
    exact L.fderiv
  cases k with
  | zero =>
    have hc : ∀ p, iteratedFDeriv ℝ (0+1)
        (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) p
        (fun k => mixedDir I v (e k)) = (mixedDir I v (e 0)).1 Y := by
      intro p
      change iteratedFDeriv ℝ 1 _ _ _ = _
      rw [iteratedFDeriv_one_apply, hf]
      rfl
    refine ⟨_, hc, ?_⟩
    have hval : (mixedDir I v (e 0)).1 Y =
        (I (e 0)).elim (fun _ => 0) fun Y' =>
          (Pi.single Y' (v (e 0)).2 : g.Y → Amb (d+1)) Y := by
      unfold mixedDir
      cases I (e 0) <;> rfl
    rw [hval]
    cases hI : I (e 0) with
    | inl x => exact ⟨by simp, fun _ => rfl⟩
    | inr Y' =>
      change ‖(Pi.single Y' (v (e 0)).2 : g.Y → Amb (d+1)) Y‖ ≤ 1 ∧ (_ →
        (Pi.single Y' (v (e 0)).2 : g.Y → Amb (d+1)) Y = 0)
      by_cases h : Y = Y'
      · subst h
        rw [Pi.single_eq_same]
        refine ⟨hv _, fun hne => (hne ⟨rfl, fun i => ?_⟩).elim⟩
        rw [Fin.eq_zero (i : Fin 1), hI]
      · rw [Pi.single_eq_of_ne h]
        exact ⟨by simp, fun _ => rfl⟩
  | succ k =>
    refine ⟨0, fun p => ?_, by simp, fun _ => rfl⟩
    rw [iteratedFDeriv_succ_apply_right, hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    rfl

/-- The bounds for one block of derivatives: at each field, and for the change. -/
theorem blockJet_bound {K C ρ : ℝ} (hK : 1 ≤ K)
    (hfine : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ o : Option (Fin d), ∀ y : Amb d, ∀ k ≤ 8,
      ‖iteratedFDeriv ℝ k (fineFun D.trunc τ o) y‖ ≤ K * fineCost τ y ^ k)
    (hτ : 0 < D.tests.τ) (hτ1 : D.tests.τ ≤ 1)
    (hv : ∀ i, ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2‖ ≤ 1)
    {V₀ V₁ : Config g.Y (d+1)} {E₀ E₁ : Stiff.Frame d g.X}
    (h₀ : Base D V₀ E₀) (h₁ : Base D V₁ E₁) (hF : FrameBounds D V₀ E₀ V₁ E₁ C ρ)
    (e : Fin n → Fin m) (hn : 1 ≤ n) (hn8 : n ≤ 8) (z : EuclidCoords g.X d) (a : g.X ⊕ g.Y) :
    let M := (d+1) * K * C + 1
    let b := M * (∏ i, cost I D.tests.τ z (e i)) * blockWeight I ρ e a
    ‖blockJet I v D V₀ E₀ z e a‖ ≤ b ∧ ‖blockJet I v D V₁ E₁ z e a‖ ≤ b ∧
      ‖blockJet I v D V₁ E₁ z e a - blockJet I v D V₀ E₀ z e a‖ ≤
        b * Real.exp (-ρ * changedDist V₀ V₁ (blockLabel g a)) := by
  intro M b
  have hC := hF.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hcost : 1 ≤ ∏ i, cost I D.tests.τ z (e i) := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin n => (1 : ℝ))
      (g := fun i => cost I D.tests.τ z (e i)) (fun _ _ => zero_le_one)
      fun i _ => one_le_cost I hτ hτ1 z _
    simpa using h
  have hb0 : 0 ≤ b := mul_nonneg (mul_nonneg hM0 (zero_le_one.trans hcost))
    (blockWeight_nonneg I ρ e a)
  rw [blockJet_apply I v D hτ hτ1 V₀ E₀ h₀.mem, blockJet_apply I v D hτ hτ1 V₁ E₁ h₁.mem]
  cases a with
  | inr Y =>
    obtain ⟨c, hc, hc1, hc0⟩ := coarse_jet_linear I v e hn Y fun i => (hv i).2
    change ‖iteratedFDeriv ℝ n (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) _ _‖ ≤ b ∧
      ‖iteratedFDeriv ℝ n (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) _ _‖ ≤ b ∧
      ‖iteratedFDeriv ℝ n (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) _ _ -
        iteratedFDeriv ℝ n (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d => q.1 Y) _ _‖ ≤
        b * Real.exp (-ρ * changedDist V₀ V₁ (blockLabel g (.inr Y)))
    rw [hc, hc, sub_self, norm_zero]
    have hcb : ‖c‖ ≤ b := by
      by_cases h : n = 1 ∧ ∀ i, I (e i) = .inr Y
      · have hW : blockWeight I ρ e (.inr Y) = 1 := by
          simp only [blockWeight, Sum.elim_inr, ite_eq_left h]
        refine hc1.trans ?_
        change 1 ≤ M * (∏ i, cost I D.tests.τ z (e i)) * blockWeight I ρ e (.inr Y)
        rw [hW, mul_one]
        exact one_le_mul_of_one_le_of_one_le hM hcost
      · rw [hc0 h, norm_zero]
        exact hb0
    exact ⟨hcb, hcb, mul_nonneg hb0 (Real.exp_nonneg _)⟩
  | inl x =>
    change ‖iteratedFDeriv ℝ n (spinMap D V₀ E₀ x) _ _‖ ≤ b ∧
      ‖iteratedFDeriv ℝ n (spinMap D V₁ E₁ x) _ _‖ ≤ b ∧
      ‖iteratedFDeriv ℝ n (spinMap D V₁ E₁ x) _ _ -
        iteratedFDeriv ℝ n (spinMap D V₀ E₀ x) _ _‖ ≤
        b * Real.exp (-ρ * changedDist V₀ V₁ (g.index x))
    rw [spin_jet I v D hτ hτ1 e z V₀ E₀ h₀.mem, spin_jet I v D hτ hτ1 e z V₁ E₁ h₁.mem]
    have hfj (o : Option (Fin d)) :=
      fineJet_le I v D hK hfine hτ hτ1 (fun i => (hv i).1) e hn8 z x o
    by_cases hall : ∀ i x', I (e i) = .inl x' → x' = x
    swap
    · have h0 (o : Option (Fin d)) : fineJet I v D e z x o = 0 := (hfj o).2 hall
      simp only [h0, zero_smul, Finset.sum_const_zero, sub_self, norm_zero]
      exact ⟨hb0, hb0, mul_nonneg hb0 (Real.exp_nonneg _)⟩
    set P : ℝ := ∏ i, cost I D.tests.τ z (e i) with hP
    have hP0 : 0 ≤ P := zero_le_one.trans hcost
    have hW : blockWeight I ρ e (.inl x) = Real.exp (-ρ * near I e x) := by
      simp only [blockWeight, Sum.elim_inl, ite_eq_left hall]
    have hL : ∀ a ∈ coarseList I v e, ‖a.2‖ ≤ 1 := fun a ha => by
      obtain ⟨i, hi⟩ := coarseList_mem I v e ha
      rw [hi]
      exact (hv _).2
    have hlen : (coarseList I v e).length ≤ 8 := (coarseList_length I v e).trans hn8
    have sum_le : ∀ (w : Option (Fin d) → Amb (d+1)) (E : ℝ), 0 ≤ E →
        (∀ o, ‖w o‖ ≤ C * E) → ‖∑ o, fineJet I v D e z x o • w o‖ ≤ M * P * E := by
      intro w E hE hw
      refine (norm_sum_le _ _).trans ?_
      have h1 (o : Option (Fin d)) : ‖fineJet I v D e z x o • w o‖ ≤ K * P * (C * E) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hfj o).1 (hw o) (norm_nonneg _) (mul_nonneg hK0 hP0)
      refine (Finset.sum_le_sum fun o _ => h1 o).trans ?_
      have hcard : ∑ _o : Option (Fin d), K * P * (C * E) = ((d+1) * K * C) * P * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
      rw [hcard]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hP0) hE
    have hb : b = M * P * Real.exp (-ρ * near I e x) := by
      change M * P * blockWeight I ρ e (.inl x) = _
      rw [hW]
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]
      refine sum_le _ _ (Real.exp_nonneg _) fun o => ?_
      have h := hF.size₀ x o _ hL hlen
      rwa [coarseList_near] at h
    · rw [hb]
      refine sum_le _ _ (Real.exp_nonneg _) fun o => ?_
      have h := hF.size₁ x o _ hL hlen
      rwa [coarseList_near] at h
    · rw [← Finset.sum_sub_distrib]
      simp only [← smul_sub]
      have he : b * Real.exp (-ρ * changedDist V₀ V₁ (g.index x)) =
          M * P * Real.exp (-ρ * (changedDist V₀ V₁ (g.index x) + near I e x)) := by
        rw [hb, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [he]
      refine sum_le _ _ (Real.exp_nonneg _) fun o => ?_
      have h := hF.diff x o _ hL hlen
      rwa [coarseList_near] at h

end SigmaModel.SpinLiftDifference
