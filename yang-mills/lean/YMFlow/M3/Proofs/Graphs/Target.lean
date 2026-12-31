module

public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Torus.Torus10
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Torus.Torus15
public import YMFlow.Lib.Graphs.RAA1
public import YMFlow.Lib.Critical.RY4

/-!
# x.graphs, stage 1: the targets of the orthogonal and of the tree gauge

`GaugeTarget.IsRepOn` of `ptTarget` and `treeTarget` on `ℤ⁴` and on the tori whose side is a multiple of `b`, and the
clauses of `IsGaugeCond` on the projection of the target labels (`tproj`) for `orthoGauge` and `treeGauge`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow
open scoped Classical

variable {N : ℕ}

/-! ## Targets with the adjoint action at one point -/

private theorem tsum_rep {S : Type} (comp : S × LieIdx N → Prop)
    (hc : ∀ s α β, comp (s, α) → comp (s, β)) (M M' : S → LieEnd N) (τ τ'' : S × LieIdx N)
    (hτ : comp τ) :
    Summable (fun τ' : {τ' : S × LieIdx N // comp τ'} =>
      |(if τ.1 = τ'.1.1 then M τ.1 τ.2 τ'.1.2 else 0) *
        (if τ'.1.1 = τ''.1 then M' τ'.1.1 τ'.1.2 τ''.2 else 0)|) ∧
    ∑' τ' : {τ' : S × LieIdx N // comp τ'},
      (if τ.1 = τ'.1.1 then M τ.1 τ.2 τ'.1.2 else 0) *
        (if τ'.1.1 = τ''.1 then M' τ'.1.1 τ'.1.2 τ''.2 else 0) =
      if τ.1 = τ''.1 then (M τ.1 * M' τ.1) τ.2 τ''.2 else 0 := by
  let e : LieIdx N ↪ {τ' : S × LieIdx N // comp τ'} :=
    ⟨fun β => ⟨(τ.1, β), hc τ.1 τ.2 β hτ⟩, fun a b h => by
      simpa using congrArg (fun z : {τ' : S × LieIdx N // comp τ'} => z.1.2) h⟩
  have hz : ∀ τ' ∉ Finset.univ.map e, (if τ.1 = τ'.1.1 then M τ.1 τ.2 τ'.1.2 else 0) *
      (if τ'.1.1 = τ''.1 then M' τ'.1.1 τ'.1.2 τ''.2 else 0) = 0 := by
    intro τ' hτ'
    have hne : τ.1 ≠ τ'.1.1 := by
      intro h
      apply hτ'
      refine Finset.mem_map.2 ⟨τ'.1.2, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      simp [e, h]
    simp [hne]
  refine ⟨summable_of_ne_finset_zero (s := Finset.univ.map e) fun τ' h => by rw [hz τ' h, abs_zero], ?_⟩
  rw [tsum_eq_sum hz, Finset.sum_map]
  by_cases h : τ.1 = τ''.1
  · simp [e, h, Matrix.mul_apply]
  · simp [e, h]

/-- `IsRepOn` for a target whose labels are a site and a colour index, on which a gauge transformation acts by
`Ad(g(gp s))` at the site, with the translations acting on the sites. -/
theorem isRepOn_of {R S : Type} [CommRing R] (coarse inCell : Pt R → Prop)
    (tg : GaugeTarget R N (S × LieIdx N)) (gp : S → Pt R) (sh : Pt R → S → S)
    (hrep : ∀ g τ τ', tg.rep g τ τ' = if τ.1 = τ'.1 then adSUMat (g (gp τ.1)) τ.2 τ'.2 else 0)
    (hc : ∀ s α β, tg.comp (s, α) → tg.comp (s, β))
    (hsh : ∀ v τ, tg.shift v τ = (sh v τ.1, τ.2)) (hsh0 : ∀ s, sh 0 s = s)
    (hshadd : ∀ v w, coarse v → coarse w → ∀ s, sh (v + w) s = sh v (sh w s))
    (hshinj : ∀ v s s', sh v s = sh v s' → s = s')
    (hgp : ∀ v, coarse v → ∀ s, gp (sh v s) = gp s + v)
    (hsite : ∀ v, coarse v → ∀ τ, tg.site (tg.shift v τ) = tg.site τ + v)
    (hcsh : ∀ v, coarse v → ∀ τ, tg.comp (tg.shift v τ) ↔ tg.comp τ)
    (hfin : Finite {τ // tg.comp τ ∧ inCell (tg.site τ)})
    (hcard : Nat.card {τ // tg.comp τ ∧ inCell (tg.site τ)} =
      Nat.card {φ : Pt R × LieIdx N // inCell φ.1 ∧ ¬ coarse φ.1}) :
    tg.IsRepOn coarse inCell := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hsite, hcsh, hfin, hcard⟩
  · intro τ τ' _ _
    rw [hrep]
    by_cases h : τ.1 = τ'.1
    · simp only [h, if_true, Pi.one_apply, YMFlow.Lib.SUChart.adSUMat_one, Matrix.one_apply]
      by_cases h2 : τ.2 = τ'.2
      · simp [h2, Prod.ext_iff, h]
      · simp [h2, Prod.ext_iff, h]
    · simp [h, Prod.ext_iff]
  · intro g g' τ τ'' hτ _
    simp only [hrep]
    obtain ⟨h1, h2⟩ := tsum_rep tg.comp hc (fun s => adSUMat (g (gp s))) (fun s => adSUMat (g' (gp s))) τ τ'' hτ
    refine ⟨h1, ?_⟩
    rw [h2, Pi.mul_apply, YMFlow.Lib.SUChart.adSUMat_mul]
  · intro g τ τ' h
    rw [hrep] at h
    have he : τ.1 = τ'.1 := by
      by_contra hne
      exact h (if_neg hne)
    constructor
    · intro hτ
      have := hc τ.1 τ.2 τ'.2 hτ
      rwa [he] at this
    · intro hτ'
      have := hc τ'.1 τ'.2 τ.2 hτ'
      rwa [← he] at this
  · intro τ
    rw [hsh, hsh0]
  · intro v w hv hw τ
    rw [hsh, hsh, hsh, hshadd v w hv hw]
  · intro v hv g τ τ'
    rw [hrep, hrep, hsh, hsh]
    by_cases h : τ.1 = τ'.1
    · simp only [h, if_true, hgp v hv]
    · have h' : sh v τ.1 ≠ sh v τ'.1 := fun h'' => h (hshinj v _ _ h'')
      simp only [h, h', if_false]

/-! ## Coarse points and residues -/

theorem inCoarseZ_add {b : ℕ} {x v : Pt ℤ} (hv : InCoarseZ b v) : InCoarseZ b (x + v) ↔ InCoarseZ b x := by
  unfold InCoarseZ
  refine forall_congr' fun i => ?_
  rw [Pi.add_apply]
  exact dvd_add_left (hv i)

theorem inCoarseT_add {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) {x v : Pt (Torus L)} (hv : InCoarseT b v) :
    InCoarseT b (x + v) ↔ InCoarseT b x := by
  rw [← YMFlow.Lib.Torus.proj_liftPt x, ← YMFlow.Lib.Torus.proj_liftPt v, ← Lib.Misc.proj_add, YMFlow.Lib.Critical.inCoarseT_proj hb,
    YMFlow.Lib.Critical.inCoarseT_proj hb, inCoarseZ_add hv]

/-! ## The tree: every internal point is the target of one link of the tree -/

theorem tree_cell {b : ℕ} {x : Pt ℤ} {i : Dir} (h : inTree b (x, i)) : InCellB b x ↔ InCellB b (x + unit i) := by
  have h2 : x i % (b : ℤ) + 1 < b := h.1
  unfold InCellB
  refine forall_congr' fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Pi.add_apply, unit, Pi.single_eq_same]
    constructor
    · rintro ⟨h0, h1⟩
      rw [Int.emod_eq_of_lt h0 h1] at h2
      omega
    · rintro ⟨h0, h1⟩
      refine ⟨?_, by omega⟩
      by_contra hneg
      have : x k = -1 := by omega
      rw [this] at h2
      have hb : (0 : ℤ) < b := by omega
      have : (-1 : ℤ) % b = b - 1 := by
        rw [show (-1 : ℤ) = (b - 1) + b * (-1) by ring, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · simp [unit, hk]

/-! ## The counts -/

theorem tree_count {R : Type} [CommRing R] {coarse inCell : Pt R → Prop} {tree : Link R → Prop}
    (h1 : ∀ x i, tree (x, i) → ¬ coarse (x + unit i)) (h2 : ∀ x i, tree (x, i) → (inCell x ↔ inCell (x + unit i)))
    (h3 : ∀ y, ¬ coarse y → ∃! i, tree (y - unit i, i)) (hfin : Finite {x // inCell x}) :
    Finite {τ : Link R × LieIdx N // tree τ.1 ∧ inCell τ.1.1} ∧
    Nat.card {τ : Link R × LieIdx N // tree τ.1 ∧ inCell τ.1.1} =
      Nat.card {φ : Pt R × LieIdx N // inCell φ.1 ∧ ¬ coarse φ.1} := by
  constructor
  · refine Finite.of_injective (fun τ : {τ : Link R × LieIdx N // tree τ.1 ∧ inCell τ.1.1} =>
      ((⟨τ.1.1.1, τ.2.2⟩ : {x // inCell x}), τ.1.1.2, τ.1.2)) ?_
    rintro ⟨⟨⟨x, i⟩, α⟩, h⟩ ⟨⟨⟨x', i'⟩, α'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he ⊢
    exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩
  · refine Nat.card_eq_of_bijective (fun τ => ⟨(τ.1.1.1 + unit τ.1.1.2, τ.1.2),
      (h2 _ _ τ.2.1).1 τ.2.2, h1 _ _ τ.2.1⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, i⟩, α⟩, h⟩ ⟨⟨⟨x', i'⟩, α'⟩, h'⟩ he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at he ⊢
      obtain ⟨he, hα⟩ := he
      have hi : i = i' := by
        refine (h3 _ (h1 _ _ h.1)).unique ?_ ?_
        · simpa using h.1
        · rw [he]; simpa using h'.1
      subst hi
      exact ⟨⟨add_right_cancel he, rfl⟩, hα⟩
    · rintro ⟨⟨y, α⟩, hy1, hy2⟩
      obtain ⟨i, hi, -⟩ := h3 y hy2
      refine ⟨⟨((y - unit i, i), α), hi, (h2 _ _ hi).2 (by simpa using hy1)⟩, ?_⟩
      simp

theorem finite_cellZ (b : ℕ) : Finite {x : Pt ℤ // InCellB b x} := by
  refine Finite.of_injective (fun x : {x : Pt ℤ // InCellB b x} => fun i =>
    (⟨x.1 i, Finset.mem_Ico.2 (x.2 i)⟩ : {a // a ∈ Finset.Ico (0 : ℤ) b})) ?_
  intro x y h
  apply Subtype.ext
  funext i
  simpa using congrFun h i

theorem finite_torus {L : ℕ+} (p : Pt (Torus L) → Prop) : Finite {x // p x} := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  infer_instance

/-! ## `IsRepOn` -/

theorem pt_isRepOn {R : Type} [CommRing R] (coarse inCell : Pt R → Prop)
    (hc : ∀ v, coarse v → ∀ x, coarse (x + v) ↔ coarse x) (hfin : Finite {x // inCell x}) :
    (ptTarget (N := N) coarse id).IsRepOn coarse inCell := by
  refine isRepOn_of coarse inCell _ id (fun v s => s + v) (fun _ _ _ => by simp only [ptTarget]; congr) (fun _ _ _ h => h) (fun _ _ => rfl)
    (fun s => add_zero s) (fun v w _ _ s => by rw [add_comm v w, add_assoc]) (fun v s s' h => add_right_cancel h)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun v hv τ => not_congr (hc v hv τ.1)) ?_ ?_
  · refine Finite.of_injective (fun τ : {τ : Pt R × LieIdx N // ¬ coarse τ.1 ∧ inCell τ.1} =>
      ((⟨τ.1.1, τ.2.2⟩ : {x // inCell x}), τ.1.2)) ?_
    rintro ⟨⟨x, α⟩, h⟩ ⟨⟨x', α'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he ⊢
    exact he
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun τ => and_comm)

theorem tree_isRepOn {R : Type} [CommRing R] (coarse inCell : Pt R → Prop) (tree : Link R → Prop)
    (ht : ∀ v, coarse v → ∀ x i, tree (x + v, i) ↔ tree (x, i))
    (h1 : ∀ x i, tree (x, i) → ¬ coarse (x + unit i)) (h2 : ∀ x i, tree (x, i) → (inCell x ↔ inCell (x + unit i)))
    (h3 : ∀ y, ¬ coarse y → ∃! i, tree (y - unit i, i)) (hfin : Finite {x // inCell x}) :
    (treeTarget (N := N) tree).IsRepOn coarse inCell := by
  obtain ⟨hf, hcard⟩ := tree_count (N := N) h1 h2 h3 hfin
  exact isRepOn_of coarse inCell _ Prod.fst (fun v s => (s.1 + v, s.2)) (fun _ _ _ => by simp only [treeTarget]; congr) (fun _ _ _ h => h)
    (fun _ _ => rfl) (fun s => by simp) (fun v w _ _ s => by simp [add_comm v w, add_assoc])
    (fun v s s' h => by
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun v hv τ => ht v hv τ.1.1 τ.1.2) hf hcard

/-! ## The tree on a torus -/

theorem inTreeT_proj {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : Pt ℤ) (i : Dir) :
    inTreeT b ((proj L x, i) : Link (Torus L)) ↔ inTree b (x, i) :=
  (YMFlow.Lib.Torus.inTree_iff_inTreeT hb (x, i)).symm

theorem treeT_tgt {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : Pt (Torus L)) (i : Dir) (h : inTreeT b (x, i)) :
    ¬ InCoarseT b (x + unit i) := by
  rw [← YMFlow.Lib.Torus.proj_liftPt x] at h ⊢
  rw [← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_add, YMFlow.Lib.Critical.inCoarseT_proj hb]
  exact tree_tgt_not_coarse ((inTreeT_proj hb _ _).1 h)

theorem treeT_parent {b : ℕ} (hb0 : 0 < b) {L : ℕ+} (hb : b ∣ (L : ℕ)) (y : Pt (Torus L)) (hy : ¬ InCoarseT b y) :
    ∃! i, inTreeT b (y - unit i, i) := by
  have h := tree_parent hb0 (y := liftPt y) hy
  have key : ∀ i, inTreeT b ((y - unit i, i) : Link (Torus L)) ↔ inTree b (liftPt y - unit i, i) := by
    intro i
    rw [← inTreeT_proj hb]
    have : proj L (liftPt y - unit i) = y - unit i := by
      rw [eq_sub_iff_add_eq, ← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_add, sub_add_cancel, YMFlow.Lib.Torus.proj_liftPt]
    rw [this]
  simpa only [key] using h

theorem treeT_cell {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (x : Pt (Torus L)) (i : Dir) (h : inTreeT b (x, i)) :
    InCellB b (liftPt x) ↔ InCellB b (liftPt (x + unit i)) := by
  have hL : (0 : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast L.pos
  have ht : inTree b (liftPt x, i) := h
  have hlt : ∀ k, 0 ≤ liftPt x k ∧ liftPt x k < (L : ℕ) := by
    intro k
    have : liftPt x = fun α => liftPt x α % ((L : ℕ) : ℤ) := by
      conv_lhs => rw [← YMFlow.Lib.Torus.proj_liftPt x, YMFlow.Lib.Torus.liftPt_proj]
    rw [this]
    exact ⟨Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL⟩
  have hlift : liftPt (x + unit i) = liftPt x + unit i := by
    conv_lhs => rw [← YMFlow.Lib.Torus.proj_liftPt x, ← YMFlow.Lib.Misc.proj_unit, ← Lib.Misc.proj_add, YMFlow.Lib.Torus.liftPt_proj]
    funext k
    refine Int.emod_eq_of_lt ?_ ?_
    · have := (hlt k).1
      by_cases hk : k = i
      · subst hk; simp [unit]; omega
      · simpa [unit, hk] using this
    · by_cases hk : k = i
      · subst hk
        simp only [Pi.add_apply, unit, Pi.single_eq_same]
        have h2 : liftPt x k % (b : ℤ) + 1 < b := ht.1
        obtain ⟨c, hc⟩ := hb
        by_contra hge
        have h3 : liftPt x k = (b - 1) + b * ((c : ℤ) - 1) := by
          have h4 := (hlt k).2
          have h5 : ((L : ℕ) : ℤ) = b * c := by exact_mod_cast hc
          rw [h5] at h4 hge
          have : liftPt x k = b * c - 1 := by omega
          rw [this]; ring
        rw [h3, Int.add_mul_emod_self_left] at h2
        have hbp : (0 : ℤ) < b := by
          rcases Nat.eq_zero_or_pos b with h0 | h0
          · rw [h0] at hc; simp at hc
          · exact_mod_cast h0
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
        omega
      · simpa [unit, hk] using (hlt k).2
  rw [hlift]
  exact tree_cell ht

/-! ## The four targets and the projections of the labels -/

theorem ortho_repZ (b : ℕ) : (ptTarget (N := N) (InCoarseZ b) id).IsRepOn (InCoarseZ b) (InCellB b) :=
  pt_isRepOn _ _ (fun _ hv _ => inCoarseZ_add hv) (finite_cellZ b)

theorem ortho_repT {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) :
    (ptTarget (N := N) (InCoarseT b (L := L)) id).IsRepOn (InCoarseT b (L := L)) (fun x => InCellB b (liftPt x)) :=
  pt_isRepOn _ _ (fun _ hv _ => inCoarseT_add hb hv) (finite_torus _)

theorem tree_repZ {b : ℕ} (hb0 : 0 < b) : (treeTarget (N := N) (inTree b)).IsRepOn (InCoarseZ b) (InCellB b) :=
  tree_isRepOn _ _ _ (fun v hv x i => YMFlow.Lib.Torus.inTree_add_dvd b (x, i) v hv)
    (fun _ _ h => tree_tgt_not_coarse h) (fun _ _ h => tree_cell h) (fun _ h => tree_parent hb0 h) (finite_cellZ b)

theorem tree_repT {b : ℕ} (hb0 : 0 < b) {L : ℕ+} (hb : b ∣ (L : ℕ)) :
    (treeTarget (N := N) (inTreeT b (L := L))).IsRepOn (InCoarseT b (L := L)) (fun x => InCellB b (liftPt x)) := by
  refine tree_isRepOn _ _ _ (fun v hv x i => ?_) (treeT_tgt hb) (treeT_cell hb) (treeT_parent hb0 hb) (finite_torus _)
  rw [← YMFlow.Lib.Torus.proj_liftPt x, ← YMFlow.Lib.Torus.proj_liftPt v, ← Lib.Misc.proj_add, inTreeT_proj hb,
    inTreeT_proj hb]
  exact YMFlow.Lib.Torus.inTree_add_dvd b (liftPt x, i) (liftPt v) hv

theorem proj_eq_iff {L : ℕ+} (x y : Pt ℤ) : proj L x = proj L y ↔ ∃ v : Pt ℤ, (∀ k, ((L : ℕ) : ℤ) ∣ v k) ∧ y = x + v := by
  constructor
  · intro h
    refine ⟨y - x, fun k => ?_, by simp⟩
    have := congrFun h k
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  · rintro ⟨v, hv, rfl⟩
    funext k
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by simpa using hv k)

end YMFlow.M3.Proofs.Graphs
