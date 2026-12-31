module

public import SigmaModel.Statements.Exp.Local
import SigmaModel.Proofs.Bg.Polymer.Gas.ConnectedSelections
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# SelectionTests (L1471-L1477, L1485-L1486, L1501-L1505, L1752)

The layer around each placement supplies internal bonds, including projected loops.
Shared sites put each conflicting pair and each fine-bond assignment in a single component.
-/

public section

open Classical
open scoped BigOperators

namespace SigmaModel

open Bg.Polymer

namespace SelectionTests

private theorem planeBall_mem_iff {c z : Lattice} {r : ℝ} :
    z ∈ planeBall c r ↔ euclNorm (z - c) ≤ r := by
  rw [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ?_⟩
  have hb (i : Fin 2) : c i - (⌈r⌉₊ : ℤ) ≤ z i ∧ z i ≤ c i + (⌈r⌉₊ : ℤ) := by
    have hi := (ObsTorus.coord_abs_le (z - c) i).trans (hz.trans (Nat.le_ceil r))
    change |((z i - c i : ℤ) : ℝ)| ≤ (⌈r⌉₊ : ℝ) at hi
    have hi' : |z i - c i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi'
    constructor <;> omega
  exact ⟨⟨fun i => (hb i).1, fun i => (hb i).2⟩, hz⟩

private theorem norm_le_of_coord_abs_le {z w : Lattice}
    (h : ∀ i, |z i| ≤ |w i|) : euclNorm z ≤ euclNorm w := by
  have hsq (i : Fin 2) : (z i : ℝ) ^ 2 ≤ (w i : ℝ) ^ 2 := by
    exact_mod_cast sq_le_sq.mpr (h i)
  exact Real.sqrt_le_sqrt (add_le_add (hsq 0) (hsq 1))

private theorem norm_move_toward {c z : Lattice} {i : Fin 2} {d : ℤ}
    (hd : |z i + d - c i| ≤ |z i - c i|) :
    euclNorm (z + Pi.single i d - c) ≤ euclNorm (z - c) := by
  apply norm_le_of_coord_abs_le
  intro j
  by_cases hj : j = i
  · subst j
    simpa [Pi.single_apply] using hd
  · simp [hj]

private theorem planeBall_internal_bond {c z : Lattice} {r : ℝ}
    (hr : 1 ≤ r) (hz : z ∈ planeBall c r) :
    ∃ w i, w ∈ planeBall c r ∧ w + unitStep i ∈ planeBall c r ∧
      (z = w ∨ z = w + unitStep i) := by
  by_cases hzc : z = c
  · subst z
    refine ⟨c, 0, hz, planeBall_mem_iff.mpr ?_, Or.inl rfl⟩
    rw [add_sub_cancel_left]
    exact (show euclNorm (unitStep 0) = 1 by
      norm_num [euclNorm, unitStep, Pi.single_apply]).le.trans hr
  · have hex : ∃ i, z i ≠ c i := by
      by_contra! h
      exact hzc (funext h)
    obtain ⟨i, hi⟩ := hex
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨z, i, hz, planeBall_mem_iff.mpr ?_, Or.inl rfl⟩
      apply le_trans (norm_move_toward (i := i) (d := 1) ?_) (planeBall_mem_iff.mp hz)
      rw [abs_of_nonpos (by omega : z i + 1 - c i ≤ 0),
        abs_of_nonpos (by omega : z i - c i ≤ 0)]
      omega
    · let w := z + Pi.single i (-1 : ℤ)
      have he : w + unitStep i = z := by
        funext j
        change z j + (Pi.single i (-1 : ℤ) : Lattice) j + unitStep i j = z j
        by_cases hj : j = i <;> simp [unitStep, hj]
      refine ⟨w, i, planeBall_mem_iff.mpr ?_, he.symm ▸ hz, Or.inr he.symm⟩
      apply le_trans (norm_move_toward (i := i) (d := -1) ?_) (planeBall_mem_iff.mp hz)
      rw [abs_of_nonneg (by omega : 0 ≤ z i + -1 - c i),
        abs_of_nonneg (by omega : 0 ≤ z i - c i)]
      omega

private theorem mem_bondsIn {G : Type} [AddCommGroup G] {T : Periods G}
    {P : Finset G} {e : EdgeOf G} : e ∈ T.bondsIn P ↔ e.1 ∈ P ∧ T.tip e ∈ P := by
  simp [Periods.bondsIn]

private theorem wide_radius_ge_one (g : StepGrid) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ t * M / g.side + 3 := by
  have h : 0 ≤ t * M / g.side := by positivity
  linarith

private theorem place_subset_wide {G : Type} [AddCommGroup G] (g : StepGrid)
    (T : Periods G) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (P : Finset G) :
    P ⊆ wide g T M t P := by
  intro Y hY
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr ⟨T.lift Y, ?_, T.proj_lift Y⟩⟩
  apply planeBall_mem_iff.mpr
  rw [sub_self]
  exact (by simp [euclNorm] : euclNorm 0 ≤ 1).trans (wide_radius_ge_one g M ht)

private theorem sites_bondsIn_wide {G : Type} [AddCommGroup G] (g : StepGrid)
    (T : Periods G) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (P : Finset G) :
    T.sites (T.bondsIn (wide g T M t P)) = wide g T M t P := by
  ext x
  rw [Periods.sites]
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_bondsIn.mp he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_bondsIn.mp he).2
  · intro hx
    obtain ⟨Y, hY, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, i, hw, hv, he⟩ := planeBall_internal_bond (wide_radius_ge_one g M ht) hz
    let e : EdgeOf G := (T.proj w, i)
    have htip : T.tip e = T.proj (w + unitStep i) := by simp [e, Periods.tip, Periods.step]
    have hb : e ∈ T.bondsIn (wide g T M t P) := by
      refine mem_bondsIn.mpr ⟨Finset.mem_biUnion.mpr ⟨Y, hY, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      · rw [htip]
        exact Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr ⟨_, hv, rfl⟩⟩
    rcases he with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, hb, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, hb, htip⟩)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G')

private theorem place_subset_supp (l : StepLabel G G') : X.place l ⊆ X.supp l := by
  apply place_subset_wide
  split <;> norm_num

private theorem place_nonempty (l : StepLabel G G') : (X.place l).Nonempty := by
  cases l with
  | old P J =>
    by_cases h : P = ∅
    · simp [StepOn.place, h]
    · simpa only [StepOn.place, ite_eq_right h, blocksOf] using
        (Finset.nonempty_iff_ne_empty.mpr h).image (X.T.blockOf X.g X.T')
  | prof a => cases a <;> simp [StepOn.place]
  | fineMark | blockMark | outMark | chart | term => simp [StepOn.place]

private theorem supp_nonempty (l : StepLabel G G') : (X.supp l).Nonempty :=
  (place_nonempty X l).mono (place_subset_supp X l)

private theorem sites_supp (l : StepLabel G G') :
    X.T'.sites (X.T'.bondsIn (X.supp l)) = X.supp l := by
  apply sites_bondsIn_wide
  split <;> norm_num

private theorem outs_subset (l : StepLabel G G') : l.outs ⊆ X.T'.bondsIn (X.supp l) := by
  cases l with
  | outMark f =>
    apply Finset.singleton_subset_iff.mpr
    exact mem_bondsIn.mpr ⟨place_subset_supp X _ (by simp [StepOn.place]),
      place_subset_supp X _ (by simp [StepOn.place])⟩
  | fineMark | blockMark | old | prof | chart | term => simp [StepLabel.outs]

private theorem anchor_mem_place (l : StepLabel G G') (o : G') :
    X.anchor l o ≠ 0 → o ∈ X.place l := by
  contrapose!
  intro h
  cases l with
  | old P J => simp [StepOn.anchor, h]
  | prof a =>
    cases a <;> simp_all [StepOn.place, StepOn.anchor, endWeight, eq_comm]
  | fineMark | blockMark | outMark | chart | term =>
    simp_all [StepOn.place, StepOn.anchor, endWeight, coarseEndWeight, eq_comm]

private theorem anchor_nonneg (l : StepLabel G G') (o : G') : 0 ≤ X.anchor l o := by
  have point_nonneg (y : G') : (0 : ℝ) ≤ if y = o then 1 else 0 := by
    split <;> norm_num
  have pair_nonneg (y z : G') :
      0 ≤ ((if y = o then (1 : ℝ) else 0) + (if z = o then 1 else 0)) / 2 :=
    div_nonneg (add_nonneg (point_nonneg y) (point_nonneg z)) (by norm_num)
  cases l with
  | old P J =>
    rw [StepOn.anchor]
    split <;> positivity
  | prof a =>
    cases a with
    | inl e => exact pair_nonneg _ _
    | inr y => exact point_nonneg y
  | fineMark | outMark => exact pair_nonneg _ _
  | blockMark | chart | term => exact point_nonneg _

private theorem sum_point_weight {A : Type*} {P : Finset A} {y : A} (hy : y ∈ P) :
    (∑ o ∈ P, if y = o then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq, ite_eq_left hy]

private theorem sum_pair_weight {A : Type*} {P : Finset A} {y z : A} (hy : y ∈ P) (hz : z ∈ P) :
    (∑ o ∈ P, ((if y = o then (1 : ℝ) else 0) + (if z = o then 1 else 0)) / 2) = 1 := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_point_weight hy, sum_point_weight hz]
  norm_num

private theorem anchor_sum_place (l : StepLabel G G') : ∑ o ∈ X.place l, X.anchor l o = 1 := by
  cases l with
  | old P J =>
    have h := Finset.card_pos.mpr (place_nonempty X (.old P J))
    have hcard : (0 : ℝ) < (X.place (.old P J)).card := by exact_mod_cast h
    simp only [StepOn.anchor]
    rw [Finset.sum_congr rfl (fun o ho => ite_eq_left ho), Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  | prof a =>
    cases a with
    | inl e => exact sum_pair_weight (by simp [StepOn.place]) (by simp [StepOn.place])
    | inr y => exact sum_point_weight (by simp [StepOn.place])
  | fineMark | outMark =>
    exact sum_pair_weight (by simp [StepOn.place]) (by simp [StepOn.place])
  | blockMark | chart | term => exact sum_point_weight (by simp [StepOn.place])

private theorem anchor_sum (l : StepLabel G G') : ∑ o ∈ X.supp l, X.anchor l o = 1 := by
  rw [← Finset.sum_subset (place_subset_supp X l)]
  · exact anchor_sum_place X l
  · exact fun o _ ho => not_ne_iff.mp (mt (anchor_mem_place X l o) ho)

private theorem fine_base_mem_supp (e : EdgeOf G) (b : Bool) :
    X.T.blockOf X.g X.T' e.1 ∈ X.supp (.fineMark e b) :=
  place_subset_supp X _ (by simp [StepOn.place])

private theorem old_block_mem_supp {P : Finset G} {J : Finset (EdgeOf G)} {x : G} (hx : x ∈ P) :
    X.T.blockOf X.g X.T' x ∈ X.supp (.old P J) := by
  apply place_subset_supp
  have hP : P ≠ ∅ := (show P.Nonempty from ⟨x, hx⟩).ne_empty
  simpa only [StepOn.place, ite_eq_right hP, blocksOf] using
    Finset.mem_image_of_mem (X.T.blockOf X.g X.T') hx

private theorem assignment_overlap {P : Finset G} {J : Finset (EdgeOf G)} {e : EdgeOf G}
    (hP : X.T.sites J ⊆ P) (he : e ∈ J) :
    ¬ Disjoint (X.supp (.fineMark e true)) (X.supp (.old P J)) := by
  have hb : e.1 ∈ X.T.sites J :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)
  exact Finset.not_disjoint_iff.mpr
    ⟨_, fine_base_mem_supp X e true, old_block_mem_supp X (hP hb)⟩

private theorem valid_in_component {D : Finset (StepLabel G G')} (h : X.ValidSel D)
    (a : StepLabel G G') : X.ValidSel (component X.supp D a) := by
  have sub := Gas.component_subset (supp := X.supp) (D := D) a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e ⟨ht, hf⟩
    exact h.declared e ⟨sub ht, sub hf⟩
  · exact fun P J hJ => h.old P J (sub hJ)
  · exact fun P J P' J' hJ hJ' hne => h.disjoint P J P' J' (sub hJ) (sub hJ') hne
  · intro e
    constructor
    · intro he
      obtain ⟨P, J, hJ, heJ⟩ := (h.assigned e).mp (sub he)
      have hover := assignment_overlap X (h.old P J hJ).2 heJ
      exact ⟨P, J, Gas.component_closed he hJ hover, heJ⟩
    · rintro ⟨P, J, hJ, heJ⟩
      have he := (h.assigned e).mpr ⟨P, J, sub hJ, heJ⟩
      have hover := assignment_overlap X (h.old P J (sub hJ)).2 heJ
      exact Gas.component_closed hJ he (fun hd => hover hd.symm)
  · exact fun κ o P r r' hr hr' => h.power κ o P r r' (sub hr) (sub hr')

private theorem valid_of_components {D : Finset (StepLabel G G')}
    (h : ∀ C ∈ components X.supp D, X.ValidSel C) : X.ValidSel D := by
  have hv {a : StepLabel G G'} (ha : a ∈ D) : X.ValidSel (component X.supp D a) :=
    h _ (Gas.mem_components.mpr ⟨a, ha, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e ⟨ht, hf⟩
    have htC := Gas.self_mem_component (supp := X.supp) ht
    have hover := Finset.not_disjoint_iff.mpr
      ⟨_, fine_base_mem_supp X e true, fine_base_mem_supp X e false⟩
    exact (hv ht).declared e ⟨htC, Gas.component_closed htC hf hover⟩
  · exact fun P J hJ => (hv hJ).old P J (Gas.self_mem_component hJ)
  · intro P J P' J' hJ hJ' hne
    by_contra hdisj
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hdisj
    have hJC := Gas.self_mem_component (supp := X.supp) hJ
    have hover := Finset.not_disjoint_iff.mpr
      ⟨_, old_block_mem_supp X (J := J) hx, old_block_mem_supp X (J := J') hx'⟩
    exact hdisj ((hv hJ).disjoint P J P' J' hJC (Gas.component_closed hJC hJ' hover) hne)
  · intro e
    constructor
    · intro he
      obtain ⟨P, J, hJ, heJ⟩ := ((hv he).assigned e).mp (Gas.self_mem_component he)
      exact ⟨P, J, Gas.component_subset _ hJ, heJ⟩
    · rintro ⟨P, J, hJ, heJ⟩
      have he := ((hv hJ).assigned e).mpr ⟨P, J, Gas.self_mem_component hJ, heJ⟩
      exact Gas.component_subset _ he
  · intro κ o P r r' hr hr'
    have hrC := Gas.self_mem_component (supp := X.supp) hr
    have hover : ¬ Disjoint (X.supp (.term κ o P r)) (X.supp (.term κ o P r')) :=
      Finset.not_disjoint_iff.mpr ⟨o, place_subset_supp X _ (by simp [StepOn.place]),
        place_subset_supp X _ (by simp [StepOn.place])⟩
    exact (hv hr).power κ o P r r' hrC (Gas.component_closed hrC hr' hover)

private theorem valid_iff_components (D : Finset (StepLabel G G')) :
    X.ValidSel D ↔ ∀ C ∈ components X.supp D, X.ValidSel C := by
  refine ⟨?_, valid_of_components X⟩
  intro h C hC
  obtain ⟨a, _, rfl⟩ := Gas.mem_components.mp hC
  exact valid_in_component X h a

end SelectionTests

theorem SelectionTests.proof : SelectionTests.Stmt := by
  intro 𝕜 _ n G G' _ _ X
  exact ⟨SelectionTests.supp_nonempty X, SelectionTests.sites_supp X, SelectionTests.outs_subset X,
    fun l o h => SelectionTests.place_subset_supp X l (SelectionTests.anchor_mem_place X l o h),
    SelectionTests.anchor_nonneg X, SelectionTests.anchor_sum X,
    SelectionTests.valid_iff_components X⟩

end SigmaModel
