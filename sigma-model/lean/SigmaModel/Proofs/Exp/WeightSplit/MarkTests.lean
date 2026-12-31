module

public import SigmaModel.Proofs.Exp.WeightSplit.ReadGeometry
public import SigmaModel.Proofs.Exp.WeightSplit.Selections

/-!
# Compulsory tests for WeightSplit (L1441–L1444, L1501–L1505)

Each assigned profile and activity test belongs to exactly one
of two disjoint selections, and the corresponding auxiliary choice agrees.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem mark_near_zero {C : Finset (StepLabel G G')} {k : Mark G G'}
    (hk : k ∈ StepOn.patternOf C) :
    X.Near (StepOn.patternOf C) 0 (markPlace X.g X.T X.T' k) := by
  refine ⟨k,hk,?_⟩
  let a := markPlace X.g X.T X.T' k
  let f (z : {z : Lattice // X.T.proj z = 0}) := euclNorm (a - a + 2 • z.val) / 2
  have hb : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨z,rfl⟩
    exact div_nonneg (ObsTorus.euclNorm_nonneg _) (by norm_num)⟩
  change (⨅ z, f z) ≤ _
  exact (ciInf_le hb ⟨0,map_zero _⟩).trans (by simp [f, euclNorm])

theorem near_mono {C : Finset (StepLabel G G')} {a : Lattice} {v w : ℝ}
    (hv : v ≤ w) (h : X.Near (StepOn.patternOf C) v a) :
    X.Near (StepOn.patternOf C) w a := by
  obtain ⟨k,hk,hd⟩ := h
  exact ⟨k,hk,hd.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))⟩

theorem near_filter_union {α : Type*} (C D : Finset (StepLabel G G'))
    (E : Finset α) (a : α → Lattice) (v : ℝ) :
    E.filter (fun x => X.Near (StepOn.patternOf (C ∪ D)) v (a x)) =
      E.filter (fun x => X.Near (StepOn.patternOf C) v (a x)) ∪
      E.filter (fun x => X.Near (StepOn.patternOf D) v (a x)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, near_union X]
  tauto

theorem near_filter_disjoint {α : Type*} (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    (E : Finset α) (a : α → Lattice) {v : ℝ} (hv : v ≤ 20) :
    Disjoint (E.filter (fun x => X.Near (StepOn.patternOf C) v (a x)))
      (E.filter (fun x => X.Near (StepOn.patternOf D) v (a x))) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact near_disjoint X hg hc hM hdisj hv hv (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem pattern_mem_iff {C D : Finset (StepLabel G G')} {k : Mark G G'}
    (h : k ∉ StepOn.patternOf D) :
    k ∈ StepOn.patternOf (C ∪ D) ↔ k ∈ StepOn.patternOf C := by
  rw [pattern_union]
  simp [h]

private theorem output_tests_one {C : Finset (StepLabel G G')}
    {V : Config G' n} (hV : X.selections.test X.T' X.u' V C) (B : Finset G') :
    (∏ f ∈ X.T'.bondsIn B,
        if Sum.inr (Sum.inr f) ∈ StepOn.patternOf C ∧ ‖X.T'.diff V f‖ ≤ X.u'
          then (0 : ℝ) else 1) = 1 := by
  apply Finset.prod_eq_one
  intro f _
  apply ite_eq_right
  rintro ⟨hm,hs⟩
  obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hm
  have houts : f ∈ l.outs := by
    cases l <;> simp_all [StepLabel.marks, StepLabel.outs]
  exact (not_lt_of_ge hs) (hV.1 f (Finset.mem_biUnion.mpr ⟨l,hl,houts⟩))

@[expose] noncomputable def activeBonds (B : Finset G') (C : Finset (StepLabel G G')) :=
  (X.edges B).filter fun e => StepLabel.fineMark e true ∈ C

private noncomputable def fineTest (B : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n) (q : Config G n) (e : EdgeOf G) : ℝ :=
  let p := X.profile q V (X.chosen (fun _ => none) q) (Sum.inl e)
  if Sum.inl e ∈ StepOn.patternOf C then
    (1 - p) * (if (e ∈ activeBonds X B C ↔ X.u < ‖X.T.diff q e‖) then 1 else 0)
  else p

private noncomputable def blockTest (C : Finset (StepLabel G G'))
    (V : Config G' n) (q : Config G n) (A : G' → Option Lattice) (Y : G') : ℝ :=
  let p := X.profile q V (X.chosen A q) (Sum.inr Y)
  (if Sum.inr (Sum.inl Y) ∈ StepOn.patternOf C then 1 - p else p) * X.choiceWeight A q Y

private theorem fineTest_same (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {e : EdgeOf G} (hnear : X.Near (StepOn.patternOf C) 14 (X.T.bondPlace e))
    (B : Finset G') (V : Config G' n) (q : Config G n) :
    fineTest X B (C ∪ D) V q e = fineTest X B C V q e := by
  have hm : Sum.inl e ∉ StepOn.patternOf D := by
    intro hm
    have hn : X.Near (StepOn.patternOf D) 0 (X.T.bondPlace e) :=
      mark_near_zero X (C := D) (k := Sum.inl e) hm
    exact near_disjoint X hg hc hM hdisj (t := 14) (u := 0)
      (by norm_num) (by norm_num) hnear hn
  have ha : StepLabel.fineMark e true ∉ D := fun hh =>
    hm (Finset.mem_biUnion.mpr ⟨_,hh,Finset.mem_singleton_self _⟩)
  have hm' := pattern_mem_iff (C := C) hm
  have ha' : e ∈ activeBonds X B (C ∪ D) ↔ e ∈ activeBonds X B C := by
    simp [activeBonds, ha]
  simp only [fineTest, hm', ha']

private theorem blockTest_same (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    {Y : G'} (hnear : X.Near (StepOn.patternOf C) 14 (X.g.blockPlace (X.T'.lift Y)))
    (V : Config G' n) (q : Config G n) {A A' : G' → Option Lattice}
    (hAY : A Y = A' Y) :
    blockTest X (C ∪ D) V q A Y = blockTest X C V q A' Y := by
  have hm : Sum.inr (Sum.inl Y) ∉ StepOn.patternOf D := by
    intro hm
    have hn : X.Near (StepOn.patternOf D) 0 (X.g.blockPlace (X.T'.lift Y)) :=
      mark_near_zero X (C := D) (k := Sum.inr (Sum.inl Y)) hm
    exact near_disjoint X hg hc hM hdisj (t := 14) (u := 0)
      (by norm_num) (by norm_num) hnear hn
  have hm' := pattern_mem_iff (C := C) hm
  simp only [blockTest, hm', StepOn.profile, Sum.elim_inr, StepOn.choiceWeight,
    StepOn.chosen, hAY]

theorem markTests_split (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) {C D : Finset (StepLabel G G')}
    (hdisj : Disjoint (supportUnion X.supp C) (supportUnion X.supp D))
    (B : Finset G') (V : Config G' n) (q : Config G n)
    (hC : X.selections.test X.T' X.u' V C) (hD : X.selections.test X.T' X.u' V D)
    (A AC AD : G' → Option Lattice)
    (hAC : ∀ Y ∈ B, X.Near (StepOn.patternOf C) 14 (X.g.blockPlace (X.T'.lift Y)) →
      A Y = AC Y)
    (hAD : ∀ Y ∈ B, X.Near (StepOn.patternOf D) 14 (X.g.blockPlace (X.T'.lift Y)) →
      A Y = AD Y) :
    X.markTests ⟨B, StepOn.patternOf (C ∪ D), V, q⟩ (activeBonds X B (C ∪ D)) A =
      X.markTests ⟨B, StepOn.patternOf C, V, q⟩ (activeBonds X B C) AC *
        X.markTests ⟨B, StepOn.patternOf D, V, q⟩ (activeBonds X B D) AD := by
  have hF :
      (∏ e ∈ (X.edges B).filter (fun e =>
          X.Near (StepOn.patternOf (C ∪ D)) 14 (X.T.bondPlace e)),
        fineTest X B (C ∪ D) V q e) =
      (∏ e ∈ (X.edges B).filter (fun e =>
          X.Near (StepOn.patternOf C) 14 (X.T.bondPlace e)),
        fineTest X B C V q e) *
      (∏ e ∈ (X.edges B).filter (fun e =>
          X.Near (StepOn.patternOf D) 14 (X.T.bondPlace e)),
        fineTest X B D V q e) := by
    rw [near_filter_union X C D (X.edges B) X.T.bondPlace]
    have hd := near_filter_disjoint X hg hc hM hdisj (X.edges B)
      X.T.bondPlace (v := 14) (by norm_num)
    let _ : DecidableEq (EdgeOf G) := Classical.decEq _
    refine (Finset.prod_union (f := fineTest X B (C ∪ D) V q) hd).trans ?_
    congr 1
    · exact Finset.prod_congr rfl fun e he =>
        fineTest_same X hg hc hM hdisj (Finset.mem_filter.mp he).2 B V q
    · refine Finset.prod_congr rfl fun e he => ?_
      rw [Finset.union_comm C D]
      exact fineTest_same X hg hc hM hdisj.symm (Finset.mem_filter.mp he).2 B V q
  let a (Y : G') := X.g.blockPlace (X.T'.lift Y)
  have hB :
      (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf (C ∪ D)) 14 (a Y)),
        blockTest X (C ∪ D) V q A Y) =
      (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf C) 14 (a Y)),
        blockTest X C V q AC Y) *
      (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf D) 14 (a Y)),
        blockTest X D V q AD Y) := by
    rw [near_filter_union X C D B a,
      Finset.prod_union (near_filter_disjoint X hg hc hM hdisj B a (v := 14) (by norm_num))]
    congr 1
    · exact Finset.prod_congr rfl fun Y hY =>
        blockTest_same X hg hc hM hdisj (Finset.mem_filter.mp hY).2 V q
          (hAC Y (Finset.mem_filter.mp hY).1 (Finset.mem_filter.mp hY).2)
    · refine Finset.prod_congr rfl fun Y hY => ?_
      rw [Finset.union_comm C D]
      exact blockTest_same X hg hc hM hdisj.symm (Finset.mem_filter.mp hY).2 V q
        (hAD Y (Finset.mem_filter.mp hY).1 (Finset.mem_filter.mp hY).2)
  unfold StepOn.markTests
  dsimp only
  rw [output_tests_one X (test_union X hC hD), output_tests_one X hC, output_tests_one X hD]
  change (∏ e ∈ (X.edges B).filter (fun e =>
      X.Near (StepOn.patternOf (C ∪ D)) 14 (X.T.bondPlace e)),
        fineTest X B (C ∪ D) V q e) *
    (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf (C ∪ D)) 14 (a Y)),
        blockTest X (C ∪ D) V q A Y) * 1 =
    ((∏ e ∈ (X.edges B).filter (fun e =>
        X.Near (StepOn.patternOf C) 14 (X.T.bondPlace e)), fineTest X B C V q e) *
      (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf C) 14 (a Y)),
        blockTest X C V q AC Y) * 1) *
    ((∏ e ∈ (X.edges B).filter (fun e =>
        X.Near (StepOn.patternOf D) 14 (X.T.bondPlace e)), fineTest X B D V q e) *
      (∏ Y ∈ B.filter (fun Y => X.Near (StepOn.patternOf D) 14 (a Y)),
        blockTest X D V q AD Y) * 1)
  rw [hF,hB]
  ring

end SigmaModel.ExpWeightSplit
