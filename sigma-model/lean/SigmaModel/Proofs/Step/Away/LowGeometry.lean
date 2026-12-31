module

public import SigmaModel.Statements.Step.Low
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load

/-! The geometry of low-order connected tuples in LowAway (L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical Bg.Polymer ObsLoads

private theorem two_member_overlap {I G : Type} (supp : I → Finset G)
    {C : Finset I} (hc : connected supp C) (hcard : C.card ≤ 2)
    {a b : I} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) :
    ¬ Disjoint (supp a) (supp b) := by
  have hsubset : ({a,b} : Finset I) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq : C = {a,b} :=
    (Finset.eq_of_subset_of_card_le hsubset (by simpa [hne] using hcard)).symm
  subst C
  intro hd
  let x : ({a,b} : Finset I) := ⟨a, by simp⟩
  let y : ({a,b} : Finset I) := ⟨b, by simp⟩
  have hr := hc.preconnected x y
  have hbot : (overlapGraph supp).induce (↑({a,b} : Finset I) : Set I) = ⊥ := by
    apply SimpleGraph.ext
    funext u v
    apply propext
    simp only [SimpleGraph.induce_adj, overlapGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.bot_adj, iff_false]
    intro h
    have hu : (u : I) = a ∨ (u : I) = b := by simpa using u.property
    have hv : (v : I) = a ∨ (v : I) = b := by simpa using v.property
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact h.1 (hu.trans hv.symm)
    · simpa [hu,hv,hd,disjoint_comm.mp hd] using h.2
    · simpa [hu,hv,hd,disjoint_comm.mp hd] using h.2
    · exact h.1 (hu.trans hv.symm)
  rw [hbot, SimpleGraph.reachable_bot] at hr
  exact hne (congrArg Subtype.val hr)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
    (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ)

omit [AddCommGroup G] in
private theorem card_order (horder : ∀ l, 2 ≤ S.order l) (C : Finset Λ) :
    2 * C.card ≤ ∑ l ∈ C, S.order l := by
  calc
    _ = ∑ l ∈ C, (2 : ℕ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun l _ => horder l

omit [AddCommGroup G] in
private theorem low_count {c : Tuple (Finset Λ)} (horder : ∀ l, 2 ≤ S.order l)
    (hlow : S.tupleOrder c < 6) (hb : ∀ i, S.IsBase (c.2 i)) :
    c.1 + 1 ≤ 2 ∧ (∑ i, (c.2 i).card) ≤ 2 := by
  have hc (i : Fin (c.1+1)) : 1 ≤ (c.2 i).card := by
    obtain ⟨⟨l,hl⟩⟩ := (hb i).1.nonempty
    exact Finset.card_pos.mpr ⟨l,hl⟩
  have ho : 2 * (∑ i, (c.2 i).card) ≤ S.tupleOrder c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => card_order S horder (c.2 i)
  have hsize : c.1 + 1 ≤ ∑ i, (c.2 i).card := by
    calc
      _ = ∑ _ : Fin (c.1+1), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hc i
  omega

omit [AddCommGroup G] in
private theorem tuple_pair_overlap {c : Tuple (Finset Λ)}
    (horder : ∀ l, 2 ≤ S.order l) (hlow : S.tupleOrder c < 6)
    (hb : ∀ i, S.IsBase (c.2 i)) (hconn : (tupleGraph S.support c).Connected)
    {i j : Fin (c.1+1)} {a b : Λ} (ha : a ∈ c.2 i) (hd : b ∈ c.2 j)
    (hn : a ≠ b) : ¬ Disjoint (S.supp a) (S.supp b) := by
  obtain ⟨hj,hcard⟩ := low_count S horder hlow hb
  by_cases he : i = j
  · subst j
    exact two_member_overlap S.supp (hb i).1
      ((Finset.single_le_sum (fun k _ => Nat.zero_le (c.2 k).card)
        (Finset.mem_univ i)).trans hcard) ha hd hn
  obtain ⟨k,f⟩ := c
  change k+1 ≤ 2 at hj
  change Fin (k+1) at i j
  have hk : k = 1 := by
    have hk₀ : k ≠ 0 := by
      intro h
      subst k
      apply he
      apply Fin.ext
      have hi := i.isLt
      have hj' := j.isLt
      change i.val < 1 at hi
      change j.val < 1 at hj'
      omega
    omega
  subst k
  have hsum : (f 0).card + (f 1).card ≤ 2 := by simpa [Fin.sum_univ_two] using hcard
  have h0 (i : Fin 2) : 1 ≤ (f i).card := by
    obtain ⟨⟨l,hl⟩⟩ := (hb i).1.nonempty
    exact Finset.card_pos.mpr ⟨l,hl⟩
  have hsingle (i : Fin 2) : (f i).card = 1 := by
    have h := h0 0
    have h' := h0 1
    exact Fin.cases (show (f 0).card = 1 by omega)
      (fun j => by have hj : j = 0 := Fin.eq_zero _; subst j; exact show (f 1).card = 1 by omega) i
  have hfa : f i = {a} :=
    (Finset.eq_of_subset_of_card_le (by simpa using ha) (by simp [hsingle])).symm
  have hfb : f j = {b} :=
    (Finset.eq_of_subset_of_card_le (by simpa using hd) (by simp [hsingle])).symm
  intro hdisj
  have hr := hconn.preconnected i j
  have hbot : tupleGraph S.support ⟨1,f⟩ = ⊥ := by
    ext x y
    have hx : x = i ∨ x = j := by
      fin_cases x <;> fin_cases i <;> fin_cases j <;> simp_all
    have hy : y = i ∨ y = j := by
      fin_cases y <;> fin_cases i <;> fin_cases j <;> simp_all
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [tupleGraph, overlapGraph, SimpleGraph.fromRel_adj,
        hfa,hfb,he,Ne.symm he,Selections.support,supportUnion,hdisj,disjoint_comm.mp hdisj]
  rw [hbot, SimpleGraph.reachable_bot] at hr
  exact he hr

private theorem anchor_mem_tuple (hl : S.IsLocal T u) (c : Tuple (Finset Λ)) (o : G)
    (ha : S.tupleAnchor c o ≠ 0) : ∃ i l, l ∈ c.2 i ∧ o ∈ S.supp l := by
  by_contra! h
  apply ha
  unfold Selections.tupleAnchor
  rw [Finset.sum_eq_zero]
  · simp
  · intro i _
    exact Finset.sum_eq_zero fun l hl' => by
      by_contra hne
      exact h i l hl' (hl.anchor_mem l o hne)

/-- A nonzero low-order tuple using supports of diameter at most half the radius
lies in the origin's ball. This includes a repetition in the ordered pair. -/
theorem low_key_inside (hl : S.IsLocal T u) (M : ℕ) (horder : ∀ l, 2 ≤ S.order l)
    (c : Tuple (Finset Λ)) (o : G) (hlow : S.tupleOrder c < 6)
    (hb : ∀ i, S.IsBase (c.2 i)) (hconn : (tupleGraph S.support c).Connected)
    (ha : S.tupleAnchor c o ≠ 0)
    (hdiam : ∀ i l, l ∈ c.2 i → ∀ x ∈ S.supp l, ∀ y ∈ S.supp l,
      (T.graphDist x y : ℝ) ≤ (M : ℝ)/2) :
    S.tupleSupp c ⊆ T.ball M o ∧ S.tupleGraphOf T c ⊆ T.bondsIn (T.ball M o) := by
  obtain ⟨i,a,hai,hao⟩ := anchor_mem_tuple S T u hl c o ha
  have hsub : S.tupleSupp c ⊆ T.ball M o := by
    intro y hy
    obtain ⟨j,_,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b,hbj,hyb⟩ := Finset.mem_biUnion.mp hy
    apply ResidualWalks.projected_ball_mem T
    by_cases hab : a = b
    · subst b
      exact (hdiam i a hai o hao y hyb).trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
    · have hov := tuple_pair_overlap S horder hlow hb hconn hai hbj hab
      obtain ⟨z,hza,hzb⟩ := Finset.not_disjoint_iff.mp hov
      have ht := graphDist_triangle T o z y
      have ht' : (T.graphDist o y : ℝ) ≤ T.graphDist o z + T.graphDist z y := by
        exact_mod_cast ht
      linarith [hdiam i a hai o hao z hza,hdiam j b hbj z hzb y hyb]
  refine ⟨hsub,?_⟩
  intro e he
  obtain ⟨j,_,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨b,hbj,heb⟩ := Finset.mem_biUnion.mp he
  have he' : e.1 ∈ S.supp b ∧ T.tip e ∈ S.supp b := by
    simpa [Periods.bondsIn] using heb
  have hs : S.supp b ⊆ S.tupleSupp c := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,hbj,hx⟩⟩
  simpa [Periods.bondsIn] using And.intro (hsub (hs he'.1)) (hsub (hs he'.2))

end SigmaModel.Away
