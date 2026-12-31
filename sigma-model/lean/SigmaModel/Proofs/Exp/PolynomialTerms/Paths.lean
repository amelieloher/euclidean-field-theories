module
public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Bg.Polymer.Count.Tour

/-! Polynomial paths: L1642–L1646. The two coordinate paths form the boundary
of the displacement rectangle, and the union of all these boundaries contains the anchor. -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical LocSiteSums ObsLoads

private theorem interval_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : ℤ → A) (a : ℤ)
    (h : ∀ k ∈ Finset.Ico (min 0 a) (max 0 a), R (f k) (f (k + 1))) :
    ∀ k, min 0 a ≤ k → k ≤ max 0 a → Relation.ReflTransGen R (f 0) (f k) := by
  have hforward (k : ℤ) (hk : min 0 a ≤ k) (ht : k ≤ max 0 a) :
      Relation.ReflTransGen R (f (min 0 a)) (f k) := by
    induction k, hk using Int.leInduction with
    | base => rfl
    | succ k hk ih =>
      exact (ih (by omega)).tail (h k (Finset.mem_Ico.mpr ⟨hk, by omega⟩))
  let := Relation.ReflTransGen.stdSymm (r := R)
  intro k hk ht
  exact (symm (hforward 0 (min_le_left ..) (le_max_left ..))).trans
    (hforward k hk ht)

private theorem rectangle_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : Site 0 0 → A) (o d : Site 0 0)
    (h : ∀ e ∈ pathBonds o d, R (f e.1) (f e.tip)) :
    ∀ e ∈ pathBonds o d, Relation.ReflTransGen R (f o) (f e.1) := by
  obtain ⟨a,b⟩ := d
  have hh (k : ℤ) (v : ZMod 0) (hv : v = 0 ∨ v = b)
      (hk : k ∈ Finset.Ico (min 0 (coordInt a)) (max 0 (coordInt a))) :
      R (f (o + ((k,v) : Site 0 0))) (f (o + (((k+1 : ℤ),v) : Site 0 0))) := by
    have he : (o + ((k,v) : Site 0 0), (0 : Fin 2)) ∈ pathBonds o (a,b) := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(k,coordInt v), Finset.mem_product.mpr
        ⟨hk, by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv⟩, rfl⟩
    have h' := h _ he
    have ht : (o + ((k,v) : Site 0 0)) + step 0 0 0 =
        o + (((k+1 : ℤ),v) : Site 0 0) := by
      rw [add_assoc]
      congr 1
      exact Prod.ext rfl (add_zero v)
    rw [Bond.tip, ht] at h'
    exact h'
  have hv (k : ℤ) (v : ZMod 0) (hv : v = 0 ∨ v = a)
      (hk : k ∈ Finset.Ico (min 0 (coordInt b)) (max 0 (coordInt b))) :
      R (f (o + ((v,k) : Site 0 0))) (f (o + ((v,(k+1 : ℤ)) : Site 0 0))) := by
    have he : (o + ((v,k) : Site 0 0), (1 : Fin 2)) ∈ pathBonds o (a,b) := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(coordInt v,k), Finset.mem_product.mpr
        ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv, hk⟩, rfl⟩
    have h' := h _ he
    have ht : (o + ((v,k) : Site 0 0)) + step 0 0 1 =
        o + ((v,(k+1 : ℤ)) : Site 0 0) := by
      rw [add_assoc]
      congr 1
      exact Prod.ext (add_zero v) rfl
    rw [Bond.tip, ht] at h'
    exact h'
  have H v (hv : v = 0 ∨ v = b) := interval_reach (fun k => f (o + ((k,v) : Site 0 0)))
    (coordInt a) (fun k hk => hh k v hv hk)
  have V v (hv' : v = 0 ∨ v = a) := interval_reach (fun k => f (o + ((v,k) : Site 0 0)))
    (coordInt b) (fun k hk => hv k v hv' hk)
  have ha : Relation.ReflTransGen R (f o) (f (o + (a,0))) := by
    have h := H 0 (Or.inl rfl) (coordInt a) (min_le_right ..) (le_max_right ..)
    change Relation.ReflTransGen R (f (o + (0 : Site 0 0))) (f (o + (a,0))) at h
    rwa [add_zero] at h
  have hb : Relation.ReflTransGen R (f o) (f (o + (0,b))) := by
    have h := V 0 (Or.inl rfl) (coordInt b) (min_le_right ..) (le_max_right ..)
    change Relation.ReflTransGen R (f (o + (0 : Site 0 0))) (f (o + (0,b))) at h
    rwa [add_zero] at h
  intro e he
  unfold pathBonds at he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨⟨k,v⟩, hkv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hk,hv'⟩ := Finset.mem_product.mp hkv
    rw [Finset.mem_Ico] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with hv' | hv'
    · subst v
      have h := H 0 (Or.inl rfl) k hk.1 hk.2.le
      change Relation.ReflTransGen R (f (o + (0 : Site 0 0))) (f (o + ((k,0) :
        Site 0 0))) at h
      rwa [add_zero] at h
    · rw [hv']
      exact hb.trans (H b (Or.inr rfl) k hk.1 hk.2.le)
  · obtain ⟨⟨v,k⟩, hvk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hv',hk⟩ := Finset.mem_product.mp hvk
    rw [Finset.mem_Ico] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with hv' | hv'
    · subst v
      have h := V 0 (Or.inl rfl) k hk.1 hk.2.le
      change Relation.ReflTransGen R (f (o + (0 : Site 0 0))) (f (o + ((0,k) :
        Site 0 0))) at h
      rwa [add_zero] at h
    · rw [hv']
      exact ha.trans (V a (Or.inr rfl) k hk.1 hk.2.le)

theorem graph_reach {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : Site 0 0 → A) (o : Site 0 0) {h : ℕ}
    (sym : Finset (Bool × Bool × Bool)) (r : Fin h → Site 0 0 × Site 0 0)
    (he : ∀ e ∈ polyGraphOn sym r o, R (f e.1) (f e.tip)) :
    ∀ z ∈ bondSites (polyGraphOn sym r o), Relation.ReflTransGen R (f o) (f z) := by
  have base (e : Bond 0) (hm : e ∈ polyGraphOn sym r o) :
      Relation.ReflTransGen R (f o) (f e.1) := by
    have go (d : Site 0 0) (hd : pathBonds o d ⊆ polyGraphOn sym r o)
        (hm : e ∈ pathBonds o d) :=
      rectangle_reach f o d (fun e h => he e (hd h)) e hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨g,hg,hm⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hm
      have hs : pathBonds o (sqMap g (r j).1) ∪ pathBonds o (sqMap g (r j).2) ⊆
          polyGraphOn sym r o := fun _ h => Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩⟩)
      rcases Finset.mem_union.mp hm with hm | hm
      · exact go _ (Finset.subset_union_left.trans hs) hm
      · exact go _ (Finset.subset_union_right.trans hs) hm
    · obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hm
      have hs : pathBonds o (step 0 0 j) ∪ pathBonds o (-step 0 0 j) ⊆
          polyGraphOn sym r o := fun _ h => Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)
      rcases Finset.mem_union.mp hm with hm | hm
      · exact go _ (Finset.subset_union_left.trans hs) hm
      · exact go _ (Finset.subset_union_right.trans hs) hm
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    exact base e he
  · obtain ⟨e,hm,rfl⟩ := Finset.mem_image.mp hz
    exact (base e hm).tail (he e hm)

end SigmaModel.ExpPolynomialTerms


