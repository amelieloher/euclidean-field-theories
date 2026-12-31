module

public import SigmaModel.Proofs.Replace.Filling.CellGeometry

/-! Integer square coordinates and oriented edge indices, P2:L1381–1384.
A common coordinate system works on the plane and on the short torus patch. -/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

abbrev EdgeIndex := ℕ × ℕ × Fin 2

def gridPoint {R : ℕ} (a : Site R R) (i j : ℕ) : Site R R :=
  a + ((i : ZMod R),(j : ZMod R))

def gridEdge {R : ℕ} (a : Site R R) (e : EdgeIndex) : Bond R :=
  if e.2.2 = 0 then (gridPoint a e.1 e.2.1,e.2.2)
  else (gridPoint a e.2.1 e.1,e.2.2)

def edgeSet (n : ℕ) : Finset EdgeIndex :=
  Finset.range n ×ˢ (Finset.range (n+1) ×ˢ Finset.univ)

def edgeBoundary (n : ℕ) : Finset EdgeIndex :=
  (edgeSet n).filter fun e => e.2.1 = 0 ∨ e.2.1 = n

def gridBoundary {R : ℕ} (a : Site R R) (n : ℕ) : Finset (Site R R) :=
  square a (n+1) \ square (a+(1,1)) (n-1)

private theorem nat_cast_injective_on {R n : ℕ} (hR : R = 0 ∨ n < R)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : (i : ZMod R) = j) : i = j := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at hv
  rcases hR with rfl | hR
  · simpa using hv
  · rwa [Nat.mod_eq_of_lt (hi.trans_lt hR),Nat.mod_eq_of_lt (hj.trans_lt hR)] at hv

theorem gridPoint_inj {R n : ℕ} (a : Site R R) (hR : R = 0 ∨ n < R)
    {i j k l : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (h : gridPoint a i j = gridPoint a k l) : i = k ∧ j = l := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a.1 + (i : ZMod R) = a.1 + (k : ZMod R) at h₁
  change a.2 + (j : ZMod R) = a.2 + (l : ZMod R) at h₂
  exact ⟨nat_cast_injective_on hR hi hk (add_left_cancel h₁),
    nat_cast_injective_on hR hj hl (add_left_cancel h₂)⟩

theorem mem_grid_square {R : ℕ} (a x : Site R R) (n : ℕ) :
    x ∈ square a (n+1) ↔ ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ gridPoint a i j = x := by
  simp only [square,Finset.mem_image,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩
    exact ⟨i,j,by omega,by omega,rfl⟩
  · rintro ⟨i,j,hi,hj,rfl⟩
    exact ⟨(i,j),⟨by omega,by omega⟩,rfl⟩

theorem gridPoint_mem_boundary {R n : ℕ} (a : Site R R) (hR : R=0 ∨ n<R)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    gridPoint a i j ∈ gridBoundary a n ↔ i=0 ∨ i=n ∨ j=0 ∨ j=n := by
  rw [gridBoundary,Finset.mem_sdiff]
  have hs : gridPoint a i j ∈ square a (n+1) :=
    (mem_grid_square a _ n).mpr ⟨i,j,hi,hj,rfl⟩
  simp only [hs,true_and]
  constructor
  · intro h
    by_contra! hf
    apply h
    simp only [square,Finset.mem_image,Finset.mem_product,Finset.mem_range]
    refine ⟨(i-1,j-1),⟨by omega,by omega⟩,?_⟩
    have hi' : 1+(i-1) = i := by omega
    have hj' : 1+(j-1) = j := by omega
    rw [gridPoint]
    apply Prod.ext
    · change a.1+1+((i-1:ℕ):ZMod R) = a.1+(i:ZMod R)
      rw [add_assoc,← Nat.cast_one,← Nat.cast_add,hi']
    · change a.2+1+((j-1:ℕ):ZMod R) = a.2+(j:ZMod R)
      rw [add_assoc,← Nat.cast_one,← Nat.cast_add,hj']
  · intro hb hn
    simp only [square,Finset.mem_image,Finset.mem_product,Finset.mem_range] at hn
    obtain ⟨⟨k,l⟩,⟨hk,hl⟩,he⟩ := hn
    have he' : gridPoint a (k+1) (l+1) = gridPoint a i j := by
      rw [← he]
      simp [gridPoint,add_comm,add_left_comm]
    obtain ⟨h₁,h₂⟩ := gridPoint_inj a hR (by omega) (by omega) hi hj he'
    omega

theorem mem_edgeSet (n : ℕ) (e : EdgeIndex) :
    e ∈ edgeSet n ↔ e.1 < n ∧ e.2.1 ≤ n := by
  simp [edgeSet]

theorem gridEdge_inj {R n : ℕ} (a : Site R R) (hR : R=0 ∨ n<R)
    {e e' : EdgeIndex} (he : e ∈ edgeSet n) (he' : e' ∈ edgeSet n)
    (h : gridEdge a e = gridEdge a e') : e=e' := by
  obtain ⟨hi,hj⟩ := (mem_edgeSet n e).mp he
  obtain ⟨hi',hj'⟩ := (mem_edgeSet n e').mp he'
  rcases e with ⟨i,j,d⟩
  rcases e' with ⟨k,l,d'⟩
  have hd : d=d' := by
    have h' := congrArg Prod.snd h
    by_cases h₁ : d=0 <;> by_cases h₂ : d'=0 <;> simp [gridEdge,h₁,h₂] at h' ⊢
    all_goals assumption
  subst d'
  fin_cases d
  · have hg : gridPoint a i j = gridPoint a k l := congrArg Prod.fst h
    obtain ⟨rfl,rfl⟩ := gridPoint_inj a hR (by omega) hj (by omega) hj' hg
    rfl
  · have hg : gridPoint a j i = gridPoint a l k := congrArg Prod.fst h
    obtain ⟨rfl,rfl⟩ := gridPoint_inj a hR hj (by omega) hj' (by omega) hg
    rfl

theorem grid_tip_h {R : ℕ} (a : Site R R) (i j : ℕ) :
    (gridEdge a (i,j,0)).tip = gridPoint a (i+1) j := by
  simp [gridEdge,gridPoint,Bond.tip,step,add_assoc]

theorem grid_tip_v {R : ℕ} (a : Site R R) (i j : ℕ) :
    (gridEdge a (i,j,1)).tip = gridPoint a j (i+1) := by
  simp [gridEdge,gridPoint,Bond.tip,step,add_assoc]

theorem grid_edge_image {R n : ℕ} (a : Site R R) (hR : R=0 ∨ n+1<R) :
    insideBonds (square a (n+1)) = (edgeSet n).image (gridEdge a) := by
  classical
  ext e
  rw [mem_inside_bonds,Finset.mem_image]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨i,j,hi,hj,he⟩ := (mem_grid_square a _ n).mp h₁
    obtain ⟨k,l,hk,hl,he'⟩ := (mem_grid_square a _ n).mp h₂
    rcases e with ⟨x,d⟩
    change gridPoint a i j = x at he
    subst x
    fin_cases d
    · have htip : gridPoint a k l = gridPoint a (i+1) j := he'.trans (grid_tip_h a i j)
      obtain ⟨hki,hlj⟩ := gridPoint_inj a hR (by omega) (by omega) (by omega) (by omega) htip
      exact ⟨(i,j,0),(mem_edgeSet _ _).mpr ⟨by omega,hj⟩,rfl⟩
    · have htip : gridPoint a k l = gridPoint a i (j+1) := he'.trans (grid_tip_v a j i)
      obtain ⟨hki,hlj⟩ := gridPoint_inj a hR (by omega) (by omega) (by omega) (by omega) htip
      exact ⟨(j,i,1),(mem_edgeSet _ _).mpr ⟨by omega,hi⟩,rfl⟩
  · rintro ⟨⟨i,j,d⟩,he,rfl⟩
    obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp he
    fin_cases d
    · change gridPoint a i j ∈ square a (n+1) ∧ (gridEdge a (i,j,0)).tip ∈ square a (n+1)
      rw [grid_tip_h]
      exact ⟨(mem_grid_square a _ n).mpr ⟨i,j,by omega,hj,rfl⟩,
        (mem_grid_square a _ n).mpr ⟨i+1,j,by omega,hj,rfl⟩⟩
    · change gridPoint a j i ∈ square a (n+1) ∧ (gridEdge a (i,j,1)).tip ∈ square a (n+1)
      rw [grid_tip_v]
      exact ⟨(mem_grid_square a _ n).mpr ⟨j,i,hj,by omega,rfl⟩,
        (mem_grid_square a _ n).mpr ⟨j,i+1,hj,by omega,rfl⟩⟩

theorem grid_boundary_image {R n : ℕ} (a : Site R R) (hn : 2 ≤ n)
    (hR : R=0 ∨ n+1<R) :
    insideBonds (gridBoundary a n) = (edgeBoundary n).image (gridEdge a) := by
  classical
  have hR' : R=0 ∨ n<R := by omega
  ext e
  constructor
  · intro he
    obtain ⟨h₁,h₂⟩ := mem_inside_bonds.mp he
    have hs : e ∈ insideBonds (square a (n+1)) :=
      mem_inside_bonds.mpr ⟨(Finset.mem_sdiff.mp h₁).1,(Finset.mem_sdiff.mp h₂).1⟩
    rw [grid_edge_image a hR,Finset.mem_image] at hs
    obtain ⟨⟨i,j,d⟩,hij,rfl⟩ := hs
    obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp hij
    apply Finset.mem_image.mpr
    refine ⟨(i,j,d),Finset.mem_filter.mpr ⟨hij,?_⟩,rfl⟩
    fin_cases d
    · change gridPoint a i j ∈ gridBoundary a n at h₁
      change (gridEdge a (i,j,0)).tip ∈ gridBoundary a n at h₂
      rw [grid_tip_h] at h₂
      rw [gridPoint_mem_boundary a hR' (by omega) hj] at h₁ h₂
      omega
    · change gridPoint a j i ∈ gridBoundary a n at h₁
      change (gridEdge a (i,j,1)).tip ∈ gridBoundary a n at h₂
      rw [grid_tip_v] at h₂
      rw [gridPoint_mem_boundary a hR' hj (by omega)] at h₁ h₂
      omega
  · rintro he
    obtain ⟨⟨i,j,d⟩,hij,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hij,hb⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi,hj⟩ := (mem_edgeSet _ _).mp hij
    apply mem_inside_bonds.mpr
    fin_cases d
    · change gridPoint a i j ∈ gridBoundary a n ∧ (gridEdge a (i,j,0)).tip ∈ gridBoundary a n
      rw [grid_tip_h]
      rw [gridPoint_mem_boundary a hR' (by omega) hj,
        gridPoint_mem_boundary a hR' (by omega) hj]
      omega
    · change gridPoint a j i ∈ gridBoundary a n ∧ (gridEdge a (i,j,1)).tip ∈ gridBoundary a n
      rw [grid_tip_v]
      rw [gridPoint_mem_boundary a hR' hj (by omega),
        gridPoint_mem_boundary a hR' hj (by omega)]
      omega

theorem sum_grid_edges {R n : ℕ} (a : Site R R) (hR : R=0 ∨ n+1<R)
    (f : Bond R → ℝ) :
    ∑ e ∈ insideBonds (square a (n+1)), f e = ∑ i ∈ edgeSet n, f (gridEdge a i) := by
  rw [grid_edge_image a hR, Finset.sum_image]
  intro i hi j hj h
  exact gridEdge_inj a (by omega) hi hj h

theorem sum_grid_boundary {R n : ℕ} (a : Site R R) (hn : 2 ≤ n)
    (hR : R=0 ∨ n+1<R) (f : Bond R → ℝ) :
    ∑ e ∈ insideBonds (gridBoundary a n), f e =
      ∑ i ∈ edgeBoundary n, f (gridEdge a i) := by
  rw [grid_boundary_image a hn hR,Finset.sum_image]
  intro i hi j hj h
  exact gridEdge_inj a (by omega) (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h

end SigmaModel.ReplaceFilling
