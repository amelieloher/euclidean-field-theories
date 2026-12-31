module

public import SigmaModel.Statements.Replace.Filling
public import SigmaModel.Proofs.Replace.Mesh.Perimeter
import Mathlib.Data.Int.Interval

/-! Nearest boundary projection and scale overlap, P2:L1387–1393. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

private theorem outer_boundary_coords {N : ℕ} (hN : 0 < N) {x : Site 0 0} :
    x ∈ (⟨0,N⟩ : MeshCell).boundary ↔
      (0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ)) ∧
        (X x = 0 ∨ X x = (N : ℤ) ∨ Y x = 0 ∨ Y x = (N : ℤ)) := by
  rw [mem_boundary hN, mem_cell]
  change (0 ≤ X x ∧ X x ≤ 0+(N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ 0+(N : ℤ)) ∧
    (X x = 0 ∨ X x = 0+(N : ℤ) ∨ Y x = 0 ∨ Y x = 0+(N : ℤ)) ↔ _
  simp only [zero_add]

private theorem boundary_bond_side {N : ℕ} (hN : 0 < N) {e : Bond 0}
    (he : e ∈ insideBonds (⟨0,N⟩ : MeshCell).boundary) :
    (e.2 = 0 ∧ (Y e.1 = 0 ∨ Y e.1 = (N : ℤ))) ∨
    (e.2 = 1 ∧ (X e.1 = 0 ∨ X e.1 = (N : ℤ))) := by
  obtain ⟨x,i⟩ := e
  obtain ⟨hx,hy⟩ := mem_inside_bonds.mp he
  rw [outer_boundary_coords hN] at hx hy
  change (0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ)) ∧
    (X x = 0 ∨ X x = (N : ℤ) ∨ Y x = 0 ∨ Y x = (N : ℤ)) at hx
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [tip_zero] at hy
    change (0 ≤ X x+1 ∧ X x+1 ≤ (N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ)) ∧
      (X x+1 = 0 ∨ X x+1 = (N : ℤ) ∨ Y x = 0 ∨ Y x = (N : ℤ)) at hy
    left
    exact ⟨rfl, by change Y x = 0 ∨ Y x = (N : ℤ); omega⟩
  · rw [tip_one] at hy
    change (0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ Y x+1 ∧ Y x+1 ≤ (N : ℤ)) ∧
      (X x = 0 ∨ X x = (N : ℤ) ∨ Y x+1 = 0 ∨ Y x+1 = (N : ℤ)) at hy
    right
    exact ⟨rfl, by change X x = 0 ∨ X x = (N : ℤ); omega⟩

def nearBoundaryBonds (N : ℕ) (a : Site 0 0) (r : ℕ) : Finset (Bond 0) :=
  (insideBonds (⟨0,N⟩ : MeshCell).boundary).filter (fun e => siteDist a e.1 ≤ r)

private def boundaryCode (e : Bond 0) : Fin 2 × Bool × ℤ :=
  if e.2 = 0 then (0, decide (Y e.1 = 0), X e.1)
  else (1, decide (X e.1 = 0), Y e.1)

theorem nearBoundaryBonds_card {N : ℕ} (hN : 0 < N) (a : Site 0 0) (r : ℕ) :
    (nearBoundaryBonds N a r).card ≤ 4*(2*r+1) := by
  classical
  let code (e : Bond 0) : Fin 2 × Bool × ℤ :=
    let b := boundaryCode e
    (b.1,b.2.1,b.2.2 - if b.1 = 0 then X a else Y a)
  let T : Finset (Fin 2 × Bool × ℤ) := univ ×ˢ (univ ×ˢ Icc (-(r : ℤ)) r)
  have hc : (nearBoundaryBonds N a r).card ≤ T.card := by
    apply card_le_card_of_injOn code
    · intro e he
      have hd := (mem_filter.mp he).2
      rw [siteDist_plane] at hd
      by_cases hi : e.2 = 0
      · simp [code,boundaryCode,hi,T]
        omega
      · simp [code,boundaryCode,hi,T]
        omega
    · intro e he f hf hh
      have hE := boundary_bond_side hN (mem_filter.mp he).1
      have hF := boundary_bond_side hN (mem_filter.mp hf).1
      have hd := congrArg Prod.fst hh
      have hb := congrArg (fun b => b.2.1) hh
      have hv := congrArg (fun b => b.2.2) hh
      rcases hE with ⟨he₀,heY⟩ | ⟨he₁,heX⟩ <;>
        rcases hF with ⟨hf₀,hfY⟩ | ⟨hf₁,hfX⟩
      · simp [code,boundaryCode,he₀,hf₀] at hb hv
        apply Prod.ext
        · apply Prod.ext
          · exact hv
          · change Y e.1 = Y f.1
            omega
        · exact he₀.trans hf₀.symm
      · simp [code,boundaryCode,he₀,hf₁] at hd
      · simp [code,boundaryCode,he₁,hf₀] at hd
      · simp [code,boundaryCode,he₁,hf₁] at hb hv
        apply Prod.ext
        · apply Prod.ext
          · change X e.1 = X f.1
            omega
          · exact hv
        · exact he₁.trans hf₁.symm
  refine hc.trans ?_
  simp [T,card_product,Int.card_Icc]
  omega

private theorem origins_separated {N : ℕ} {G : Mesh N} {C : ℝ}
    (hG : G.ValidGeometry C) {c d : MeshCell} (hc : c ∈ G.cells) (hd : d ∈ G.cells)
    (hne : c ≠ d) (h : c.side = d.side) (hpos : 0 < c.side) :
    (c.side : ℤ) ≤ (X c.origin-X d.origin).natAbs ∨
      (c.side : ℤ) ≤ (Y c.origin-Y d.origin).natAbs := by
  by_contra! hn
  have hs : c.side ≠ 1 := by
    intro hs
    apply hne
    have hh : c.origin = d.origin := by
      apply Prod.ext
      · change X c.origin = X d.origin
        omega
      · change Y c.origin = Y d.origin
        omega
    cases c with
    | mk o s =>
      cases d with
      | mk o' s' =>
        exact congrArg₂ MeshCell.mk hh h
  let x : Site 0 0 := show ℤ × ℤ from
    (max (X c.origin+1) (X d.origin),
    max (Y c.origin+1) (Y d.origin))
  have hcoord : (X x = max (X c.origin+1) (X d.origin)) ∧
      (Y x = max (Y c.origin+1) (Y d.origin)) := ⟨rfl,rfl⟩
  have hc' : x ∈ c.sites := mem_cell.mpr (by omega)
  have hd' : x ∈ d.sites := mem_cell.mpr (by omega)
  have hbd := (mem_inter.mp (hG.2.2.1 c hc d hd hne (mem_inter.mpr ⟨hc',hd'⟩))).1
  rw [mem_boundary hpos] at hbd
  omega

private theorem close_of_div_eq {a b h : ℤ} (hh : 0 < h) (he : a/h = b/h) :
    (a-b).natAbs < h := by
  have ha := Int.emod_add_mul_ediv a h
  have hb := Int.emod_add_mul_ediv b h
  rw [he] at ha
  have ha0 := Int.emod_nonneg a (ne_of_gt hh)
  have hb0 := Int.emod_nonneg b (ne_of_gt hh)
  have ha1 := Int.emod_lt_of_pos a hh
  have hb1 := Int.emod_lt_of_pos b hh
  omega

private theorem nearby_cell_count {N : ℕ} {G : Mesh N} {C : ℝ}
    (hG : G.ValidGeometry C) (h : ℕ) (e : Bond 0) (hh : 0 < h) :
    (G.cells.filter fun c => c.side = h ∧ e ∈ nearBoundaryBonds N c.origin (20*c.side)).card
      ≤ 41^2 := by
  classical
  let T := Icc (-20 : ℤ) 20 ×ˢ Icc (-20 : ℤ) 20
  let f (c : MeshCell) := ((X c.origin-X e.1)/(h : ℤ),(Y c.origin-Y e.1)/(h : ℤ))
  have hhi : (0 : ℤ) < (h : ℤ) := by omega
  have hcard : (G.cells.filter fun c => c.side = h ∧
      e ∈ nearBoundaryBonds N c.origin (20*c.side)).card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro c hc
      have hd := (mem_filter.mp (mem_filter.mp hc).2.2).2
      rw [(mem_filter.mp hc).2.1,siteDist_plane] at hd
      have bound (a : ℤ) (ha : a.natAbs ≤ 20*h) :
          a/(h : ℤ) ∈ Icc (-20 : ℤ) 20 := by
        rw [mem_Icc]
        constructor
        · apply (Int.le_ediv_iff_mul_le hhi).2
          omega
        · have := (Int.ediv_lt_iff_lt_mul hhi (a := a) (b := 21)).2 (by omega)
          omega
      exact mem_product.mpr ⟨bound _ (by omega),bound _ (by omega)⟩
    · intro c hc d hd he
      obtain ⟨hc,hch,_⟩ := mem_filter.mp hc
      obtain ⟨hd,hdh,_⟩ := mem_filter.mp hd
      by_contra hn
      have hsep := origins_separated hG hc hd hn (hch.trans hdh.symm) (by omega)
      have hx := close_of_div_eq hhi (congrArg Prod.fst he)
      have hy := close_of_div_eq hhi (congrArg Prod.snd he)
      change ((X c.origin-X e.1)-(X d.origin-X e.1)).natAbs < (h : ℤ) at hx
      change ((Y c.origin-Y e.1)-(Y d.origin-Y e.1)).natAbs < (h : ℤ) at hy
      omega
  exact hcard.trans (by norm_num [T,card_product,Int.card_Icc])

private theorem segment_start_mem (s : MeshSegment) : s.start ∈ s.sites := by
  refine mem_image.mpr ⟨0, by simp, ?_⟩
  simp

private theorem segment_tip_mem (s : MeshSegment) : s.tip ∈ s.sites := by
  exact mem_image.mpr ⟨s.len, mem_range.mpr (by omega), rfl⟩

private theorem origin_distance {c : MeshCell} {x : Site 0 0} (hx : x ∈ c.sites) :
    siteDist c.origin x ≤ 2*c.side := by
  rw [mem_cell] at hx
  rw [siteDist_plane]
  omega

private theorem nearest_boundary {N : ℕ} (hN : 0 < N) :
    ∃ proj : Site 0 0 → Site 0 0,
      (∀ y, proj y ∈ (⟨0,N⟩ : MeshCell).boundary) ∧
      (∀ y z, z ∈ (⟨0,N⟩ : MeshCell).boundary →
        siteDist y (proj y) ≤ siteDist y z) := by
  classical
  have hne : (⟨0,N⟩ : MeshCell).boundary.Nonempty :=
    ⟨perimeter N 0, perimeter_boundary hN (by omega) (by omega)⟩
  have h (y : Site 0 0) := exists_min_image (⟨0,N⟩ : MeshCell).boundary
    (siteDist y) hne
  choose proj hp hd using h
  exact ⟨proj,hp,hd⟩

private theorem geometry_mono {N : ℕ} (G : Mesh N) {C C' : ℝ}
    (hN : 0 ≤ (N : ℝ)) (hCC : C ≤ C') (hG : G.ValidGeometry C) :
    G.ValidGeometry C' := by
  rcases hG with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun h hh => (h₉ h hh).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hN) (by positivity)

private theorem projection_exists {N : ℕ} (hN : 0 < N)
    {C C' : ℝ} (hCC : C ≤ C') (hC' : 1681 ≤ C')
    (G : Mesh N) (hG : G.ValidGeometry C) :
    ∃ (proj : Site 0 0 → Site 0 0) (arcs : MeshCell → Finset (Bond 0)),
      ({G with projection := proj, arcs := arcs} : Mesh N).Valid C' := by
  classical
  obtain ⟨proj,hp,hmin⟩ := nearest_boundary hN
  let arcs (c : MeshCell) := nearBoundaryBonds N c.origin (20*c.side)
  have hG' := geometry_mono G (by positivity) hCC hG
  refine ⟨proj,arcs,?_⟩
  constructor
  · simpa only [Mesh.ValidGeometry] using hG'
  have hpos (c : MeshCell) (hc : c ∈ G.cells) : 0 < c.side := by
    obtain ⟨j,hj⟩ := (hG.1 c hc).2.1
    rw [hj]
    positivity
  have hnear (c : MeshCell) (hc : c ∈ G.cells) (y : Site 0 0) (hy : y ∈ c.sites) :
      siteDist c.origin (proj y) ≤ 4*c.side := by
    obtain ⟨z,hz,hd⟩ := (hG.1 c hc).2.2.2.2 y hy
    exact (siteDist_triangle_plane c.origin y (proj y)).trans
      (by have := origin_distance hy; have := hmin y z hz; omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc
    refine ⟨filter_subset _ _,?_⟩
    have hh := nearBoundaryBonds_card hN c.origin (20*c.side)
    have hh' : (arcs c).card ≤ 164*c.side := by
      change (nearBoundaryBonds N c.origin (20*c.side)).card ≤ 164*c.side
      have := hpos c hc
      omega
    calc
      ((arcs c).card : ℝ) ≤ 164*(c.side : ℝ) := by exact_mod_cast hh'
      _ ≤ C'*(c.side : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro c hc s hs
    have hsub := (hG.2.2.2.1 c hc s hs).2.2.2
    have h₁ := hnear c hc s.start (mem_sdiff.mp (hsub (segment_start_mem s))).1
    have h₂ := hnear c hc s.tip (mem_sdiff.mp (hsub (segment_tip_mem s))).1
    refine ⟨hp _,hp _,boundary_arc hN (hp _) (hp _) (arcs c) (16*c.side) ?_ ?_⟩
    · have ht := siteDist_triangle_plane (proj s.start) c.origin (proj s.tip)
      rw [siteDist_symm_plane (proj s.start) c.origin] at ht
      omega
    · intro e he hd
      apply mem_filter.mpr
      refine ⟨he,?_⟩
      rcases hd with hd | hd
      · have := siteDist_triangle_plane c.origin (proj s.start) e.1
        omega
      · have := siteDist_triangle_plane c.origin (proj s.tip) e.1
        omega
  · intro y hy
    have h := hmin y y hy
    rw [siteDist_plane,siteDist_plane] at h
    apply Prod.ext
    · change X (proj y) = X y
      omega
    · change Y (proj y) = Y y
      omega
  · intro h e
    by_cases hh : 0 < h
    · exact (show (((G.cells.filter fun c => c.side = h ∧
          e ∈ nearBoundaryBonds N c.origin (20*c.side)).card : ℕ) : ℝ) ≤ 1681 by
          exact_mod_cast nearby_cell_count hG h e hh).trans hC'
    · have he : G.cells.filter (fun c => c.side = h ∧ e ∈ arcs c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨hc,hs,_⟩ := mem_filter.mp hc
        have := hpos c hc
        omega
      change ((G.cells.filter fun c => c.side = h ∧ e ∈ arcs c).card : ℝ) ≤ C'
      rw [he]
      simp
      linarith

end SigmaModel.Replace.MeshProof

namespace SigmaModel

theorem CompactReplaceMeshProjection.proof : CompactReplaceMeshProjection.Stmt := by
  intro C hC
  refine ⟨max C 1681,by positivity,?_⟩
  intro k _ G hG
  exact Replace.MeshProof.projection_exists (by positivity) (le_max_left _ _)
    (le_max_right _ _) G hG

end SigmaModel


