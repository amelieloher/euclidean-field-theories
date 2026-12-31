module

public import SigmaModel.Proofs.Replace.Mesh.CellLayers
import Mathlib.Data.Int.Interval

/-! Counting the cells at one dyadic scale, P2:L1393–1396. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

private def stripCell (N h : ℕ) (p : Fin 4 × Bool × ℤ) : MeshCell :=
  let u : ℤ := if p.2.1 then (h : ℤ) else 0
  let v : ℤ := (h : ℤ)*p.2.2
  let w : ℤ := (N : ℤ)-h-u
  ⟨(show ℤ × ℤ from
    if p.1 = 0 then (u,v) else if p.1 = 1 then (w,v)
    else if p.1 = 2 then (v,u) else (v,w)),h⟩

private theorem cell_eq_fields {c d : MeshCell}
    (ho : c.origin = d.origin) (hs : c.side = d.side) : c = d := by
  cases c
  cases d
  cases ho
  cases hs
  rfl

private theorem quotient_bounds {N h : ℕ} {x : ℤ} (hh : 0 < h)
    (hx : 0 ≤ x) (hx' : x ≤ (N : ℤ)) :
    x/(h : ℤ) ∈ Icc (0 : ℤ) ((N : ℤ)/(h : ℤ)) := by
  have hp : (0 : ℤ) < (h : ℤ) := by omega
  rw [mem_Icc]
  refine ⟨Int.ediv_nonneg hx hp.le,?_⟩
  have hn := Int.emod_add_mul_ediv (N : ℤ) (h : ℤ)
  have hr := Int.emod_lt_of_pos (N : ℤ) hp
  have hlt : x < ((N : ℤ)/(h : ℤ)+1)*(h : ℤ) := by
    rw [add_mul,one_mul,mul_comm ((N : ℤ)/(h : ℤ))]
    omega
  have := (Int.ediv_lt_iff_lt_mul hp).mpr hlt
  omega

private theorem strip_cover {N h : ℕ} (hh : 0 < h)
    {c : MeshCell} (hc : LayerCell N c) (hs : c.side = h) :
    c ∈ ((univ : Finset (Fin 4)) ×ˢ
        ((univ : Finset Bool) ×ˢ Icc (0 : ℤ) ((N : ℤ)/(h : ℤ)))).image (stripCell N h) := by
  classical
  have hb := hc.bounds
  have hx := hc.gridX
  have hy := hc.gridY
  rw [hs] at hb hx hy
  have hxq : (h : ℤ)*(X c.origin/(h : ℤ)) = X c.origin := by
    rw [mul_comm,Int.ediv_mul_cancel hx]
  have hyq : (h : ℤ)*(Y c.origin/(h : ℤ)) = Y c.origin := by
    rw [mul_comm,Int.ediv_mul_cancel hy]
  have hxb := quotient_bounds (N := N) hh (x := X c.origin) (by omega) (by omega)
  have hyb := quotient_bounds (N := N) hh (x := Y c.origin) (by omega) (by omega)
  let u := clearance N c
  have hu : u = 0 ∨ u = (h : ℤ) := by have := hc.layer; omega
  obtain ⟨b,hb'⟩ : ∃ b : Bool, u = (if b then (h : ℤ) else 0) := by
    rcases hu with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hcase : u = X c.origin ∨ u = (N : ℤ)-h-X c.origin ∨
      u = Y c.origin ∨ u = (N : ℤ)-h-Y c.origin := by
    dsimp only [u]
    unfold clearance
    omega
  rcases hcase with hface | hface | hface | hface
  · refine mem_image.mpr ⟨(0,b,Y c.origin/(h : ℤ)),
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,hyb⟩⟩,?_⟩
    apply cell_eq_fields _ hs.symm
    apply Prod.ext
    · change X (stripCell N h (0,b,Y c.origin/(h : ℤ))).origin = X c.origin
      simp [stripCell,X,← hb',hface]
      rfl
    · change Y (stripCell N h (0,b,Y c.origin/(h : ℤ))).origin = Y c.origin
      simpa [stripCell,Y] using hyq
  · refine mem_image.mpr ⟨(1,b,Y c.origin/(h : ℤ)),
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,hyb⟩⟩,?_⟩
    apply cell_eq_fields _ hs.symm
    apply Prod.ext
    · change X (stripCell N h (1,b,Y c.origin/(h : ℤ))).origin = X c.origin
      change (N : ℤ)-h-(if b then (h : ℤ) else 0) = X c.origin
      rw [← hb']
      omega
    · change Y (stripCell N h (1,b,Y c.origin/(h : ℤ))).origin = Y c.origin
      simpa [stripCell,Y] using hyq
  · refine mem_image.mpr ⟨(2,b,X c.origin/(h : ℤ)),
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,hxb⟩⟩,?_⟩
    apply cell_eq_fields _ hs.symm
    apply Prod.ext
    · change X (stripCell N h (2,b,X c.origin/(h : ℤ))).origin = X c.origin
      simpa [stripCell,X] using hxq
    · change Y (stripCell N h (2,b,X c.origin/(h : ℤ))).origin = Y c.origin
      simp [stripCell,Y,← hb',hface]
      rfl
  · refine mem_image.mpr ⟨(3,b,X c.origin/(h : ℤ)),
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,hxb⟩⟩,?_⟩
    apply cell_eq_fields _ hs.symm
    apply Prod.ext
    · change X (stripCell N h (3,b,X c.origin/(h : ℤ))).origin = X c.origin
      simpa [stripCell,X] using hxq
    · change Y (stripCell N h (3,b,X c.origin/(h : ℤ))).origin = Y c.origin
      have he : (N : ℤ)-h-(if b then (h : ℤ) else 0) = Y c.origin := by
        rw [← hb']
        omega
      simpa [stripCell,Y] using he

theorem layer_count (N h : ℕ) (hh : 0 < h) :
    ((layerCells N).filter fun c => c.side = h).card ≤ 16*(N/h) := by
  classical
  let A := (layerCells N).filter fun c => c.side = h
  by_cases hA : A.Nonempty
  · obtain ⟨c,hc⟩ := hA
    obtain ⟨hc,hs⟩ := mem_filter.mp hc
    have hcell := mem_layerCells.mp hc
    have hdiv := hcell.divides
    have hle := hcell.side_le
    rw [hs] at hdiv hle
    let T := (univ : Finset (Fin 4)) ×ˢ
      ((univ : Finset Bool) ×ˢ Icc (0 : ℤ) ((N : ℤ)/(h : ℤ)))
    have hsub : A ⊆ T.image (stripCell N h) := by
      intro d hd
      obtain ⟨hd,hsd⟩ := mem_filter.mp hd
      exact strip_cover hh (mem_layerCells.mp hd) hsd
    have hcard := (card_le_card hsub).trans card_image_le
    have hq : (1 : ℕ) ≤ N/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa using hle)
    have hq' : (N : ℤ)/(h : ℤ) = ((N/h : ℕ) : ℤ) := by omega
    have hT : T.card = 8*(N/h+1) := by
      simp only [T,card_product,card_univ,Fintype.card_fin,Fintype.card_bool,Int.card_Icc,hq']
      omega
    rw [hT] at hcard
    change A.card ≤ 16*(N/h)
    omega
  · have he : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    change A.card ≤ _
    simp [he]

end SigmaModel.Replace.MeshProof



