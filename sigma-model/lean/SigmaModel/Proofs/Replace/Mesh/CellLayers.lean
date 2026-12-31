module

public import SigmaModel.Proofs.Replace.Mesh.Plane
import Mathlib.Data.Nat.Log

/-! Dyadic boundary layers and the covering by closed squares, P2:L1385–1387. -/

public section

namespace SigmaModel.Replace.MeshProof

open Finset

@[expose] def depth (N : ℕ) (x : Site 0 0) : ℤ :=
  min (min (X x) (Y x)) (min ((N : ℤ)-X x) ((N : ℤ)-Y x))

@[expose] def clearance (N : ℕ) (c : MeshCell) : ℤ :=
  min (min (X c.origin) (Y c.origin))
    (min ((N : ℤ)-X c.origin-c.side) ((N : ℤ)-Y c.origin-c.side))

structure LayerCell (N : ℕ) (c : MeshCell) : Prop where
  power : ∃ j : ℕ, c.side = 2^j
  divides : c.side ∣ N
  gridX : (c.side : ℤ) ∣ X c.origin
  gridY : (c.side : ℤ) ∣ Y c.origin
  inside : 0 ≤ clearance N c
  layer : clearance N c = c.side ∨ c.side = 1 ∧ clearance N c = 0

theorem LayerCell.pos {N c} (h : LayerCell N c) : 0 < c.side := by
  obtain ⟨j,hj⟩ := h.power
  rw [hj]
  positivity

theorem LayerCell.bounds {N c} (h : LayerCell N c) :
    0 ≤ X c.origin ∧ X c.origin + (c.side : ℤ) ≤ (N : ℤ) ∧
    0 ≤ Y c.origin ∧ Y c.origin + (c.side : ℤ) ≤ (N : ℤ) := by
  have hi := h.inside
  unfold clearance at hi
  omega

theorem LayerCell.side_le {N c} (h : LayerCell N c) : c.side ≤ N := by
  have hb := h.bounds
  omega

theorem LayerCell.depth_bounds {N c} (_h : LayerCell N c)
    {x : Site 0 0} (hx : x ∈ c.sites) :
    clearance N c ≤ depth N x ∧ depth N x ≤ clearance N c + (c.side : ℤ) := by
  rw [mem_cell] at hx
  unfold clearance depth
  omega

theorem LayerCell.interior_depth {N c} (h : LayerCell N c)
    {x : Site 0 0} (hx : x ∈ c.sites) (hb : x ∉ c.boundary) :
    clearance N c < depth N x ∧ depth N x < clearance N c + (c.side : ℤ) := by
  rw [mem_boundary h.pos] at hb
  rw [mem_cell] at hx hb
  unfold clearance depth
  omega

noncomputable def layerCells (N : ℕ) : Finset MeshCell := by
  classical
  exact (((range (N+1) ×ˢ range (N+1)) ×ˢ range (N+1)).image
    (fun p => (⟨((p.1.1 : ℤ),(p.1.2 : ℤ)),p.2⟩ : MeshCell))).filter (LayerCell N)

theorem mem_layerCells {N c} : c ∈ layerCells N ↔ LayerCell N c := by
  classical
  unfold layerCells
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hb := h.bounds
  have hs := h.side_le
  refine mem_image.mpr ⟨(((X c.origin).toNat,(Y c.origin).toNat),c.side),?_,?_⟩
  · simp only [mem_product,mem_range]
    omega
  · cases c with
    | mk o s =>
      congr 1
      exact Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg (by omega))

private theorem rounded_bounds (x h : ℤ) (hh : 0 < h) :
    h*(x/(h : ℤ)) ≤ x ∧ x < h*(x/(h : ℤ))+h := by
  have hm := Int.emod_add_mul_ediv x h
  have ho := Int.emod_nonneg x (ne_of_gt hh)
  have hlt := Int.emod_lt_of_pos x hh
  omega

theorem aligned_close {x y h : ℤ} (hh : 0 < h)
    (hx : h ∣ x) (hy : h ∣ y) (hlt : x < y+h) : x ≤ y := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [ha,hb] at hlt ⊢
  have he : h*b+h = h*(b+1) := by ring
  rw [he] at hlt
  apply Int.mul_le_mul_of_nonneg_left _ hh.le
  by_contra! hn
  have hm := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) hh.le
  omega

private theorem rounded_layer {N h : ℕ} (hh : 0 < h) (hN : h ∣ N)
    {x y : ℤ} (hx : 0 ≤ x) (hx' : x < N) (hy : 0 ≤ y) (hy' : y < N) :
    let c : MeshCell := ⟨((h : ℤ)*(x/(h : ℤ)),(h : ℤ)*(y/(h : ℤ))),h⟩
    0 ≤ clearance N c ∧
    clearance N c ≤ min (min x y) (min ((N : ℤ)-1-x) ((N : ℤ)-1-y)) ∧
    min (min x y) (min ((N : ℤ)-1-x) ((N : ℤ)-1-y)) < clearance N c+h ∧
    (h : ℤ) ∣ clearance N c := by
  dsimp only
  have hhi : (0 : ℤ) < (h : ℤ) := by omega
  obtain ⟨hx₁,hx₂⟩ := rounded_bounds x h hhi
  obtain ⟨hy₁,hy₂⟩ := rounded_bounds y h hhi
  have hdiv : (h : ℤ) ∣ (N : ℤ) := by exact_mod_cast hN
  have hdivx : (h : ℤ) ∣ (h : ℤ)*(x/(h : ℤ)) := dvd_mul_right _ _
  have hdivy : (h : ℤ) ∣ (h : ℤ)*(y/(h : ℤ)) := dvd_mul_right _ _
  have hdivx' : (h : ℤ) ∣ (N : ℤ)-(h : ℤ)*(x/(h : ℤ))-h :=
    dvd_sub (dvd_sub hdiv hdivx) (dvd_refl _)
  have hdivy' : (h : ℤ) ∣ (N : ℤ)-(h : ℤ)*(y/(h : ℤ))-h :=
    dvd_sub (dvd_sub hdiv hdivy) (dvd_refl _)
  have hx0 : 0 ≤ (h : ℤ)*(x/(h : ℤ)) :=
    aligned_close hhi (dvd_zero _) hdivx (by omega)
  have hy0 : 0 ≤ (h : ℤ)*(y/(h : ℤ)) :=
    aligned_close hhi (dvd_zero _) hdivy (by omega)
  have hxN := aligned_close hhi hdivx (dvd_sub hdiv (dvd_refl _)) (by omega)
  have hyN := aligned_close hhi hdivy (dvd_sub hdiv (dvd_refl _)) (by omega)
  let u := (h : ℤ)*(x/(h : ℤ))
  let v := (h : ℤ)*(y/(h : ℤ))
  let r := min (min u v) (min ((N : ℤ)-u-h) ((N : ℤ)-v-h))
  let d := min (min x y) (min ((N : ℤ)-1-x) ((N : ℤ)-1-y))
  change 0 ≤ r ∧ r ≤ d ∧ d < r+h ∧ (h : ℤ) ∣ r
  dsimp only [r,d,u,v]
  refine ⟨by omega,by omega,by omega,?_⟩
  simp only [min_def]
  split_ifs <;> assumption

theorem layer_cover_unit {k : ℕ} (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x < (2^k : ℕ)) (hy' : y < (2^k : ℕ)) :
    ∃ c ∈ layerCells (2^k), X c.origin ≤ x ∧ x+1 ≤ X c.origin+(c.side : ℤ) ∧
      Y c.origin ≤ y ∧ y+1 ≤ Y c.origin+(c.side : ℤ) := by
  let N : ℕ := 2^k
  let d := min (min x y) (min ((N : ℤ)-1-x) ((N : ℤ)-1-y))
  let m := max 1 d.toNat
  let j := Nat.log 2 m
  let h : ℕ := 2^j
  have hN : 0 < N := by positivity
  change x < (N : ℤ) at hx'
  change y < (N : ℤ) at hy'
  have hd : 0 ≤ d := by dsimp only [d]; omega
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hmN : m ≤ N := by
    dsimp only [m,d]
    omega
  have hh : 0 < h := by positivity
  have hhm : h ≤ m := Nat.pow_log_le_self 2 hm
  have hmhh : m < 2*h := by
    have hl := Nat.lt_pow_succ_log_self (b := 2) (by decide : 1 < 2) m
    simpa [h,j,pow_succ,Nat.mul_comm] using hl
  have hj : j ≤ k := by
    have hl : 2^j ≤ 2^k := hhm.trans hmN
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  have hdiv : h ∣ N := Nat.pow_dvd_pow 2 hj
  let c : MeshCell := ⟨((h : ℤ)*(x/(h : ℤ)),(h : ℤ)*(y/(h : ℤ))),h⟩
  have cr := rounded_layer hh hdiv hx hx' hy hy'
  change 0 ≤ clearance N c ∧ clearance N c ≤ d ∧ d < clearance N c+h ∧
    (h : ℤ) ∣ clearance N c at cr
  refine ⟨c,mem_layerCells.mpr ?_,?_⟩
  · refine ⟨⟨j,rfl⟩,hdiv,dvd_mul_right _ _,dvd_mul_right _ _,cr.1,?_⟩
    have hhi : (0 : ℤ) < (h : ℤ) := by omega
    by_cases hd0 : d = 0
    · right
      have hm1 : m = 1 := by simp [m,hd0]
      change h = 1 ∧ clearance N c = 0
      exact ⟨by omega,by omega⟩
    · have hdm : (m : ℤ) = d := by dsimp [m]; omega
      left
      apply le_antisymm
      · have hlt : clearance N c < (h : ℤ)+h := by omega
        exact aligned_close hhi cr.2.2.2 (dvd_refl _) hlt
      · apply aligned_close hhi (dvd_refl _) cr.2.2.2
        omega
  · obtain ⟨hx₁,hx₂⟩ := rounded_bounds x h (by omega)
    obtain ⟨hy₁,hy₂⟩ := rounded_bounds y h (by omega)
    change (h : ℤ)*(x/(h : ℤ)) ≤ x ∧ x+1 ≤ (h : ℤ)*(x/(h : ℤ))+h ∧
      (h : ℤ)*(y/(h : ℤ)) ≤ y ∧ y+1 ≤ (h : ℤ)*(y/(h : ℤ))+h
    omega

theorem layer_cover_bond {k : ℕ} (_hk : 1 ≤ k) {e : Bond 0}
    (he : e ∈ (⟨0,2^k⟩ : MeshCell).bonds) :
    ∃ c ∈ layerCells (2^k), e ∈ c.bonds := by
  let N : ℕ := 2^k
  have hN : 0 < N := by positivity
  obtain ⟨x,i⟩ := e
  obtain ⟨hx,hy⟩ := mem_inside_bonds.mp he
  rw [mem_cell] at hx hy
  change 0 ≤ X x ∧ X x ≤ 0+(N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ 0+(N : ℤ) at hx
  simp only [zero_add] at hx
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [tip_zero] at hy
    change 0 ≤ X x+1 ∧ X x+1 ≤ 0+(N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ 0+(N : ℤ) at hy
    obtain ⟨c,hc,hb⟩ := layer_cover_unit (k := k) (X x) (min (Y x) ((N : ℤ)-1))
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨c,hc,mem_inside_bonds.mpr ⟨?_,?_⟩⟩
    · change x ∈ c.sites
      exact mem_cell.mpr (by omega)
    · apply mem_cell.mpr
      have tx : X (Bond.tip (x,0)) = X x+1 := congrArg X (tip_zero x)
      have ty := congrArg Y (tip_zero x)
      change Y (Bond.tip (x,0)) = Y x at ty
      rw [tx,ty]
      omega
  · rw [tip_one] at hy
    change 0 ≤ X x ∧ X x ≤ 0+(N : ℤ) ∧ 0 ≤ Y x+1 ∧ Y x+1 ≤ 0+(N : ℤ) at hy
    obtain ⟨c,hc,hb⟩ := layer_cover_unit (k := k) (min (X x) ((N : ℤ)-1)) (Y x)
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨c,hc,mem_inside_bonds.mpr ⟨?_,?_⟩⟩
    · change x ∈ c.sites
      exact mem_cell.mpr (by omega)
    · apply mem_cell.mpr
      have tx := congrArg X (tip_one x)
      change X (Bond.tip (x,1)) = X x at tx
      have ty : Y (Bond.tip (x,1)) = Y x+1 := congrArg Y (tip_one x)
      rw [tx,ty]
      omega

theorem layerCell_near {N : ℕ} {c : MeshCell} (hc : LayerCell N c)
    {x : Site 0 0} (hx : x ∈ c.sites) :
    ∃ z ∈ (⟨0,N⟩ : MeshCell).boundary, siteDist x z ≤ 2*c.side := by
  have hb := hc.bounds
  have hp := hc.pos
  have hd := hc.depth_bounds hx
  have hl := hc.layer
  have hN : 0 < N := hp.trans_le hc.side_le
  have hcoords := mem_cell.mp hx
  have hin : 0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ) := by omega
  have hmin : depth N x = X x ∨ depth N x = Y x ∨
      depth N x = (N : ℤ)-X x ∨ depth N x = (N : ℤ)-Y x := by
    unfold depth
    omega
  have H (z : Site 0 0)
      (hz : 0 ≤ X z ∧ X z ≤ (N : ℤ) ∧ 0 ≤ Y z ∧ Y z ≤ (N : ℤ))
      (hb : X z = 0 ∨ X z = (N : ℤ) ∨ Y z = 0 ∨ Y z = (N : ℤ)) :
      z ∈ (⟨0,N⟩ : MeshCell).boundary := by
    rw [mem_boundary hN, mem_cell]
    change (0 ≤ X z ∧ X z ≤ 0+(N : ℤ) ∧ 0 ≤ Y z ∧ Y z ≤ 0+(N : ℤ)) ∧
      (X z = 0 ∨ X z = 0+(N : ℤ) ∨ Y z = 0 ∨ Y z = 0+(N : ℤ))
    simpa only [zero_add] using And.intro hz hb
  rcases hmin with h | h | h | h
  · refine ⟨(0,Y x),H _ (by change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (N : ℤ) ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ); omega)
      (Or.inl rfl),?_⟩
    rw [siteDist_plane]
    change (X x-0).natAbs+(Y x-Y x).natAbs ≤ _
    omega
  · refine ⟨(X x,0),H _ ?_ (Or.inr (Or.inr (Or.inl rfl))),?_⟩
    · change 0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (N : ℤ)
      omega
    · rw [siteDist_plane]
      change (X x-X x).natAbs+(Y x-0).natAbs ≤ _
      omega
  · refine ⟨((N : ℤ),Y x),H _ ?_ (Or.inr (Or.inl rfl)),?_⟩
    · change 0 ≤ (N : ℤ) ∧ (N : ℤ) ≤ N ∧ 0 ≤ Y x ∧ Y x ≤ (N : ℤ)
      omega
    · rw [siteDist_plane]
      change (X x-(N : ℤ)).natAbs+(Y x-Y x).natAbs ≤ _
      omega
  · refine ⟨(X x,(N : ℤ)),H _ ?_ (Or.inr (Or.inr (Or.inr rfl))),?_⟩
    · change 0 ≤ X x ∧ X x ≤ (N : ℤ) ∧ 0 ≤ (N : ℤ) ∧ (N : ℤ) ≤ N
      omega
    · rw [siteDist_plane]
      change (X x-X x).natAbs+(Y x-(N : ℤ)).natAbs ≤ _
      omega

theorem dyadic_dvd {a b : ℕ} (ha : ∃ i : ℕ, a = 2^i)
    (hb : ∃ j : ℕ, b = 2^j) (hab : a ≤ b) : a ∣ b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hab)

theorem LayerCell.meet_double {N : ℕ} {c d : MeshCell}
    (hc : LayerCell N c) (hd : LayerCell N d) {x : Site 0 0}
    (hx : x ∈ c.sites) (hy : x ∈ d.sites) (hlt : c.side < d.side) :
    d.side = 2*c.side ∧ depth N x = d.side := by
  have hp := hc.pos
  have hcd := dyadic_dvd hc.power hd.power hlt.le
  obtain ⟨j,hj⟩ := hcd
  have hj' : 2 ≤ j := by
    by_contra! h
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have h2 : 2*c.side ≤ d.side := by
    rw [hj, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hj'
  have hb := hc.depth_bounds hx
  have hb' := hd.depth_bounds hy
  have hl := hc.layer
  have hl' := hd.layer
  omega

private theorem same_side_interior {N : ℕ} {c d : MeshCell}
    (hc : LayerCell N c) (hd : LayerCell N d) {x : Site 0 0}
    (hx : x ∈ c.sites) (hy : x ∈ d.sites) (hb : x ∉ c.boundary)
    (hs : c.side = d.side) : c = d := by
  have hpos : (0 : ℤ) < (c.side : ℤ) := by exact_mod_cast hc.pos
  rw [mem_boundary hc.pos] at hb
  rw [mem_cell] at hx hy hb
  have hdx := hd.gridX
  have hdy := hd.gridY
  rw [← hs] at hdx hdy
  have hX : X c.origin = X d.origin :=
    le_antisymm (aligned_close hpos hc.gridX hdx (by omega))
      (aligned_close hpos hdx hc.gridX (by omega))
  have hY : Y c.origin = Y d.origin :=
    le_antisymm (aligned_close hpos hc.gridY hdy (by omega))
      (aligned_close hpos hdy hc.gridY (by omega))
  have ho : c.origin = d.origin := Prod.ext hX hY
  cases c
  cases d
  exact congrArg₂ MeshCell.mk ho hs

theorem distinct_cells_boundary {N : ℕ} {c d : MeshCell}
    (hc : LayerCell N c) (hd : LayerCell N d) (hne : c ≠ d)
    {x : Site 0 0} (hx : x ∈ c.sites) (hy : x ∈ d.sites) :
    x ∈ c.boundary := by
  by_contra hb
  have hcd := hc.interior_depth hx hb
  by_cases h : c.side = d.side
  · exact hne (same_side_interior hc hd hx hy hb h)
  rcases lt_or_gt_of_ne h with h | h
  · have := hc.meet_double hd hx hy h
    have := hc.layer
    omega
  · have := hd.meet_double hc hy hx h
    have := hc.layer
    have := hd.pos
    omega

end SigmaModel.Replace.MeshProof




