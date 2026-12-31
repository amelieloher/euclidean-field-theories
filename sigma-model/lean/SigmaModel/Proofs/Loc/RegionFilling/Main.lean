module

public import SigmaModel.Statements.Loc.RegionTree
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Linarith

/-!
# LocRegionFilling (L2819–L2825, L2878–L2884)

The perturbation bound keeps every unmarked bond short. Shortest paths give the
boundary data for the filling, and separation makes the simultaneous updates local.
-/

public section

namespace SigmaModel

open Bg Bg.PathGeometry ObsLoads

variable {G : Type} [AddCommGroup G] {n : ℕ} {T : Periods G}

private theorem chord_le_of_unmarked [Fintype G] {base q : Config G n} {ε u : ℝ}
    (hnear : LocRegionNear base q ε u) {e : EdgeOf G} (he : e ∉ locMarks T base ε u) :
    ‖T.diff q e‖ ≤ 3 * (ε * u) / 4 := by
  have hbase : ‖T.diff base e‖ ≤ ε * u / 2 := by
    classical
    exact le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have htip := hnear (T.tip e)
  have hstart := hnear e.1
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (q (T.tip e) : Amb n) (base (T.tip e))
    (q e.1)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (base (T.tip e) : Amb n) (base e.1)
    (q e.1)
  rw [norm_sub_rev (base e.1 : Amb n) (q e.1)] at h₂
  unfold Periods.diff at hbase ⊢
  linarith

private theorem graphDist_tip_le (T : Periods G) (e : EdgeOf G) :
    T.graphDist e.1 (T.tip e) ≤ 1 := by
  rw [← stepNorm_unit e.2]
  exact graphDist_le T (z := unitStep e.2) (by simp [Periods.tip, Periods.step])

private theorem graphDist_le_of_adj {x y : G} (h : T.Adj x y) :
    T.graphDist x y ≤ 1 := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact graphDist_tip_le T (x, i)
  · rw [graphDist_symm T]
    exact graphDist_tip_le T (y, i)

private theorem boundary_avoids_regions {A : Finset (Finset G)} {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {a : Finset G} (ha : a ∈ A) {x : G} (hx : x ∈ T.locBoundary a) :
    ∀ b ∈ A, x ∉ b := by
  obtain ⟨hxa, y, hy, hxy⟩ := hx
  intro b hb hxb
  have hba : b ≠ a := by
    rintro rfl
    exact hxa hxb
  have hfar := hsep b hb a ha hba x hxb y hy
  have hclose := graphDist_le_of_adj hxy
  omega

private theorem mark_start_ball_subset [Fintype G] {I : Finset (EdgeOf G)} {m : ℕ}
    {e : EdgeOf G} (he : e ∈ I) :
    ∃ a ∈ locRegions T I m, ∀ x, T.graphDist x e.1 ≤ m → x ∈ a := by
  classical
  let a := Finset.univ.filter fun x =>
    ∃ f ∈ locMarkComponent T I m e, min (T.graphDist x f.1) (T.graphDist x (T.tip f)) ≤ m
  refine ⟨a, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
  have hcomp : e ∈ locMarkComponent T I m e :=
    Finset.mem_filter.mpr ⟨he, he, Relation.ReflTransGen.refl⟩
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hcomp, (min_le_left _ _).trans hx⟩

private theorem rect_graphDist_eq {t w : ℕ} (x y : Site t w) :
    (Periods.square t w).graphDist x y = siteDist x y := by
  apply le_antisymm
  · rw [dist_centered]
    exact graphDist_le (Periods.square t w) (z := centeredSite (y - x)) (reduce_centered _)
  · obtain ⟨z, hz, hnorm⟩ := graphDist_witness (Periods.square t w) x y
    rw [← hnorm]
    exact dist_le_of_reduce x y z hz

private theorem rect_step_eq {t w : ℕ} (i : Fin 2) :
    (Periods.square t w).step i = step t w i := by
  fin_cases i <;> simp [Periods.step, Periods.square, unitStep, step]

private theorem path_start_in_ball {t w m : ℕ} {x y : Site t w}
    (hxy : (Periods.square t w).graphDist x y ≤ m)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    (Periods.square t w).graphDist x (pathBond x y j).1 ≤ m := by
  have hlen := path_length x y
  rw [rect_graphDist_eq] at hxy ⊢
  have hv := bond_vertices x y j
  dsimp only at hv
  split at hv
  · rw [hv.1, dist_vertex x y j.isLt.le]
    omega
  · rw [hv.1, dist_vertex x y (Nat.succ_le_of_lt j.isLt)]
    omega

private theorem chord_le_of_short_path {t w m : ℕ} [NeZero t] [NeZero w]
    {base q : Config (Site t w) n} {ε u : ℝ} (hεu : 0 ≤ ε * u)
    (hnear : LocRegionNear base q ε u) {x y : Site t w}
    (hx : ∀ a ∈ locRegions (Periods.square t w) (locMarks (Periods.square t w) base ε u) m,
      x ∉ a)
    (hxy : (Periods.square t w).graphDist x y ≤ m) :
    ‖(q x : Amb n) - q y‖ ≤ ε * u * (Periods.square t w).graphDist x y := by
  let T := Periods.square t w
  let l := (coordinatePath (centeredSite (y - x))).length
  let f : Site t w → Amb n := fun z => q z
  have hlen : l = T.graphDist x y := (path_length x y).trans (rect_graphDist_eq x y).symm
  calc
    ‖(q x : Amb n) - q y‖ = ‖∑ j : Fin l, pathIncrement f x y j‖ := by
      rw [sum_pathIncrement, norm_sub_rev]
    _ ≤ ∑ j : Fin l, ‖pathIncrement f x y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin l, ε * u := by
      apply Finset.sum_le_sum
      intro j _
      let e := pathBond x y j
      have he : e ∉ locMarks T base ε u := by
        intro he
        obtain ⟨a, ha, hball⟩ := mark_start_ball_subset he (m := m)
        exact hx a ha (hball x (path_start_in_ball hxy j))
      have hchord : ‖T.diff q e‖ ≤ ε * u :=
        (chord_le_of_unmarked hnear he).trans (by linarith)
      simp only [pathIncrement]
      have hed : f (e.1 + step t w e.2) - f e.1 = T.diff q e := by
        simp only [Periods.diff, Periods.tip, T, rect_step_eq, f]
      change ‖(if _ then f (e.1 + step t w e.2) - f e.1 else
        -(f (e.1 + step t w e.2) - f e.1))‖ ≤ _
      rw [hed]
      split <;> simpa only [norm_neg] using hchord
    _ = ε * u * T.graphDist x y := by simp [nsmul_eq_mul, hlen, mul_comm]

private theorem boundary_chord_le {t w m : ℕ} [NeZero t] [NeZero w]
    {base q : Config (Site t w) n} {ε u : ℝ} (hεu : 0 ≤ ε * u) (hscale : 4 ≤ ε * u * m)
    (hnear : LocRegionNear base q ε u) {x y : Site t w}
    (hx : ∀ a ∈ locRegions (Periods.square t w) (locMarks (Periods.square t w) base ε u) m,
      x ∉ a) :
    ‖(q x : Amb n) - q y‖ ≤ ε * u * (Periods.square t w).graphDist x y := by
  let d := (Periods.square t w).graphDist x y
  by_cases h : 2 * d ≤ m
  · exact chord_le_of_short_path hεu hnear hx (show d ≤ m by omega)
  · have hfar : (m : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast (show m ≤ 2 * d by omega)
    have hbudget := mul_le_mul_of_nonneg_left hfar hεu
    have hnorm (z : Site t w) : ‖(q z : Amb n)‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (q z).property
    calc
      ‖(q x : Amb n) - q y‖ ≤ ‖(q x : Amb n)‖ + ‖(q y : Amb n)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, hnorm, one_add_one_eq_two]
      _ ≤ ε * u * (d : ℝ) := by nlinarith only [hscale, hbudget]

omit [AddCommGroup G] in
private theorem fillOutside_apply (fill : Finset G → Config G n → Config G n)
    (R : List (Finset G)) (q : Config G n) (x : G) (v : Sph n)
    (hfill : ∀ a ∈ R, x ∈ a → fill a q x = v)
    (hdefault : (∀ a ∈ R, x ∉ a) → q x = v) :
    locFillOutside fill R q x = v := by
  classical
  let update := fun (p : Config G n) (a : Finset G) (y : G) =>
    if y ∈ a then fill a q y else p y
  change R.foldl update q x = v
  suffices ∀ (p : Config G n), ((∀ a ∈ R, x ∉ a) → p x = v) → R.foldl update p x = v
    from this q hdefault
  clear hdefault
  induction R with
  | nil =>
    intro p hp
    exact hp (by simp)
  | cons a R ih =>
    intro p hp
    rw [List.foldl_cons]
    apply ih (fun b hb => hfill b (List.mem_cons_of_mem a hb))
    intro hnone
    change (if x ∈ a then fill a q x else p x) = v
    split
    · rename_i hxa
      exact hfill a List.mem_cons_self hxa
    · rename_i hxa
      apply hp
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hxa
      · exact hnone b hb

private theorem bond_meets_unique_region {A : Finset (Finset G)} {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {a b : Finset G} (ha : a ∈ A) (hb : b ∈ A) {e : EdgeOf G}
    (hea : e.1 ∈ a ∨ T.tip e ∈ a) (heb : e.1 ∈ b ∨ T.tip e ∈ b) : b = a := by
  by_contra hba
  have hclose : ∃ x ∈ b, ∃ y ∈ a, T.graphDist x y ≤ 1 := by
    rcases heb with hx | hx <;> rcases hea with hy | hy
    · exact ⟨_, hx, _, hy, by simp [graphDist_self]⟩
    · exact ⟨_, hx, _, hy, graphDist_tip_le T e⟩
    · exact ⟨_, hx, _, hy, by rw [graphDist_symm T]; exact graphDist_tip_le T e⟩
    · exact ⟨_, hx, _, hy, by simp [graphDist_self]⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hclose
  have hfar := hsep b hb a ha hba x hx y hy
  omega

private theorem diff_fillOutside_of_meets {A : Finset (Finset G)} {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {q : Config G n} {u : ℝ} {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, T.IsShortFilling a u q (fill a q))
    {R : List (Finset G)} (hRA : ∀ b ∈ R, b ∈ A) {a : Finset G} (ha : a ∈ R)
    {e : EdgeOf G} (hea : e.1 ∈ a ∨ T.tip e ∈ a) :
    T.diff (locFillOutside fill R q) e = T.diff (fill a q) e := by
  have hsame (x : G) (hx : x = e.1 ∨ x = T.tip e) :
      locFillOutside fill R q x = fill a q x := by
    apply fillOutside_apply
    · intro b hb hxb
      have heb : e.1 ∈ b ∨ T.tip e ∈ b := by
        rcases hx with rfl | rfl
        · exact Or.inl hxb
        · exact Or.inr hxb
      rw [bond_meets_unique_region hm hsep (hRA a ha) (hRA b hb) hea heb]
    · intro hnone
      exact ((hfill a (hRA a ha)).1 (hnone a ha)).symm
  simp only [Periods.diff, hsame e.1 (Or.inl rfl), hsame (T.tip e) (Or.inr rfl)]

private theorem long_iff_retained {A : Finset (Finset G)} {m : ℕ} (hm : 1 ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ a, ∀ y ∈ b, 3 * m < T.graphDist x y)
    {q : Config G n} {u : ℝ} (hu : 0 < u)
    (hlong : ∀ e, u < ‖T.diff q e‖ → ∃ a ∈ A, e.1 ∈ a ∧ T.tip e ∈ a)
    {fill : Finset G → Config G n → Config G n}
    (hfill : ∀ a ∈ A, T.IsShortFilling a u q (fill a q))
    {S : Finset (Finset G)} (hS : S ⊆ A) {R : List (Finset G)}
    (hR : ∀ a, a ∈ R ↔ a ∈ A ∧ a ∉ S) (e : EdgeOf G) :
    u < ‖T.diff (locFillOutside fill R q) e‖ ↔
      u < ‖T.diff q e‖ ∧ ∃ a ∈ S, e.1 ∈ a ∧ T.tip e ∈ a := by
  by_cases hmeet : ∃ a ∈ R, e.1 ∈ a ∨ T.tip e ∈ a
  · obtain ⟨a, haR, hea⟩ := hmeet
    obtain ⟨ha, hnotS⟩ := (hR a).mp haR
    rw [diff_fillOutside_of_meets hm hsep hfill (fun b hb => ((hR b).mp hb).1) haR hea]
    have hshort := (hfill a ha).2 e hea
    refine iff_of_false (by linarith) ?_
    rintro ⟨_, b, hb, hbase, _⟩
    have hba := bond_meets_unique_region hm hsep ha (hS hb) hea (Or.inl hbase)
    exact hnotS (hba ▸ hb)
  · have hsame (x : G) (hx : x = e.1 ∨ x = T.tip e) : locFillOutside fill R q x = q x := by
      apply fillOutside_apply
      · intro b hb hxb
        exfalso
        apply hmeet
        rcases hx with rfl | rfl
        · exact ⟨b, hb, Or.inl hxb⟩
        · exact ⟨b, hb, Or.inr hxb⟩
      · exact fun _ => rfl
    have hd : T.diff (locFillOutside fill R q) e = T.diff q e := by
      simp only [Periods.diff, hsame e.1 (Or.inl rfl), hsame (T.tip e) (Or.inr rfl)]
    rw [hd]
    refine ⟨fun he => ⟨he, ?_⟩, And.left⟩
    obtain ⟨a, ha, hbase, htip⟩ := hlong e he
    refine ⟨a, ?_, hbase, htip⟩
    by_contra hnotS
    exact hmeet ⟨a, (hR a).mpr ⟨ha, hnotS⟩, Or.inl hbase⟩

theorem LocRegionFilling.proof_of (hGeometry : LocRegionGeometry.Stmt) (hFill : LocFill.Stmt) :
    LocRegionFilling.Stmt := by
  classical
  intro n hn
  obtain ⟨ε₀, hε₀, hselect⟩ := hFill n hn
  obtain ⟨_, _, hregions⟩ := hGeometry
  refine ⟨ε₀, hε₀, ?_⟩
  intro t w m _ _ ht hw hm ε u hε hεle hεone hu hscale hperiod T base A
  have hselect' (a : Finset (Site t w)) := hselect t w ht hw ε u hε hεle hu hperiod a
  choose fill hmeas hdep hgood using hselect'
  have hgeom := hregions T (locMarks T base ε u) m hm
  refine ⟨fill, fun a _ => ⟨hmeas a, hdep a⟩, ?_⟩
  intro q hnear
  have hεu := mul_pos hε hu
  have hshort : ∀ a ∈ A, T.IsShortFilling a u q (fill a q) := by
    intro a ha
    apply hgood a q
    intro x hx y _
    exact boundary_chord_le hεu.le hscale hnear
      (boundary_avoids_regions hm hgeom.2.1 ha hx)
  refine ⟨hshort, ?_⟩
  intro S hS R hR e
  refine long_iff_retained hm hgeom.2.1 hu ?_ hshort hS hR e
  intro f hf
  apply hgeom.2.2 f
  by_contra hfmark
  have hchord := chord_le_of_unmarked hnear hfmark
  have hcut := mul_le_mul_of_nonneg_right hεone hu.le
  rw [one_mul] at hcut
  linarith

end SigmaModel
