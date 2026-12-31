module

public import SigmaModel.Proofs.Del.RefinementEstimates.CellGeometry
import SigmaModel.Proofs.Del.RefinementEstimates.Parent
import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# DelRefinementEstimates: values at two successive meshes
The coarse parent of each fine corner stays within a bounded distance of the coarse
cell. This yields the value increment of P2:L4461.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

private theorem modular_distance_le {R : ℕ} [NeZero R] (o : ZMod R) (a b : ℤ) :
    ((o+(a : ZMod R))-(o+(b : ZMod R))).valMinAbs.natAbs ≤ (a-b).natAbs := by
  let x := (o+(a : ZMod R))-(o+(b : ZMod R))
  have hx : ((a-b : ℤ) : ZMod R) = x := by dsimp [x]; push_cast; ring
  exact ZMod.natAbs_min_of_le_div_two R _ _ ((ZMod.coe_valMinAbs x).trans hx.symm)
    (ZMod.natAbs_valMinAbs_le x)

private theorem floor_distance_from_real {p : ℤ} {x : ℝ} (hp : |(p : ℝ)-x| ≤ 4) :
    (p-⌊x⌋).natAbs ≤ 5 := by
  have h : |(p : ℝ)-⌊x⌋| ≤ 5 := by
    rw [abs_le] at hp ⊢
    have hf := Int.floor_le x
    have hh := Int.lt_floor_add_one x
    constructor <;> linarith only [hp.1, hp.2, hf, hh]
  have h' : |p-⌊x⌋| ≤ (5 : ℤ) := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

/-- The parent site of every fine corner is within ten steps of the coarse floor site. -/
theorem parent_near_meshIndex {g : Grid} (hG : g.Legal) (o : g.Y)
    {h : ℝ} (hh : 0 < h) (z : E2)
    (hroom : ∀ i, |z i/h|+2 ≤ g.L*g.coarse) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    siteDist (g.index (meshSite (refineCorner g o) (meshIndex h z+((a : ℤ),(b : ℤ)))))
      (meshSite o (meshIndex (h*g.L) z)) ≤ 10 := by
  obtain ⟨p₀, hp₀, h₀⟩ := parent_coord_near_point hG o.1 hh (z := z 0) ha (hroom 0)
  obtain ⟨p₁, hp₁, h₁⟩ := parent_coord_near_point hG o.2 hh (z := z 1) hb (hroom 1)
  have hx : g.index (meshSite (refineCorner g o) (meshIndex h z+((a : ℤ),(b : ℤ)))) =
      (o.1+(p₀ : ZMod g.coarse),o.2+(p₁ : ZMod g.coarse)) := by
    apply Prod.ext
    · dsimp [meshSite, meshIndex, refineCorner, Grid.index] at hp₀ ⊢
      simpa only [Int.cast_add, Int.cast_natCast, add_assoc] using hp₀.symm
    · dsimp [meshSite, meshIndex, refineCorner, Grid.index] at hp₁ ⊢
      simpa only [Int.cast_add, Int.cast_natCast, add_assoc] using hp₁.symm
  rw [hx]
  unfold siteDist
  dsimp only [meshSite, meshIndex, Prod.fst_add, Prod.snd_add]
  have hd₀ := (modular_distance_le o.1 p₀ ⌊z 0/(h*g.L)⌋).trans (floor_distance_from_real h₀)
  have hd₁ := (modular_distance_le o.2 p₁ ⌊z 1/(h*g.L)⌋).trans (floor_distance_from_real h₁)
  omega

private theorem coarse_corner_distance {R : ℕ} [NeZero R] (o : Site R R) (p : ℤ × ℤ)
    {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    siteDist (meshSite o (p+((a : ℤ),(b : ℤ)))) (meshSite o p) ≤ 2 := by
  simp only [meshSite, siteDist, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_natCast,
    ← add_assoc, add_sub_cancel_left]
  have h (k : ℕ) : ((k : ZMod R).valMinAbs.natAbs) ≤ k := by
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      ZMod.natAbs_min_of_le_div_two R ((k : ZMod R).valMinAbs) (k : ℤ)
        (by rw [ZMod.coe_valMinAbs, Int.cast_natCast]) (ZMod.natAbs_valMinAbs_le _)
  have h₀ := h a
  have h₁ := h b
  omega

private theorem meshField_near_const (h : ℝ) (u : ℤ × ℤ → Amb 3) (z : E2)
    (v : Amb 3) {E : ℝ}
    (hu : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → ‖u (meshIndex h z+((a : ℤ),(b : ℤ)))-v‖ ≤ E) :
    ‖meshField h u z-v‖ ≤ 4*E := by
  nth_rw 1 [← meshField_const h v z, ← meshField_sub]
  have h := meshField_norm_le h (fun p => u p-v) z
  dsimp only at h
  have h0 := hu 0 0 (by decide) (by decide)
  have h1 := hu 1 0 (by decide) (by decide)
  have h2 := hu 0 1 (by decide) (by decide)
  have h3 := hu 1 1 (by decide) (by decide)
  simp only [Nat.cast_zero, Nat.cast_one,
    show ((0,0) : ℤ × ℤ) = 0 from rfl, add_zero] at h0 h1 h2 h3
  linarith only [h,h0,h1,h2,h3]

/-- The fine and coarse interpolants are close wherever the fine nodes are close to
their parent spins and the coarse patch has the chord bound. -/
theorem adjacent_values {g : Grid} (hG : g.Legal) (o : g.Y) {h : ℝ} (hh : 0 < h)
    (z : E2) (u : Config g.X 3) (v V : Config g.Y 3) {d E : ℝ}
    (hroom : ∀ i, |z i/h|+2 ≤ g.L*g.coarse)
    (hV : ∀ e : Bond g.coarse, chord V e ≤ d)
    (hf : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
      let x := meshSite (refineCorner g o) (meshIndex h z+((a : ℤ),(b : ℤ)))
      ‖(u x : Amb 3)-V (g.index x)‖ ≤ E)
    (hc : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
      let y := meshSite o (meshIndex (h*g.L) z+((a : ℤ),(b : ℤ)))
      v y = V y) :
    ‖affineField h (refineCorner g o) u z-affineField (h*g.L) o v z‖ ≤ 4*E+48*d := by
  let y := meshSite o (meshIndex (h*g.L) z)
  let e : Amb 3 := V y
  have hfine := meshField_near_const h (fun p => (u (meshSite (refineCorner g o) p) : Amb 3))
    z e (E := E+10*d) ?_
  · have hcoarse := meshField_near_const (h*g.L) (fun p => (v (meshSite o p) : Amb 3))
      z e (E := 2*d) ?_
    · rw [show meshField h (fun p => (u (meshSite (refineCorner g o) p) : Amb 3)) =
        affineField h (refineCorner g o) u from meshField_eq_affineField ..] at hfine
      rw [show meshField (h*g.L) (fun p => (v (meshSite o p) : Amb 3)) =
        affineField (h*g.L) o v from meshField_eq_affineField ..] at hcoarse
      have h := dist_triangle (affineField h (refineCorner g o) u z) e
        (affineField (h*g.L) o v z)
      simp only [dist_eq_norm, norm_sub_rev e] at h
      linarith only [h,hfine,hcoarse]
    · intro a b ha hb
      rw [hc a b ha hb]
      have hp := CompactMargins.chord_path V hV
        (meshSite o (meshIndex (h*g.L) z+((a : ℤ),(b : ℤ)))) y
      have hd := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (coarse_corner_distance o (meshIndex (h*g.L) z) ha hb))
        ((norm_nonneg _).trans (hV (y,0)))
      exact hp.trans hd
  · intro a b ha hb
    let x := meshSite (refineCorner g o) (meshIndex h z+((a : ℤ),(b : ℤ)))
    have h := dist_triangle (u x : Amb 3) (V (g.index x) : Amb 3) (V y : Amb 3)
    simp only [dist_eq_norm] at h
    have hv := CompactMargins.chord_path V hV (g.index x) y
    have hd := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (parent_near_meshIndex hG o hh z hroom ha hb))
      ((norm_nonneg _).trans (hV (y,0)))
    exact h.trans (add_le_add (hf a b ha hb) (hv.trans hd))

end SigmaModel.DelRefinementEstimates

