module

public import SigmaModel.Proofs.Cluster.Routing.GridRouting
public import SigmaModel.Proofs.Cluster.Grid.LabelAction
import Mathlib.Tactic.FinCases

/-!
# Support of ScreenHomotopy
The radius-two support in L6153 and the zero prescription on the inner boundary in L6155.
-/

public section

namespace SigmaModel.ScreenRouting

variable {a b t w S : ℕ}

theorem maxDist_comm (x y : Site t w) : siteMaxDist x y = siteMaxDist y x := by
  unfold siteMaxDist
  rw [← ZMod.natAbs_valMinAbs_neg (x.1 - y.1),
    ← ZMod.natAbs_valMinAbs_neg (x.2 - y.2), neg_sub, neg_sub]

theorem maxDist_triangle (x y z : Site t w) :
    siteMaxDist x z ≤ siteMaxDist x y + siteMaxDist y z := by
  have h {n : ℕ} (a b c : ZMod n) :
      (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
    rw [← sub_add_sub_cancel a b c]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  unfold siteMaxDist
  exact max_le ((h _ _ _).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..)))
    ((h _ _ _).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..)))

theorem maxDist_le_dist (x y : Site t w) : siteMaxDist x y ≤ siteDist x y := by
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

private theorem cast_abs_bound {n : ℕ} [NeZero n] (z : ℤ) :
    (z : ZMod n).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private def scaled (a S : ℕ) (u : ZMod a) : ZMod (a * S) := ↑(S * u.val)

private theorem scaled_cast [NeZero a] (z : ℤ) :
    scaled a S (z : ZMod a) = ↑((S : ℤ) * z) := by
  unfold scaled
  rw [← Int.cast_natCast, Nat.cast_mul, ZMod.val_intCast, ← sub_eq_zero, ← Int.cast_sub]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨-(z / a), ?_⟩
  rw [Nat.cast_mul]
  have h := Int.emod_add_ediv_mul z a
  linear_combination (S : ℤ) * h

private theorem scaled_sub [NeZero a] (x y : ZMod a) :
    scaled a S x - scaled a S y = scaled a S (x - y) := by
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, ← Int.cast_sub,
    scaled_cast, scaled_cast, scaled_cast]
  push_cast
  ring

private theorem scaled_add_one [NeZero a] (x : ZMod a) :
    scaled a S (x + 1) = scaled a S x + ↑S := by
  rw [← ZMod.coe_valMinAbs x, ← Int.cast_one, ← Int.cast_add, scaled_cast, scaled_cast]
  push_cast
  ring

private theorem vertex_dist [NeZero a] [NeZero b] [NeZero (a * S)] [NeZero (b * S)]
    (o : Site (a * S) (b * S)) (v z : Site a b) :
    siteMaxDist (screenVertex o S v) (screenVertex o S z) ≤ S * siteMaxDist v z := by
  have h {n : ℕ} [NeZero n] [NeZero (n * S)] (x y : ZMod n) :
      (scaled n S x - scaled n S y).valMinAbs.natAbs ≤ S * (x - y).valMinAbs.natAbs := by
    rw [scaled_sub]
    conv_lhs => rw [← ZMod.coe_valMinAbs (x - y), scaled_cast]
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      cast_abs_bound (n := n * S) ((S : ℤ) * (x - y).valMinAbs)
  unfold siteMaxDist
  change max ((o.1 + scaled a S v.1) - (o.1 + scaled a S z.1)).valMinAbs.natAbs
    ((o.2 + scaled b S v.2) - (o.2 + scaled b S z.2)).valMinAbs.natAbs ≤ _
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  exact max_le ((h _ _).trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    ((h _ _).trans (Nat.mul_le_mul_left _ (le_max_right ..)))

private theorem owner_coord [NeZero a] [NeZero (a * S)] (hS : 0 < S)
    (u : ZMod (a * S)) : u - scaled a S (↑(u.val / S)) = ↑(u.val % S) := by
  have hq := (Nat.div_lt_iff_lt_mul hS).mpr (ZMod.val_lt u)
  unfold scaled
  rw [ZMod.val_natCast_of_lt hq]
  have hu := congrArg (fun n : ℕ => (n : ZMod (a * S))) (Nat.mod_add_div u.val S)
  push_cast at hu ⊢
  rw [ZMod.natCast_zmod_val] at hu
  exact sub_eq_iff_eq_add.mpr hu.symm

private theorem owner_corner_dist [NeZero a] [NeZero b] [NeZero (a * S)] [NeZero (b * S)]
    (hS : 0 < S) (o x : Site (a * S) (b * S)) (z : Site a b)
    (hz : z ∈ screenCorners (screenOwner a b o S x)) :
    siteMaxDist x (screenVertex o S z) ≤ S := by
  have h {n : ℕ} [NeZero n] [NeZero (n * S)] (u : ZMod (n * S)) (i : Bool) :
      (u - scaled n S (↑(u.val / S) + if i then 1 else 0)).valMinAbs.natAbs ≤ S := by
    cases i
    · simp only [Bool.false_eq_true, ite_false, add_zero, owner_coord hS]
      rw [← Int.cast_natCast]
      exact (cast_abs_bound _).trans
        (by simpa only [Int.natAbs_natCast] using (Nat.mod_lt u.val hS).le)
    · simp only [ite_true, scaled_add_one, sub_add_eq_sub_sub, owner_coord hS]
      have he : (↑(u.val % S) : ZMod (n * S)) - ↑S = ↑(((u.val % S : ℕ) : ℤ) - S) := by
        simp only [Int.cast_sub, Int.cast_natCast]
      rw [he]
      exact (cast_abs_bound _).trans (by have := Nat.mod_lt u.val hS; omega)
  have key (i j : Bool) :
      siteMaxDist x (screenVertex o S
        (screenOwner a b o S x + (if i then 1 else 0, if j then 1 else 0))) ≤ S := by
    unfold siteMaxDist
    apply max_le
    · simpa only [screenVertex, screenOwner, Prod.fst_add, sub_add_eq_sub_sub, scaled] using
        h (x.1 - o.1) i
    · simpa only [screenVertex, screenOwner, Prod.snd_add, sub_add_eq_sub_sub, scaled] using
        h (x.2 - o.2) j
  simp only [screenCorners, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · simpa [show ((0, 0) : Site a b) = 0 by rfl] using key false false
  · simpa using key true false
  · simpa using key false true
  · simpa using key true true

theorem relative_eq_one_of_far [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hT : ScreeningTorus a b S t w) (o x : Site t w) (v : Site a b)
    (old new : ScreenLabels (Site a b)) (h : screenAgreesOff (screenUnitBall v) old new)
    (hx : 2 * S < siteMaxDist x (screenVertex o S v)) :
    screenRelativeArc o S old new x = 1 := by
  obtain ⟨hS, _, _, rfl, rfl⟩ := hT
  have hc (z : Site a b) (hz : z ∈ screenCorners (screenOwner a b o S x)) :
      old z = new z := by
    apply h
    intro hball
    have hdist : siteMaxDist v z ≤ 1 := by simpa [screenUnitBall] using hball
    rw [maxDist_comm] at hdist
    have h₁ := owner_corner_dist hS o x z hz
    have h₂ := (vertex_dist (S := S) o z v).trans (Nat.mul_le_mul_left S hdist)
    have h₃ := maxDist_triangle x (screenVertex o S z) (screenVertex o S v)
    omega
  let z := screenOwner a b o S x
  have h₀ := hc z (by simp [screenCorners, z])
  have h₁ := hc (z + (1, 0)) (by simp [screenCorners, z])
  have h₂ := hc (z + (0, 1)) (by simp [screenCorners, z])
  rw [screenRelativeArc]
  have he : screenArcAt o S old x = screenArcAt o S new x := by
    change old (screenOwner a b o S x) = _ at h₀
    change old (screenOwner a b o S x + (1, 0)) = _ at h₁
    change old (screenOwner a b o S x + (0, 1)) = _ at h₂
    simp only [screenArcAt, h₀, h₁, h₂, z]
  rw [he, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  have hn : ‖screenArcAt o S new x‖ = 1 := by
    unfold screenArcAt
    dsimp only
    split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _
  simp [hn]

private theorem square_contains_of_close (hS : 0 < S) (o x : Site t w)
    (h : siteMaxDist x o ≤ 3 * S + 1) : x ∈ screenBox S o := by
  let d₁ : ℤ := (x.1 - o.1).valMinAbs + 5 * S
  let d₂ : ℤ := (x.2 - o.2).valMinAbs + 5 * S
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  have h₁' : 0 ≤ d₁ ∧ d₁.toNat < 10 * S := by dsimp [d₁]; omega
  have h₂' : 0 ≤ d₂ ∧ d₂.toNat < 10 * S := by dsimp [d₂]; omega
  refine Finset.mem_image.mpr ⟨(d₁.toNat, d₂.toNat), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr h₁'.2, Finset.mem_range.mpr h₂'.2⟩, ?_⟩
  apply Prod.ext
  · change o.1 - ↑(5 * S) + ↑d₁.toNat = x.1
    rw [← Int.cast_natCast d₁.toNat, Int.toNat_of_nonneg h₁'.1]
    simp only [d₁, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    abel
  · change o.2 - ↑(5 * S) + ↑d₂.toNat = x.2
    rw [← Int.cast_natCast d₂.toNat, Int.toNat_of_nonneg h₂'.1]
    simp only [d₂, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    abel

theorem boundary_far (hS : 0 < S) {o y : Site t w}
    (hy : y ∈ screenInnerBoundary (screenBox S o)) : 3 * S < siteMaxDist y o := by
  by_contra! hc
  obtain ⟨_, i, hi⟩ := hy
  have hp : siteDist y (y + step t w i) ≤ 1 := Bg.PathGeometry.dist_step_le (y, i)
  have hm : siteDist (y - step t w i) (y - step t w i + step t w i) ≤ 1 :=
    Bg.PathGeometry.dist_step_le (y - step t w i, i)
  rw [sub_add_cancel] at hm
  rw [Bg.PathGeometry.dist_comm] at hp
  rcases hi with hi | hi
  · exact hi (square_contains_of_close hS o _
      ((maxDist_triangle _ y o).trans (by
        have := (maxDist_le_dist _ _).trans hp
        omega)))
  · exact hi (square_contains_of_close hS o _
      ((maxDist_triangle _ y o).trans (by
        have := (maxDist_le_dist _ _).trans hm
        omega)))

end SigmaModel.ScreenRouting
