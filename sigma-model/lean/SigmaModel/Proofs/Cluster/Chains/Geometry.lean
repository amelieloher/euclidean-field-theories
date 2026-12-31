module

public import SigmaModel.Proofs.Cluster.Chains.Distance
import Mathlib.Tactic.LinearCombination

/-!
# Geometry of screening chains

`ScreenChainGeometry`, L6159–L6162 and L6186–L6188.
Scaling preserves the centred displacement on each periodic coordinate.
Each box stays within five spacings of its centre, and each site within one
spacing of any corner of its assigned cell.
-/

public section

namespace SigmaModel

open ScreenChains

private theorem scaled_valMinAbs {a S : ℕ} [NeZero a] [NeZero (a * S)]
    (hS : 0 < S) (u v : ZMod a) :
    ((↑(S * u.val) : ZMod (a * S)) - ↑(S * v.val)).valMinAbs =
      (S : ℤ) * (u - v).valMinAbs := by
  have hzero : (((u.val : ℤ) - v.val - (u - v).valMinAbs : ℤ) : ZMod a) = 0 := by
    push_cast
    simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have he : (S : ℤ) * (u.val - (v.val : ℤ)) =
      (S : ℤ) * (u - v).valMinAbs + (↑(a * S) : ℤ) * k := by
    push_cast
    linear_combination (S : ℤ) * hk
  have hcast := congrArg (fun j : ℤ => (j : ZMod (a * S))) he
  push_cast at hcast
  have hperiod : (a : ZMod (a * S)) * (S : ZMod (a * S)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  rw [hperiod, zero_mul, add_zero, mul_sub] at hcast
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨?_, ?_⟩
  · push_cast
    exact hcast
  · obtain ⟨hlo, hhi⟩ := ZMod.valMinAbs_mem_Ioc (u - v)
    have hpos : (0 : ℤ) < S := by exact_mod_cast hS
    have hlo' := mul_lt_mul_of_pos_left hlo hpos
    have hhi' := mul_le_mul_of_nonneg_left hhi hpos.le
    constructor <;> push_cast <;> nlinarith only [hlo', hhi']


private theorem vertex_distance {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S)
    (o : Site (a * S) (b * S)) (v z : Site a b) :
    siteMaxDist (screenVertex o S v) (screenVertex o S z) = S * siteMaxDist v z := by
  change max
    (((o.1 + ↑(S * v.1.val)) - (o.1 + ↑(S * z.1.val))).valMinAbs.natAbs)
    (((o.2 + ↑(S * v.2.val)) - (o.2 + ↑(S * z.2.val))).valMinAbs.natAbs) = _
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
    scaled_valMinAbs hS, scaled_valMinAbs hS]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, siteMaxDist, mul_max]

private theorem box_radius {t w S : ℕ} [NeZero t] [NeZero w] (v x : Site t w)
    (hx : x ∈ screenBox S v) : siteMaxDist x v ≤ 5 * S := by
  obtain ⟨ij, hij, hxy⟩ := Finset.mem_image.mp hx
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hx₁ : ((ij.1 - (5 * S : ℕ) : ℤ) : ZMod t) = x.1 - v.1 := by
    rw [← hxy]
    change _ = v.1 - ↑(5 * S) + ↑ij.1 - v.1
    push_cast
    ring
  have hx₂ : ((ij.2 - (5 * S : ℕ) : ℤ) : ZMod w) = x.2 - v.2 := by
    rw [← hxy]
    change _ = v.2 - ↑(5 * S) + ↑ij.2 - v.2
    push_cast
    ring
  exact max_le ((natAbs_le_of_cast _ _ hx₁).trans (by omega))
    ((natAbs_le_of_cast _ _ hx₂).trans (by omega))


private theorem scale_mod_cast (a S k : ℕ) :
    (↑(S * (k % a)) : ZMod (a * S)) = ↑(S * k) := by
  have he : S * k = (a * S) * (k / a) + S * (k % a) := by
    calc
      S * k = S * (a * (k / a) + k % a) := congrArg (S * ·) (Nat.div_add_mod k a).symm
      _ = _ := by ring
  rw [he, Nat.cast_add, Nat.cast_mul (a * S) (k / a), ZMod.natCast_self, zero_mul, zero_add]

private theorem corner_coordinate {a S : ℕ} [NeZero a] [NeZero (a * S)]
    (x o : ZMod (a * S)) (hS : 0 < S) (e : ℕ) (he : e ≤ 1) :
    (x - (o + ↑(S * ((↑((x - o).val / S) : ZMod a) + ↑e).val))).valMinAbs.natAbs ≤ S := by
  let d := (x - o).val
  have hd : (d : ZMod (a * S)) = x - o := ZMod.natCast_zmod_val _
  have hdiv : d = S * (d / S) + d % S := (Nat.div_add_mod _ _).symm
  have hrem := Nat.mod_lt d hS
  have hcast :
      ((((d % S : ℕ) : ℤ) - (S : ℤ) * e : ℤ) : ZMod (a * S)) =
      x - (o + ↑(S * ((↑(d / S) : ZMod a) + ↑e).val)) := by
    rw [← Nat.cast_add, ZMod.val_natCast, scale_mod_cast]
    have hsum := congrArg (fun j : ℕ => (j : ZMod (a * S))) hdiv
    push_cast at hsum
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
    rw [hd] at hsum
    rw [sub_add_eq_sub_sub, hsum]
    ring
  refine (natAbs_le_of_cast _ _ hcast).trans ?_
  interval_cases e <;> simp <;> omega


private theorem corner_radius {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S)
    (o x : Site (a * S) (b * S)) {v : Site a b}
    (hv : v ∈ screenCorners (screenOwner a b o S x)) :
    siteMaxDist x (screenVertex o S v) ≤ S := by
  let u := screenOwner a b o S x
  have hoffset : ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ v = u + ((i : ZMod a), (j : ZMod b)) := by
    simp only [screenCorners, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv
    · exact ⟨0, 0, by decide, by decide, by
        rw [Nat.cast_zero, Nat.cast_zero]
        change v = u + 0
        simpa [u] using hv⟩
    · exact ⟨1, 0, by decide, by decide, by simpa [u] using hv⟩
    · exact ⟨0, 1, by decide, by decide, by simpa [u] using hv⟩
    · exact ⟨1, 1, by decide, by decide, by simpa [u] using hv⟩
  obtain ⟨i, j, hi, hj, rfl⟩ := hoffset
  exact max_le (corner_coordinate x.1 o.1 hS i hi) (corner_coordinate x.2 o.2 hS j hj)


theorem ScreenChainGeometry.proof : ScreenChainGeometry.Stmt := by
  rintro a b t w S _ _ _ _ ⟨hS, _, _, rfl, rfl⟩ o
  refine ⟨vertex_distance hS o, ?_, ?_⟩
  · intro v z hvz x hx y hy
    have hx' := box_radius _ _ hx
    have hy' := box_radius _ _ hy
    have hvx := maxDist_triangle (screenVertex o S v) x (screenVertex o S z)
    rw [maxDist_comm (screenVertex o S v) x, vertex_distance hS] at hvx
    have hyz := maxDist_triangle x y (screenVertex o S z)
    have hd : S * 16 ≤ S * siteMaxDist v z := Nat.mul_le_mul_left S hvz
    omega
  · intro x y v z hv hz m hm
    have hxy : siteDist x y ≤ 2 * siteMaxDist x y := by
      unfold siteDist siteMaxDist
      omega
    refine ⟨hxy, ?_⟩
    have hx := corner_radius hS o x hv
    have hy := corner_radius hS o y hz
    have htri := maxDist_triangle x (screenVertex o S v) y
    have hmid := maxDist_triangle (screenVertex o S v) (screenVertex o S z) y
    rw [vertex_distance hS, maxDist_comm (screenVertex o S z) y] at hmid
    have hmul : S * siteMaxDist v z ≤ S * (2 * m) := Nat.mul_le_mul_left S hm
    calc
      siteDist x y ≤ 2 * (S + S * (2 * m) + S) := by omega
      _ = 4 * (m + 1) * S := by ring

end SigmaModel
