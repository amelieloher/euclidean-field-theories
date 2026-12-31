module

public import SigmaModel.Proofs.Mass.TestScore.LogProfile
public import SigmaModel.Proofs.Screen.HoleLabel.Geometry
public import SigmaModel.Proofs.Screen.PairScore.ProfileEnergy
import Mathlib.Tactic.Linarith

/-! The embedded logarithmic rotation box at L6300 and L6313. -/

public section

namespace SigmaModel.MassTestScore

open ScreenRouting ScreenPairScore ScreenHoleLabelEnergy

private noncomputable def radius {R : ℕ} (o : Site R R) (ell : ℕ) (x : Site R R) : ℝ :=
  max |((x.1-o.1).valMinAbs : ℝ) - ((ell : ℝ)-1)/2|
    |((x.2-o.2).valMinAbs : ℝ) - ((ell : ℝ)-1)/2|

private theorem radius_compare {R ell : ℕ} (he : 1 ≤ ell) (o x : Site R R) :
    |radius o ell x - (siteMaxDist o x : ℝ)| ≤ ((ell : ℝ)-1)/2 := by
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  rw [maxDist_comm o x]
  unfold radius siteMaxDist
  push_cast
  simp only [Nat.cast_natAbs, Int.cast_abs]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  all_goals
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith : 0 ≤ ((ell : ℝ)-1)/2)]

private theorem coord_bounds {ell M : ℕ} (he : 1 ≤ ell) (hM : 64*ell ≤ M)
    (z : ℤ) (hz : |(z : ℝ)-((ell : ℝ)-1)/2| ≤ (M : ℝ)/4+1) :
    0 ≤ z + ((M-ell)/2 : ℕ) ∧ z + ((M-ell)/2 : ℕ) < M := by
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  have hsub : ell ≤ M := by omega
  have hD : (2 : ℝ)*((M-ell)/2 : ℕ) ≤ (M : ℝ)-ell := by
    exact_mod_cast (show 2*((M-ell)/2) ≤ M-ell by omega)
  have hD' : (M : ℝ)-ell ≤ 2*((M-ell)/2 : ℕ)+1 := by
    exact_mod_cast (show M-ell ≤ 2*((M-ell)/2)+1 by omega)
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  constructor
  · have h : (0 : ℝ) ≤ ((z + ((M-ell)/2 : ℕ) : ℤ) : ℝ) := by
      simp only [Int.cast_add, Int.cast_natCast]
      linarith
    exact_mod_cast h
  · have h : ((z + ((M-ell)/2 : ℕ) : ℤ) : ℝ) < M := by
      simp only [Int.cast_add, Int.cast_natCast]
      linarith
    exact_mod_cast h

private theorem near_mem {R ell M : ℕ} (he : 1 ≤ ell) (hM : 64*ell ≤ M)
    (o x : Site R R) (hx : radius o ell x ≤ (M : ℝ)/4+1) :
    x ∈ massRotationBox o ell M := by
  let d := (M-ell)/2
  let i := (x.1-o.1).valMinAbs + (d : ℤ)
  let j := (x.2-o.2).valMinAbs + (d : ℤ)
  have hi := coord_bounds he hM _ ((le_max_left _ _).trans hx)
  have hj := coord_bounds he hM _ ((le_max_right _ _).trans hx)
  unfold massRotationBox square
  apply Finset.mem_image.mpr
  refine ⟨(i.toNat,j.toNat), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp [i,d]; omega),
      Finset.mem_range.mpr (by dsimp [j,d]; omega)⟩, ?_⟩
  have hi' : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi.1
  have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj.1
  have hci : (i.toNat : ZMod R) = (i : ZMod R) := by
    rw [← Int.cast_natCast, hi']
  have hcj : (j.toNat : ZMod R) = (j : ZMod R) := by
    rw [← Int.cast_natCast, hj']
  apply Prod.ext
  · change o.1 - (d : ZMod R) + (i.toNat : ZMod R) = x.1
    rw [hci]
    simp only [i, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
    abel
  · change o.2 - (d : ZMod R) + (j.toNat : ZMod R) = x.2
    rw [hcj]
    simp only [j, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
    abel

private theorem profile_eq {R ell M : ℕ} (he : 1 ≤ ell) (hM : 64*ell ≤ M)
    (o x : Site R R) :
    massRotationProfile o ell M x = massLogProfile ell M (radius o ell x) := by
  unfold massRotationProfile
  split
  · rfl
  · rename_i hx
    have hr : (M : ℝ)/4 ≤ radius o ell x := by
      by_contra! h
      exact hx (near_mem he hM o x (by linarith))
    have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
    have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
    symm
    unfold massLogProfile
    rw [ite_eq_right (by linarith : ¬ radius o ell x ≤ 2*ell), ite_eq_left hr]

private theorem coord_increment {R M : ℕ} [NeZero R] (hR : 4*(M+2) ≤ R)
    (u v : ZMod R) (hu : u.valMinAbs.natAbs ≤ M) (hv : v.valMinAbs.natAbs ≤ 1) :
    (u+v).valMinAbs = u.valMinAbs + v.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by simp, ?_⟩
  simp only [Set.mem_Ioc]
  omega

private theorem radius_increment {R ell M : ℕ} [NeZero R] (hR : 4*(M+2) ≤ R)
    {o x y : Site R R} (hx : siteMaxDist o x ≤ M) (hy : siteDist x y ≤ 1) :
    |radius o ell x - radius o ell y| ≤ 1 := by
  rw [maxDist_comm o x] at hx
  have hx' : (x.1-o.1).valMinAbs.natAbs ≤ M ∧
      (x.2-o.2).valMinAbs.natAbs ≤ M := by simpa [siteMaxDist] using hx
  rw [Bg.PathGeometry.dist_comm x y] at hy
  have hy' : (y.1-x.1).valMinAbs.natAbs ≤ 1 ∧
      (y.2-x.2).valMinAbs.natAbs ≤ 1 := by
    unfold siteDist at hy
    omega
  have h1 := coord_increment hR (x.1-o.1) (y.1-x.1) hx'.1 hy'.1
  have h2 := coord_increment hR (x.2-o.2) (y.2-x.2) hx'.2 hy'.2
  rw [show x.1-o.1+(y.1-x.1) = y.1-o.1 by abel] at h1
  rw [show x.2-o.2+(y.2-x.2) = y.2-o.2 by abel] at h2
  unfold radius
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [h1, Int.cast_add]
    have he : |((y.1-x.1).valMinAbs : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hy'.1
    rw [show ((x.1-o.1).valMinAbs : ℝ) - ((ell : ℝ)-1)/2 -
      ((x.1-o.1).valMinAbs + (y.1-x.1).valMinAbs - ((ell : ℝ)-1)/2) =
      -((y.1-x.1).valMinAbs : ℝ) by ring, abs_neg]
    exact he
  · refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [h2, Int.cast_add]
    have he : |((y.2-x.2).valMinAbs : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hy'.2
    rw [show ((x.2-o.2).valMinAbs : ℝ) - ((ell : ℝ)-1)/2 -
      ((x.2-o.2).valMinAbs + (y.2-x.2).valMinAbs - ((ell : ℝ)-1)/2) =
      -((y.2-x.2).valMinAbs : ℝ) by ring, abs_neg]
    exact he

private theorem center_mem {R ell M : ℕ} (he : 1 ≤ ell) (hM : 64*ell ≤ M)
    (o : Site R R) : o ∈ massRotationBox o ell M := by
  apply near_mem he hM
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  simp [radius, abs_of_nonneg (show 0 ≤ ((ell : ℝ)-1)/2 by linarith)]
  linarith

/-- Sites in the rotation box are within distance M of its cell anchor. -/
theorem box_dist {R ell M : ℕ} (he : 1 ≤ ell) (hM : 64*ell ≤ M)
    {o x : Site R R} (hx : x ∈ massRotationBox o ell M) : siteMaxDist o x ≤ M :=
  square_maxDist (center_mem he hM o) hx

/-- The profile makes no score on the bonds from the rotation box to its exterior. -/
theorem boundary_zero {R ell M : ℕ} [NeZero R] (he : 1 ≤ ell)
    (hM : 64*ell ≤ M) (hR : 4*(M+2) ≤ R)
    (o x : Site R R) (hx : ∃ y ∉ massRotationBox o ell M, siteDist x y ≤ 1) :
    massRotationProfile o ell M x = 0 := by
  by_cases h : x ∈ massRotationBox o ell M
  · obtain ⟨y,hy,hxy⟩ := hx
    have hd := radius_increment (ell := ell) hR (box_dist he hM h) hxy
    have hr : (M : ℝ)/4 ≤ radius o ell x := by
      by_contra! hh
      exact hy (near_mem he hM o y (by linarith [(abs_le.mp hd).1]))
    have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
    have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
    rw [profile_eq he hM, massLogProfile, ite_eq_right (by linarith : ¬ radius o ell x ≤ 2*ell),
      ite_eq_left hr]
  · simp [massRotationProfile, h]

/-- Flat inner disk, including all neighbours of the sites of radius below ell. -/
theorem inner_const {R ell M : ℕ} [NeZero R] (he : 1 ≤ ell)
    (hM : 64*ell ≤ M) (hR : 4*(M+2) ≤ R) (o x y : Site R R)
    (hx : siteMaxDist o x < ell) (hy : siteDist x y ≤ 1) :
    massRotationProfile o ell M x = massRotationProfile o ell M y := by
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  have hx' : (siteMaxDist o x : ℝ)+1 ≤ ell := by exact_mod_cast hx
  have hd := radius_increment (ell := ell) hR (by omega : siteMaxDist o x ≤ M) hy
  have hr := (abs_le.mp (radius_compare he o x)).2
  have h1 : radius o ell x ≤ 2*ell := by linarith
  have h2 : radius o ell y ≤ 2*ell := by linarith [(abs_le.mp hd).1]
  rw [profile_eq he hM, profile_eq he hM, massLogProfile, ite_eq_left h1,
    massLogProfile, ite_eq_left h2]

/-- Pointwise inverse-radius bound on a lattice edge in the embedded box. -/
theorem edge_increment {R ell M : ℕ} [NeZero R] (he : 1 ≤ ell)
    (hM : 64*ell ≤ M) (hR : 4*(M+2) ≤ R) (o x y : Site R R)
    (hx : x ∈ massRotationBox o ell M) (hy : siteDist x y ≤ 1)
    {a : ℝ} (ha : 0 < a) (haM : a ≤ M) (had : a ≤ siteMaxDist o x) :
    |massRotationProfile o ell M x - massRotationProfile o ell M y| ≤
      4 / (a * Real.log ((M : ℝ)/(8*ell))) := by
  have he' : (1 : ℝ) ≤ ell := by exact_mod_cast he
  have hM' : (64 : ℝ)*ell ≤ M := by exact_mod_cast hM
  have hd := radius_increment (ell := ell) hR (box_dist he hM hx) hy
  have hr := (abs_le.mp (radius_compare he o x)).1
  have hl : 0 < Real.log ((M : ℝ)/(8*ell)) := Real.log_pos
    ((lt_div_iff₀ (by positivity)).2 (by linarith))
  have hclamp (r : ℝ) (hr' : a - (ell-1)/2 - 1 ≤ r) :
      a/4 ≤ max (2*(ell : ℝ)) (min ((M : ℝ)/4) r) := by
    by_cases h : a ≤ 8*ell
    · exact (show a/4 ≤ 2*ell by linarith).trans (le_max_left _ _)
    · refine (le_min (by linarith : a/4 ≤ (M : ℝ)/4)
        (by linarith : a/4 ≤ r)).trans (le_max_right _ _)
  rw [profile_eq he hM, profile_eq he hM]
  refine (log_profile_increment (by positivity : 0 < (ell : ℝ)) (by linarith)
    (show 0 < a/4 by positivity) (hclamp _ (by linarith))
    (hclamp _ (by linarith [(abs_le.mp hd).2]))).trans ?_
  refine (div_le_div_of_nonneg_right hd (by positivity)).trans_eq ?_
  ring

/-- The box has an ell-tile partition even when R is not divisible by ell. -/
theorem box_tiles {R L j k : ℕ} (hL : 2 ≤ L)
    (hR : 4*(L^k * L^j+2) ≤ R) (o : Site R R) :
    ∃ Q, Tiles (massRotationBox o (L^j) (L^k*L^j)) (L^j) Q := by
  let M := L^k*L^j
  let a := o - ((((M-L^j)/2 : ℕ) : ZMod R), (((M-L^j)/2 : ℕ) : ZMod R))
  have hM : M = L^(k+j) := (pow_add L k j).symm
  have hbox : IsScreenBox R R (L^(k+j)) := by
    rw [← hM]
    exact ⟨by dsimp [M]; positivity, Or.inr (by omega), Or.inr (by omega)⟩
  change ∃ Q, Tiles (square a M) (L^j) Q
  rw [hM]
  have hcell := cell_properties hL (show j ≤ k+j by omega) hbox a
  have hsub := (CostLevelPartition.proof L R R (L^(k+j)) (k+j) hL hbox.1
    dvd_rfl (Or.inr (by rw [← hM]; omega)) (Or.inr (by rw [← hM]; omega)) a).1
  exact cell_tiles a Finset.Subset.rfl hcell (fun x hx => (hsub j (by omega) x hx).2.1)

end SigmaModel.MassTestScore
