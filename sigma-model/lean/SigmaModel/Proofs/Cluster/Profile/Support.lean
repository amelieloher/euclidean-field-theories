module

public import SigmaModel.Statements.Cluster.Profile
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Cluster.Profile.Profile
import SigmaModel.Proofs.Cluster.Profile.Values
import Mathlib.Tactic.Linarith

/-!
# Support of the translated annular profiles

`ScreenProfileSupport`, x.s1415.profile, L5862–L5867 and L5881–L5889.
We compare the centered displacement norm with the graph distance on each periodic patch.
-/

public section

namespace SigmaModel

private abbrev displacement {t w : ℕ} (y x : Site t w) : Amb 2 :=
  WithLp.toLp 2 ![((x.1 - y.1).valMinAbs : ℝ), ((x.2 - y.2).valMinAbs : ℝ)]

private theorem displacement_norm_sq {t w : ℕ} (y x : Site t w) :
    ‖displacement y x‖ ^ 2 =
      (↑((x.1 - y.1).valMinAbs.natAbs) : ℝ) ^ 2 +
      (↑((x.2 - y.2).valMinAbs.natAbs) : ℝ) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Nat.cast_natAbs,
    Int.cast_abs]

private theorem displacement_dist_bounds {t w : ℕ} (y x : Site t w) :
    ‖displacement y x‖ ≤ siteDist y x ∧
      (siteDist y x : ℝ) ≤ (3 / 2) * ‖displacement y x‖ := by
  let a : ℝ := ↑((x.1 - y.1).valMinAbs.natAbs)
  let b : ℝ := ↑((x.2 - y.2).valMinAbs.natAbs)
  have hdist : (siteDist y x : ℝ) = a + b := by
    rw [Bg.PathGeometry.dist_centered]
    push_cast
    rfl
  have hsq : ‖displacement y x‖ ^ 2 = a ^ 2 + b ^ 2 := displacement_norm_sq y x
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  rw [hdist]
  constructor
  · nlinarith [mul_nonneg ha hb, norm_nonneg (displacement y x)]
  · nlinarith [sq_nonneg (a - b), norm_nonneg (displacement y x)]

private theorem cast_dist_triangle {t w : ℕ} (a b c : Site t w) :
    (siteDist a c : ℝ) ≤ siteDist a b + siteDist b c := by
  exact_mod_cast Bg.PathGeometry.dist_triangle a b c

theorem ScreenProfileSupport.proof : ScreenProfileSupport.Stmt := by
  intro χ hχ ε hε hε1 r hr u v hv t w _ _ X y z hmargin hcenter f
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr1
  have hu : 100 * (r : ℝ) ≤ u := by
    change 100 * (r : ℝ) ≤ 100 * (r : ℝ) / ε
    rw [le_div_iff₀ hε]
    nlinarith
  have hu0 : 0 < u := (mul_pos (by norm_num) hr0).trans_le hu
  have hvbig := hu.trans (ScreenProfile.inner_le_outer hu0 hv)
  have hz : ‖displacement y z‖ ≤ 3 * (r : ℝ) := by
    rw [← displacement_norm_sq] at hcenter
    nlinarith [norm_nonneg (displacement y z)]
  have hzy : (siteDist z y : ℝ) ≤ 6 * (r : ℝ) := by
    rw [Bg.PathGeometry.dist_comm z y]
    nlinarith [(displacement_dist_bounds y z).2]
  obtain ⟨_, _, hprofile⟩ := ScreenProfile.proof χ hχ
  obtain ⟨_, _, _, _, hone, hzero, _⟩ := (hprofile u v hu0 hv).2
  constructor
  · intro x hx
    have ha := (le_max_left _ _).trans hx
    have hb := (le_max_right _ _).trans hx
    have hdist : siteDist y x ≤ 16 * r + 2 := by
      rw [Bg.PathGeometry.dist_centered]
      change (x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs ≤ _
      omega
    have hdist' : (siteDist y x : ℝ) ≤ 16 * (r : ℝ) + 2 := by exact_mod_cast hdist
    exact ⟨hone _ (by nlinarith [(displacement_dist_bounds y x).1]),
      hone _ (by
        nlinarith [(displacement_dist_bounds z x).1, cast_dist_triangle z y x])⟩
  · rintro x ⟨x', hx', hxx'⟩
    have hnear : (siteDist x x' : ℝ) ≤ 1 := by exact_mod_cast hxx'
    have hyx : 4 * v + 9 ≤ (siteDist y x : ℝ) := by
      linarith [hmargin x' hx', cast_dist_triangle y x x']
    have hzx : 3 * v ≤ (siteDist z x : ℝ) := by
      rw [Bg.PathGeometry.dist_comm z y] at hzy
      linarith [cast_dist_triangle y z x]
    exact ⟨hzero _ (by linarith [(displacement_dist_bounds y x).2]),
      hzero _ (by linarith [(displacement_dist_bounds z x).2])⟩

end SigmaModel
