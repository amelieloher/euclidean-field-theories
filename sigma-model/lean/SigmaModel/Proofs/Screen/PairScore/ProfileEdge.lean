module

public import SigmaModel.Proofs.Screen.PairScore.ProfileGeometry
public import SigmaModel.Proofs.Screen.PairScore.ProfileDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! L5867 and L5956: profile increments on a lattice bond. -/

public section

namespace SigmaModel.ScreenPairScore

open Bg ScreenRouting

variable {t w : ℕ}

theorem profile_edge_bounds {r : ℕ} (hr : 0 < r) {u v l C : ℝ}
    (hu : u = 10000 * r) (hv : u ≤ v) (hl : 0 < l) (hC : 0 ≤ C)
    (ht : t = 0 ∨ 8*v+20 ≤ t) (hw : w = 0 ∨ 8*v+20 ≤ w)
    (F : Amb 2 → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (hone : ∀ x, ‖x‖ ≤ u → F x = 1) (hzero : ∀ x, 2*v ≤ ‖x‖ → F x = 0)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z, 0 < ‖z‖ →
      ‖iteratedFDeriv ℝ j F z‖ ≤ C / (l * ‖z‖ ^ j))
    (y z x x' : Site t w) (hd : siteDist x x' ≤ 1)
    (ha : ‖liftVec (centeredSite (z-y))‖ ≤ 3 * (r : ℝ)) :
    let f := screenProfileAt F y
    let g := fun q => screenProfileAt F y q - screenProfileAt F z q
    ((siteMaxDist y x < 16*r ∨ 3*v < siteMaxDist y x) → f x = f x' ∧ g x = g x') ∧
    (∀ R : ℝ, 16 * (r : ℝ) ≤ R → R ≤ siteMaxDist y x → (siteMaxDist y x : ℝ) ≤ 3*v →
      |f x'-f x| ≤ 2*C/(l*R) ∧
        |g x'-g x| ≤ 4*C*‖liftVec (centeredSite (z-y))‖/(l*R^2)) := by
  intro f g
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hv' : (10000 : ℝ)*r ≤ v := hu ▸ hv
  have hz : (siteMaxDist y z : ℝ) ≤ 3*r := (lift_norm_ge_dist y z).trans ha
  have hxx' : (siteMaxDist x x' : ℝ) ≤ 1 := by
    exact_mod_cast (maxDist_le_dist x x').trans hd
  have hnear (w' : Site t w) (hw' : (siteMaxDist y w' : ℝ) ≤ 3*r)
      (p : Site t w) (hp : (siteMaxDist x p : ℝ) ≤ 1)
      (hs : siteMaxDist y x < 16*r) : screenProfileAt F w' p = 1 := by
    have h₁ : (siteMaxDist w' x : ℝ) ≤ siteMaxDist y w' + siteMaxDist y x := by
      rw [maxDist_comm y w']
      exact_mod_cast maxDist_triangle w' y x
    have h₂ : (siteMaxDist w' p : ℝ) ≤ siteMaxDist w' x + siteMaxDist x p := by
      exact_mod_cast maxDist_triangle w' x p
    have hs' : (siteMaxDist y x : ℝ) < 16*r := by exact_mod_cast hs
    rw [profileAt_eq]
    apply hone
    have h := lift_norm_le_max w' p
    linarith
  have hfar (w' : Site t w) (hw' : (siteMaxDist y w' : ℝ) ≤ 3*r)
      (p : Site t w) (hp : (siteMaxDist x p : ℝ) ≤ 1)
      (hs : 3*v < siteMaxDist y x) : screenProfileAt F w' p = 0 := by
    have h₁ : (siteMaxDist y x : ℝ) ≤ siteMaxDist y w' + siteMaxDist w' x := by
      exact_mod_cast maxDist_triangle y w' x
    have h₂ : (siteMaxDist w' x : ℝ) ≤ siteMaxDist w' p + siteMaxDist x p := by
      rw [maxDist_comm x p]
      exact_mod_cast maxDist_triangle w' p x
    rw [profileAt_eq]
    apply hzero
    have h := lift_norm_ge_dist w' p
    linarith
  have hyy : (siteMaxDist y y : ℝ) ≤ 3*r := by simp [siteMaxDist]
  have hxx : (siteMaxDist x x : ℝ) ≤ 1 := by simp [siteMaxDist]
  constructor
  · intro h
    rcases h with h | h
    · have h1 := hnear y hyy x hxx h
      have h2 := hnear y hyy x' hxx' h
      have h3 := hnear z hz x hxx h
      have h4 := hnear z hz x' hxx' h
      simp [f,g,h1,h2,h3,h4]
    · have h1 := hfar y hyy x hxx h
      have h2 := hfar y hyy x' hxx' h
      have h3 := hfar z hz x hxx h
      have h4 := hfar z hz x' hxx' h
      simp [f,g,h1,h2,h3,h4]
  · intro R hR hRx hxs
    let p := liftVec (centeredSite (x-y))
    let a := liftVec (centeredSite (z-y))
    let e := liftVec (centeredSite (x'-x))
    have he : ‖e‖ ≤ 1 := (lift_norm_le_dist x x').trans (by exact_mod_cast hd)
    have hp : R ≤ ‖p‖ := hRx.trans (lift_norm_ge_dist y x)
    have hRa : 2*(1+‖a‖) ≤ R := by linarith
    have h := annular_difference hF hl hC (show 0 < R by linarith) hjet hp he hRa
    obtain ⟨h1,h2,h3⟩ := profile_chart (show 2 ≤ v by linarith) ht hw y z x x'
      hxs hd (ha.trans (by linarith))
    simp only [f, g, profileAt_eq, h1, h2, h3, liftVec_add, liftVec_sub]
    exact h

end SigmaModel.ScreenPairScore
