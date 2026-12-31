module

public import SigmaModel.Proofs.Screen.PairScore.ProfileEnergy
public import SigmaModel.Proofs.Screen.PairScore.Source
import Mathlib.Tactic.Linarith

/-! L5862–L5867 and L5881: on varying bonds the speed has attained its top value. -/

public section

namespace SigmaModel.ScreenHole

open Bg ScreenRouting ScreenPairScore

variable {t w : ℕ}

private theorem slow_near {X : Finset (Site t w)} {y x : Site t w} {r : ℕ}
    {h ε : ℝ} (hh : h ≤ r) (hε : 0 < ε)
    (hs : screenSpeed h ε (1/100) (screenBall X y (8*(r : ℝ))) x ≠ h) :
    (siteMaxDist y x : ℝ) ≤ 108*r := by
  unfold screenSpeed at hs
  split at hs
  next hE =>
    have hne : {d : ℕ | ∃ z ∈ screenBall X y (8*(r : ℝ)), d = siteDist x z}.Nonempty := by
      obtain ⟨z,hz⟩ := hE
      exact ⟨_,z,hz,rfl⟩
    obtain ⟨z,hz,hd⟩ := Nat.sInf_mem hne
    rw [hd] at hs
    have hdist : ε + 1/100 * (siteDist x z : ℝ) < h := by
      by_contra! h'
      exact hs (min_eq_left h')
    have hz' := (Finset.mem_filter.mp hz).2
    have ht : (siteMaxDist y x : ℝ) ≤ siteMaxDist y z + siteMaxDist z x := by
      exact_mod_cast maxDist_triangle y z x
    have hxz : (siteMaxDist z x : ℝ) ≤ siteDist x z := by
      rw [maxDist_comm]
      exact_mod_cast maxDist_le_dist x z
    linarith
  next => exact (hs rfl).elim

/-- If a site has speed below h, its profile has equal values at every neighbouring site. -/
theorem profile_constant_at_slow {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {X : Finset (Site t w)} {y x x' : Site t w} {r : ℕ} (hr : 0 < r)
    {v h ε : ℝ} (hv : Real.exp 1 * screenProfileInner r (1/100) ≤ v)
    (hh : h ≤ r) (hε : 0 < ε) {f : Site t w → ℝ} {d : ℝ}
    (hf : IsScreenScoreProfile X r (screenProfileInner r (1/100)) v χ y f d)
    (hd : siteDist x x' ≤ 1)
    (hs : screenSpeed h ε (1/100) (screenBall X y (8*(r : ℝ))) x ≠ h) :
    f x = f x' := by
  have hn := slow_near hh hε hs
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hxx' : (siteMaxDist x x' : ℝ) ≤ 1 := by
    exact_mod_cast (maxDist_le_dist x x').trans hd
  have hx' : (siteMaxDist y x' : ℝ) ≤ 109*r := by
    have ht : (siteMaxDist y x' : ℝ) ≤ siteMaxDist y x + siteMaxDist x x' := by
      exact_mod_cast maxDist_triangle y x x'
    linarith
  let u := screenProfileInner r (1/100)
  have hu : u = 10000*(r : ℝ) := by simp [u, screenProfileInner]; ring
  obtain ⟨C,hC,hprof⟩ := ScreenProfile.proof χ hχ
  obtain ⟨_,_,_,_,_,hone,_,_⟩ := hprof u v (by rw [hu]; positivity) hv
  have hflat (z p : Site t w) (hz : (siteMaxDist y z : ℝ) ≤ 3*r)
      (hp : (siteMaxDist y p : ℝ) ≤ 109*r) : screenProfileAt (screenProfile χ u v) z p = 1 := by
    rw [profileAt_eq]
    apply hone
    have ht : (siteMaxDist z p : ℝ) ≤ siteMaxDist y z + siteMaxDist y p := by
      rw [maxDist_comm y z]
      exact_mod_cast maxDist_triangle z y p
    have hn' := lift_norm_le_max z p
    linarith
  have hyy : (siteMaxDist y y : ℝ) ≤ 3*r := by simp [siteMaxDist]
  have hx := hflat y x hyy (by linarith)
  have hx'' := hflat y x' hyy hx'
  rcases hf.2 with ⟨rfl,rfl⟩ | ⟨z,hz,rfl,rfl⟩
  · exact hx.trans hx''.symm
  · have hz' : (siteMaxDist y z : ℝ) ≤ 3*r := (lift_norm_ge_dist y z).trans
      (by simpa only [profileAt_eq] using hz)
    change screenProfileAt (screenProfile χ u v) y x -
      screenProfileAt (screenProfile χ u v) z x =
      screenProfileAt (screenProfile χ u v) y x' - screenProfileAt (screenProfile χ u v) z x'
    rw [hx,hx'',hflat z x hz' (by linarith),hflat z x' hz' hx']

end SigmaModel.ScreenHole
