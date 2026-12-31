module

public import SigmaModel.Proofs.Step.Orbit.RelativeRotation
public import SigmaModel.Proofs.Step.Orbit.Pole
public import SigmaModel.Proofs.Step.Orbit.GeometricPath
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Defs.Step.Over

/-! Spin invariance transfers geometric relative-path bounds to the old term
(L1831–L1835, L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open Filter Bg
open scoped Topology Matrix

/-- A short spin term only costs the derivatives of the relative spin path, plus
the two-small-factor error caused by moving the anchor to a fixed pole. -/
theorem relative_path_budget (n r : ℕ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ {D G 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [AddCommGroup G]
      [RCLike 𝕜] (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (q : D → Config G n) (e : Sph n) (u N a A B : ℝ),
      0 < u → 0 < a → A ≤ 1 → T.IsTermAt r u x Q E f N →
      (∀ b ∈ E, ‖T.diff (q 0) b‖ < 4 * u) →
      LiftFlatScore.JetAt r (fun t => (q t x : Amb n) - e) 0 A →
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      (∀ y ∈ T.sites E, LiftFlatScore.JetAt r (fun t => (q t y : Amb n) - q t x) 0 B) →
      (∀ y ∈ T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (q t y : Amb n) - q t x) 0‖ ≤ w y * a ^ j / 2) →
      (∀ y ∈ T.sites E, ∀ j ≤ r, 0 < j → R * A * B ≤ w y * a ^ j / 2) →
      ContDiffAt ℝ r (fun t => f (q t)) 0 ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun t => f (q t)) 0‖ ≤ C * N * a ^ j := by
  obtain ⟨C, hC, hc⟩ := geometric_path_budget r
  obtain ⟨R, hR, hrot⟩ := relative_rotation_error n r
  refine ⟨C, R, hC, hR, ?_⟩
  intro D G 𝕜 _ _ _ _ T x Q E f q e u N a A B hu ha hA hf hq hx w hrel hbd hsmall
  let U : D → Config G n := fun t => rotConfig (poleRotation (q t x) e) (q t)
  have hfU : (fun t => f (U t)) = fun t => f (q t) := funext fun t => hf.invariant _ _
  have hU0 : ∀ b ∈ E, ‖T.diff (U 0) b‖ < 4 * u := by
    intro b hb
    have heq : T.diff (U 0) b = poleRotation (q 0 x) e (T.diff (q 0) b) := by
      simp [U, Periods.diff, rotConfig, rotSpin, map_sub]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact hq b hb
  have hN : 0 ≤ N :=
    (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (U 0) hU0)
  have hw (y : G) : 0 < w y ∧ w y ≤ 1 :=
    ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  have hdot : -1 < inner ℝ (q 0 x : Amb n) (e : Amb n) := by
    have hnorm : ‖(q 0 x : Amb n) - e‖ ≤ A := by
      simpa [norm_iteratedFDeriv_zero] using hx.norm_le 0 (Nat.zero_le r)
    have heq := norm_sub_sq_real (q 0 x : Amb n) (e : Amb n)
    simp only [show ‖(q 0 x : Amb n)‖ = 1 by simp, show ‖(e : Amb n)‖ = 1 by simp] at heq
    nlinarith [norm_nonneg ((q 0 x : Amb n) - e)]
  have hxc : ContinuousAt (fun t => (q t x : Amb n)) 0 := by
    have h := hx.smooth.continuousAt.add
      (show ContinuousAt (fun _ : D => (e : Amb n)) 0 from continuousAt_const)
    have heq : ((fun t => (q t x : Amb n) - e) + fun _ => (e : Amb n)) =
        fun t => (q t x : Amb n) := by funext t; simp
    rwa [heq] at h
  have hevent := continuousAt_const.eventually_lt (hxc.inner continuousAt_const) hdot
  have hpath (y : G) (hy : y ∈ T.sites E) :
      ContDiffAt ℝ r (fun t => (U t y : Amb n)) 0 ∧
        ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j (fun t => (U t y : Amb n)) 0‖ ≤ w y * a ^ j := by
    let d := fun t => (q t y : Amb n) - q t x
    let err := fun t => shortestRotation (q t x) e (q t y : Amb n) - e - d t
    have herr : LiftFlatScore.JetAt r err 0 (R * A * B) :=
      hrot e (fun t => q t x) (fun t => (q t y : Amb n)) 0 A B hA hx (hrel y hy)
    have hsum : ContDiffAt ℝ r (fun t => (e : Amb n) + d t + err t) 0 :=
      (contDiffAt_const.add (hrel y hy).smooth).add herr.smooth
    have hU : (fun t => (U t y : Amb n)) =ᶠ[𝓝 0] fun t => (e : Amb n) + d t + err t := by
      filter_upwards [hevent] with t ht
      change poleRotation (q t x) e (q t y : Amb n) = _
      rw [poleRotation_apply _ _ ht]
      dsimp [err]
      abel
    refine ⟨hsum.congr_of_eventuallyEq hU, fun j hj hjp => ?_⟩
    rw [(hU.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j ((fun _ => (e : Amb n)) + d + err) 0‖ ≤ _
    have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
    have hd : ContDiffAt ℝ j d 0 := (hrel y hy).smooth.of_le hj'
    have hce : ContDiffAt ℝ j (fun _ : D => (e : Amb n)) 0 := contDiffAt_const
    have hce' : ContDiffAt ℝ j ((fun _ : D => (e : Amb n)) + d) 0 := hce.add hd
    rw [iteratedFDeriv_add_apply hce' (herr.smooth.of_le hj'),
      iteratedFDeriv_add_apply hce hd,
      iteratedFDeriv_const_of_ne hjp.ne', Pi.zero_apply, zero_add]
    exact (norm_add_le _ _).trans ((add_le_add (hbd y hy j hj hjp)
      ((herr.norm_le j hj).trans (hsmall y hy j hj hjp))).trans_eq (add_halves _))
  rw [← hfU]
  refine hc (T.sites E) w U f N a ha hN hw hf.isLocal
    (hf.bound.1 (U 0) hU0) ?_ (fun y hy => (hpath y hy).1) (fun y hy => (hpath y hy).2)
  obtain ⟨b, hb, hB⟩ := hf.bound.2
  intro m hm Z hZ
  have htest := hB m hm (U 0) hU0 Z (fun j y v =>
    (hZ j y v).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
  have hn (k : ℕ) (hk : k ∈ Finset.range (r + 1)) : 0 ≤ b k :=
    Tools.jetLe_coeff_nonneg hu.le (U 0) hU0 b hB k (by simpa using hk)
  exact htest.trans ((Finset.single_le_sum hn (Finset.mem_range.mpr (by omega))).trans hb)

end SigmaModel.Orbit
