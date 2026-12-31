import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Group

/-!
# Proof of T10

Combine the uniform floors and bounds, then assemble admissibility on the output torus.
-/

namespace Bridge.T10

open YMFlow YM YM.RG YM.RG.Supply

private theorem scale_bounds {n : ℕ} {p : Sheet (G n)} {b : YM.Lattice.Side}
    (scale : T10_1.Stmt) {F : HS.PrefixFamily p b} {nn v i : ℕ}
    {u : Rep (G n) ((F.levels nn).S.side i v)}
    {w : Rep (G n) ((F.levels nn).S.side (i + 1) v)} (hu : Coarse F nn v i u w)
    (h12 : 12 ≤ F.bar) (hd : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar) :
    F.bar ≤ (F.levels nn).clock.hatBeta i ∧
      (F.levels nn).clock.hatBeta i / 4 ≤ u.beta ∧ u.beta ≤ 3 * (F.levels nn).clock.hatBeta i := by
  let d := (G n).slopeConstant * Real.log b.val
  have hb : 0 < Real.log b.val := by
    rw [← F.block nn i hu.lt]
    exact HS.step_pos (F.levels nn) i
  have dpos : 0 < d := mul_pos (Gauge.slopeConstant_pos (HS.SU.simple n)) hb
  have hbar : F.bar ≤ (F.levels nn).clock.hatBeta i := by
    change F.bar ≤ HS.H (F.levels nn) i
    rw [F.hat nn i hu.lt.le]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) dpos.le)
  have hnext := HS.h_step (F.levels nn) i
  rw [F.block nn i hu.lt] at hnext
  have hw := hu.band
  change HS.H (F.levels nn) (i + 1) / 2 ≤ w.beta ∧
    w.beta ≤ 2 * HS.H (F.levels nn) (i + 1) at hw
  rw [hnext] at hw
  have hrelay := hu.relays.drift
  rw [F.block nn i hu.lt] at hrelay
  exact ⟨hbar, scale.1 _ d _ _ dpos (h12.trans hbar) (hd.trans hbar) hw.1 hw.2
    (hrelay.trans (F.drift nn i hu.lt))⟩

private theorem energy_continuous {n : ℕ} {L : ℕ+} {u : Rep (G n) L}
    (hcont : Continuous u.eval) (hpos : ∀ U, 0 < u.eval U) (k : ℝ) :
    Continuous (repEnergy u k) := by
  have hread : Continuous (read : Field (Torus L) (SU (n + 2)) → YM.Wilson.Config (G n) L) := by
    apply continuous_pi
    intro e
    exact ((continuous_subtype_val.subtype_mk _).subtype_mk _).comp (continuous_apply e)
  exact ((hcont.comp hread).log (fun U => (hpos (read U)).ne')).neg.add continuous_const

theorem proof (n : ℕ) (h0b : T0b.Stmt) (h1 : T10_1.Stmt) (h2a : T10_2a.Stmt n)
    (h2b : T10_2b.Stmt n) (h2c : T10_2c.Stmt n) (h3a : T10_3a.Stmt n) (h3b : T10_3b.Stmt n)
    (h4b : T10_4b.Stmt n) (h5a : T10_5a.Stmt n) (h5b : T10_5b.Stmt n) : T10.Stmt n := by
  intro p hp _ b
  obtain ⟨cτ, Cτ, _, _, hcτ, _, scales⟩ := h1.2
  obtain ⟨hτ, hτ12, scale⟩ := scales 1 zero_lt_one
  obtain ⟨bar2a, torus⟩ := h2a p hp b
  obtain ⟨c2b, C2b, bar2b, hc2b, second⟩ := h2b p hp b
  obtain ⟨c2c, Cj2c, bar2c, hc2c, family⟩ := h2c p hp b
  obtain ⟨bar3a, qualitative⟩ := h3a p hp b
  obtain ⟨c3b, bar3b, hc3b, weighted⟩ := h3b p hp b
  obtain ⟨bar4b, small⟩ := h4b p hp b
  obtain ⟨C5a, bar5a, largeOne⟩ := h5a p hp b
  obtain ⟨c5b, bar5b, hc5b, largeTwo⟩ := h5b p hp b
  let stepFloor := 3 * (kappa (n + 2) * Real.log b.val)
  refine ⟨min cτ (min c2b (min c2c (min c3b c5b))), max Cτ (max C2b C5a), Cj2c,
    max hτ (max stepFloor (max bar2a (max bar2b (max bar2c (max bar3a (max bar3b (max bar4b (max bar5a bar5b)))))))),
    lt_min hcτ (lt_min hc2b (lt_min hc2c (lt_min hc3b hc5b))), ?_⟩
  intro c C Cj hc hrate hbound hCj F hbar nn v i u w hu L hL k
  subst L
  change IsAdmissible c C Cj u.beta (repEnergy u k)
  simp only [le_min_iff, max_le_iff] at hrate hbound hbar
  obtain ⟨hτbar, hstep, hb2a, hb2b, hb2c, hb3a, hb3b, hb4b, hb5a, hb5b⟩ := hbar
  obtain ⟨hcτ', hc2b', hc2c', hc3b', hc5b'⟩ := hrate
  obtain ⟨hCτ, hC2b, hC5a⟩ := hbound
  have hd : 3 * ((G n).slopeConstant * Real.log b.val) ≤ F.bar := by
    simpa only [h0b n] using hstep
  obtain ⟨hhat, hlo, hhi⟩ := scale_bounds h1 hu (hτ12.trans hτbar) hd
  have hthree : 3 ≤ u.beta := by linarith only [hlo, hhat, hτ12, hτbar]
  obtain ⟨⟨hτlo, hτhi⟩, _, _⟩ := scale (F.levels nn) i u.beta (hτbar.trans hhat) hlo hhi
  have htau : c ≤ u.p.threshold / 2 * u.beta ^ (1 / 2 : ℝ) *
      Real.exp (-(Real.log (Real.log u.beta) ^ 2)) ∧
      u.p.threshold / 2 * u.beta ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.log (Real.log u.beta) ^ 2)) ≤ C := by
    rw [hu.lives.point]
    exact ⟨hcτ'.trans hτlo, hτhi.trans hCτ⟩
  obtain ⟨W, hW⟩ := family c Cj hc hc2c' hCj F hb2c nn v i u w hu
  obtain ⟨hvalue, hWinv⟩ := torus c Cj F hb2a nn v i u w hu W hW
  obtain ⟨hinv, hgauge, hdep, hsmooth, hflat, haffine⟩ := qualitative F hb3a nn v i u w hu
  refine ⟨{ three_le := hthree, continuous := energy_continuous hu.cont hu.pos k
            τ := u.p.threshold / 2, tau_bounds := htau, W := W, W_inv := hWinv
            W_second := second c C Cj hc2b' hC2b F hb2b nn v i u w hu W hW
            E := ECore u.activities u.p.threshold, E_inv := hinv, E_gauge := hgauge
            E_dep := hdep, E_smooth := hsmooth, E_flat := hflat
            E_bound := weighted c hc hc3b' F hb3b nn v i u w hu, E_affine := haffine
            HS_const := ?_, large_one := ?_, large_two := ?_ }⟩
  · obtain ⟨a, ha⟩ := small F hb4b nn v i u w hu
    refine ⟨a + k, fun U hU => ?_⟩
    rw [hvalue U]
    change repEnergy u k U - repS u U = a + k
    have h := ha U hU
    simp only [repEnergy, add_zero] at h ⊢
    linarith only [h]
  · intro U
    rw [hvalue U, hvalue 1]
    change repEnergy u k U - repEnergy u k 1 ≥ repS u U - repS u 1 - _
    simpa only [repEnergy, add_zero, add_sub_add_right_eq_sub] using
      largeOne C hC5a F hb5a nn v i u w hu U
  · intro U
    simpa only [repEnergy, add_zero, add_sub_add_right_eq_sub] using
      largeTwo c hc hc5b' F hb5b nn v i u w hu U

end Bridge.T10
