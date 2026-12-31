module

public import SigmaModel.Statements.Lift.Moments
public import SigmaModel.Proofs.Loc.FreeMoment.Scales
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
public import SigmaModel.Proofs.Loc.ActionDerivative.Action

/-! Strength and period premises for the near offset bounds, L4100–L4104. -/

public section

namespace SigmaModel.LiftOffsetNear

open Bg SpinPredictionBounds Filter

/-- The lifted rotation planes are unit rotation words. -/
theorem plane_word_unit {n : ℕ} {G : Type*} (α : LiftLabel G n) :
    LocWord.IsUnit ([(α.1, planeGenerator α.2)] : LocWord G n) := by
  let u : Amb n := EuclideanSpace.single α.2.val.1 1
  let v : Amb n := EuclideanSpace.single α.2.val.2 1
  have hu : ‖u‖ = 1 := by simp [u]
  let q : Sph n := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hv : inner ℝ (q : Amb n) v = 0 := by
    change inner ℝ u v = 0
    simp [u, v, EuclideanSpace.inner_single_left, α.2.property.ne]
  obtain ⟨hs, _, hn, _⟩ := HorizontalGenerator.proof n q v hv
  have h : SpinSkew (planeGenerator α.2) ∧ ‖planeGenerator α.2‖ ≤ 1 :=
    ⟨hs, hn.le.trans (by simp [v])⟩
  simpa [LocWord.IsUnit] using h

/-- The margin gives a lower bound on the sides for any compatible rectangular prefix. -/
theorem side_of_margin {L i : ℕ} (hL : 1 ≤ L) {u : ℕ → ℕ} [∀ k, NeZero (u k)]
    (hs : ∀ k < i, u k = L * u (k + 1)) {B P : ℝ} {j : ℕ} (hi : i < j)
    (hdiv : L ^ j ∣ u 0) (hmargin : B ^ P ≤ (L : ℝ) ^ (j - i)) :
    B ^ P ≤ (u i : ℝ) := by
  have h₀ : u 0 = L ^ i * u i := by
    simpa only [towerSide, Nat.sub_zero] using
      (towerSide_of_chain L u i hs 0 (Nat.zero_le _)).symm
  have he : L ^ j = L ^ i * L ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [h₀, he] at hdiv
  have hdiv' := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < L ^ i) hdiv
  exact hmargin.trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hdiv')

/-- Every admitted level before the margin has strength above a freely chosen cutoff, and
its period is long enough to use the local lift statements. -/
theorem near_history_threshold {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    {K : StepRules} {φ : ℝ → ℝ} (hg : K.grid = fun _ => ordinaryGrid φ L)
    {H P D C_L M₀ Pper : ℝ} (hM : 0 < M₀) (hPper : 2 ≤ Pper) (u : ℝ) :
    ∃ Bmin : ℝ, 1 < Bmin ∧
      ∀ {s : StepScales n} {β : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
        {J m₀ : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        LiftRegularHistory (L := L) K H P D C_L M₀ β Pper s b B Y t w J m₀ →
        Bmin ≤ B m₀ →
        ∀ i ≤ m₀, u ≤ b i ∧ (Periods.square (t i) (w i)).Long (Real.log (b i) ^ 30) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (LocFreeMoment.smallLogPower 30 (C := 1) (ε := 1) (by norm_num) (by norm_num))
  let v := max u T
  let Q := 2 * stiffGamma n L * Pper / Real.log L
  let Bmin := max (2 * M₀ + 4) (max (M₀ + v) Q)
  refine ⟨Bmin, by dsimp [Bmin]; linarith [le_max_left (2 * M₀ + 4) (max (M₀ + v) Q)], ?_⟩
  intro s β b B Y J m₀ t w _ _ hist hB i hi
  have hsc := hist.1
  have had := hist.2.1
  have hmN : m₀ ≤ s.N := hist.2.2.2.2.1.le.trans had.le
  have hiN := hi.trans hmN
  have hlarge : 2 * M₀ + 4 ≤ B m₀ := (le_max_left ..).trans hB
  have hBv : M₀ + v ≤ B m₀ := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hBQ : Q ≤ B m₀ := (le_max_right ..).trans ((le_max_right ..).trans hB)
  have hBi := remaining_anti hn hL (hsc.2.2.2 i hiN).2.1 (hsc.2.2.2 m₀ hmN).2.1 hi
  have hBi' := hlarge.trans hBi
  have hdiff := abs_le.mp (hsc.2.2.2 i hiN).2.2
  have hlow : v ≤ b i := by linarith
  have hbB : b i ≤ B i ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ B i - 2 by linarith) (show 0 ≤ B i by linarith)]
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hmar : LocMargin L s.N m₀ (t 0) (w 0) (B m₀) Pper := by
    obtain ⟨j, _, hj⟩ := hist.2.2.2.2.2.1
    exact ⟨j, hj⟩
  obtain ⟨j, hij, _, ht, hw, hmargin⟩ := margin_down hn hL (hsc.2.2.2 i hiN).2.1
    (hsc.2.2.2 m₀ hmN).2.1 hi (by linarith : 1 ≤ B m₀)
    (by linarith : 0 ≤ Pper) ((div_le_iff₀ hlogL).mp hBQ) hmar
  have hsides := rectChain_sides φ L t w J (show (rectChain t w).IsCompatible
    (fun _ => ordinaryGrid φ L) J from hg ▸ had.compatible)
  have hlog : Real.log (b i) ^ 30 ≤ b i := by
    simpa using hT (b i) ((le_max_right ..).trans hlow)
  have hpow : b i ≤ B i ^ Pper := by
    refine hbB.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hPper)
  refine ⟨(le_max_left ..).trans hlow, Periods.long_square _ _ _ ?_ ?_⟩
  · exact hlog.trans (hpow.trans (side_of_margin (by omega) (fun k hk =>
      (hsides k (hk.trans_le (hi.trans hist.2.2.2.2.1.le))).1) hij ht hmargin))
  · exact hlog.trans (hpow.trans (side_of_margin (by omega) (fun k hk =>
      (hsides k (hk.trans_le (hi.trans hist.2.2.2.2.1.le))).2) hij hw hmargin))

end SigmaModel.LiftOffsetNear
