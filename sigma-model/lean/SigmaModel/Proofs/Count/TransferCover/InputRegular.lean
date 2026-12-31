module

public import SigmaModel.Statements.Count.RuleAssembly
public import SigmaModel.Statements.Step.Assembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # An admitted list is an input of Step over its bulk part (L6974–L6988).
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace SigmaModel.CountTransferCover

/-- `B H(k)^{-3} (log H(k))^D ≤ b^{-2}` for large `H`. -/
private theorem delta_small (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (B D : ℝ) (hB : 0 ≤ B) :
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ (k : ℕ) (b : ℝ), stepH n L H k / 2 ≤ b →
      b ≤ 2 * stepH n L H k → 0 ≤ B * stepDelta n L H D k ∧
        B * stepDelta n L H D k ≤ (b ^ 2)⁻¹ := by
  have h1 : ∀ᶠ h : ℝ in atTop, Real.log h ^ D ≤ (4 * (B + 1))⁻¹ * h := by
    have := (isLittleO_log_rpow_rpow_atTop D (zero_lt_one' ℝ)).def
      (show (0 : ℝ) < (4 * (B + 1))⁻¹ by positivity)
    filter_upwards [this, eventually_gt_atTop 1] with h hh h1
    rw [Real.rpow_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ h)] at hh
    exact (le_abs_self _).trans hh
  obtain ⟨H₁, h1⟩ := eventually_atTop.1 h1
  refine ⟨max H₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun H hH k b hb hb' => ?_⟩
  have hγ : 0 ≤ stiffGamma n L * (k : ℝ) := by
    have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) h2) (by positivity)) (Nat.cast_nonneg _)
  have hh : H ≤ stepH n L H k := by unfold stepH; linarith
  generalize hdef : stepH n L H k = h at *
  have h2 : 2 ≤ h := ((le_max_right _ _).trans hH).trans hh
  have h3 := h1 h (((le_max_left _ _).trans hH).trans hh)
  have h0 : 0 < h := by linarith
  have hl : 0 ≤ Real.log h ^ D := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hbp : 0 < b := by linarith
  unfold stepDelta
  rw [hdef]
  refine ⟨by positivity, ?_⟩
  have h4 : B * Real.log h ^ D ≤ h / 4 := by
    calc B * Real.log h ^ D ≤ B * ((4 * (B + 1))⁻¹ * h) := mul_le_mul_of_nonneg_left h3 hB
      _ = B / (B + 1) * (h / 4) := by field_simp
      _ ≤ 1 * (h / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).2 (by linarith)) (by positivity)
      _ = h / 4 := one_mul _
  calc B * (Real.log h ^ D / h ^ 3) = B * Real.log h ^ D / h ^ 3 := (mul_div_assoc _ _ _).symm
    _ ≤ h / 4 / h ^ 3 := div_le_div_of_nonneg_right h4 (by positivity)
    _ = ((2 * h) ^ 2)⁻¹ := by field_simp; ring
    _ ≤ (b ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hbp.le hb' 2)

/-- Sums of admitted smooth families; the amplitudes add. -/
private theorem termFamily_isRegular_add {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {r M : ℕ} {u s δ δ' : ℝ} {F F' : TermFamily ℂ n G} (h : F.IsRegular T r M u s δ)
    (h' : F'.IsRegular T r M u s δ') : (F + F').IsRegular T r M u s (δ + δ') where
  scale_pos := h.scale_pos
  supp o P X hF := by
    by_cases h0 : F o P X = 0
    · exact h'.supp o P X fun h1 => hF (by rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h0, h1,
        add_zero])
    · exact h.supp o P X h0
  isLocal o P X q q' hq := congrArg₂ (· + ·) (h.isLocal o P X hq) (h'.isLocal o P X hq)
  invariant o P X g q := congrArg₂ (· + ·) (h.invariant o P X g q) (h'.invariant o P X g q)
  smooth o P X q hq m A := (h.smooth o P X q hq m A).add (h'.smooth o P X q hq m A)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    obtain ⟨N', hN', hb'⟩ := h'.bound
    refine ⟨fun o P X => N o P X + N' o P X, fun o P X => ?_, fun o S => ?_⟩
    · obtain ⟨a, ha, hj⟩ := hN o P X
      obtain ⟨a', ha', hj'⟩ := hN' o P X
      refine ⟨fun m => a m + a' m, by rw [Finset.sum_add_distrib]; exact add_le_add ha ha',
        fun m hm q hq A hA => ?_⟩
      have hm' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hm
      have e := iteratedFDeriv_add_apply ((h.smooth o P X q hq m A).of_le hm')
        ((h'.smooth o P X q hq m A).of_le hm')
      change ‖iteratedFDeriv ℝ m ((fun z => F o P X (rotateSpins A z q)) +
        fun z => F' o P X (rotateSpins A z q)) 0 _‖ ≤ _
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hj m hm q hq A hA) (hj' m hm q hq A hA))
    · simp only [mul_add, Finset.sum_add_distrib]
      exact add_le_add (hb o S) (hb' o S)

private theorem weightFamily_isRegular_add {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {M : ℕ} {u s κ κ' : ℝ} {F F' : WeightFamily ℂ n G} (h : F.IsRegular T M u s κ)
    (h' : F'.IsRegular T M u s κ') : (F + F').IsRegular T M u s (κ + κ') where
  scale_pos := h.scale_pos
  measurable P J := (h.measurable P J).add (h'.measurable P J)
  isLocal P J q q' hq := congrArg₂ (· + ·) (h.isLocal P J hq) (h'.isLocal P J hq)
  active P J q hF := by
    by_cases h0 : F P J q = 0
    · exact h'.active P J q fun h1 => hF (by
        change F P J q + F' P J q = 0
        rw [h0, h1, add_zero])
    · exact h.active P J q h0
  invariant P J g q := congrArg₂ (· + ·) (h.invariant P J g q) (h'.invariant P J g q)
  bound := by
    obtain ⟨N, hN, hb⟩ := h.bound
    obtain ⟨N', hN', hb'⟩ := h'.bound
    refine ⟨fun P J => N P J + N' P J, fun P J q =>
      (norm_add_le _ _).trans (add_le_add (hN P J q) (hN' P J q)), fun x S hS => ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add (hb x S hS) (hb' x S hS)

/-- `8 w_k ≤ exp(-p_k^{1/4} / 2)` for large `H`. -/
private theorem cover_small (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (P : ℝ) (hP : 1000 < P) :
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ k : ℕ,
      8 * stepW n L H P k ≤ Real.exp (-stepP n L H P k ^ (1 / 4 : ℝ) / 2) := by
  refine ⟨Real.exp (Real.exp 1 ^ 2), Real.one_lt_exp_iff.2 (by positivity), fun H hH k => ?_⟩
  have hγ : 0 ≤ stiffGamma n L * (k : ℝ) := by
    have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) h2) (by positivity)) (Nat.cast_nonneg _)
  have hh : H ≤ stepH n L H k := by unfold stepH; linarith
  have hl : Real.exp 1 ^ 2 ≤ Real.log (stepH n L H k) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hH.trans hh))).2 (hH.trans hh)
  have h1 : (1 : ℝ) ≤ Real.log (stepH n L H k) :=
    le_trans (one_le_pow₀ (Real.one_le_exp zero_le_one)) hl
  have hx : Real.exp 1 ^ 2 ≤ stepP n L H P k ^ (1 / 4 : ℝ) := by
    unfold stepP
    rw [← Real.rpow_mul (zero_le_one.trans h1)]
    refine hl.trans ?_
    calc Real.log (stepH n L H k) = Real.log (stepH n L H k) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have h8 : (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have he : (6 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  unfold stepW
  rw [h8, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- An admitted Count list is an input of the regular step (L6974–L6988). -/
theorem countStepOver :
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ φ, IsBump φ → ∀ P Dlog : ℝ, 1000 < P →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ i j : ℕ, 0 < i → 1 ≤ j →
      let s : StepScales n := ⟨L, H, P, Dlog, i + j⟩
      0 < s.u i ∧ 0 < s.u (i + 1) ∧
      ∀ b : ℝ, s.InRange i b → ∀ X : StepData, X.b = b → X.g = ordinaryGrid φ L →
        X.sym = turnCodes → X.M = s.M i → X.M' = s.M (i + 1) → X.p = s.p i → X.u = s.u i →
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (U : Periods G) (U' : Periods G')
        (w w' K : ℝ), Periods.IsCoarse (ordinaryGrid φ L) U U' → U'.Long w' → (L : ℝ) * w' ≤ w →
        K * s.M (i + 1) ≤ w' →
        ∀ (r : ℕ) (p B : ℝ), (r = 7 ∨ r = 8) → 32 ≤ p → 0 ≤ B → B ≤ 4 →
        ∀ a : CountRemainder n G, a.Admitted U turnCodes s i r p B w →
          (X.onTorus U U' a.smooth a.cover).IsOver X a.bulk r K (2 * B * s.δ i) (2 * B * s.ω i) w'
            true := by
  intro n L hn hL φ _ P Dlog hP
  obtain ⟨H₁, hH₁, hδ⟩ := delta_small n L hn hL 8 Dlog (by norm_num)
  obtain ⟨H₂, hH₂, hω⟩ := cover_small n L hn hL P hP
  refine ⟨max H₁ H₂, hH₁.trans_le (le_max_left _ _), fun H hH i j hi hj => ?_⟩
  have hH1 : 1 < H := hH₁.trans_le ((le_max_left _ _).trans hH)
  intro s
  have hu : ∀ k, 0 < s.u k := fun k => stepU_pos (n := n) (L := L) (by omega) (by omega) hH1 P _
  refine ⟨hu _, hu _, ?_⟩
  intro b hb X hXb hXg hXs hXM hXM' hXp hXu G G' _ _ U U' w w' K hc hl hww hK
    r p B hr hp hB hB4 a ha
  have : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  obtain ⟨hd0, hd1⟩ := hδ H ((le_max_left _ _).trans hH) (s.N - i) b hb.1 hb.2
  have hδ0 : 0 ≤ s.δ i := by
    change 0 ≤ 8 * s.δ i at hd0
    linarith
  change 8 * s.δ i ≤ _ at hd1
  have hw1 : 8 * s.ω i ≤ Real.exp (-s.p i ^ (1 / 4 : ℝ) / 2) := hω H ((le_max_right _ _).trans hH) _
  have hω0 : 0 < s.ω i := Real.exp_pos _
  obtain ⟨hbulk, hfs, hps, hfc, hpc, hag⟩ := ha
  have hsm := (termFamily_isRegular_add hfs hps).mono_exp (hu i) hp
  rw [show B * s.δ i + B * s.δ i = 2 * B * s.δ i by ring] at hsm
  have hcv := (weightFamily_isRegular_add hfc hpc).mono_exp hp
  rw [show B * s.ω i + B * s.ω i = 2 * B * s.ω i by ring] at hcv
  have hBδ : 0 ≤ B * s.δ i := mul_nonneg hB hδ0
  have hBω : 0 ≤ B * s.ω i := mul_nonneg hB hω0.le
  have s1 : 2 * B * s.δ i ≤ (X.b ^ 2)⁻¹ := by
    rw [hXb]
    exact le_trans (by nlinarith) hd1
  have s2 : 2 * B * s.ω i ≤ X.coverCap true := by
    simp only [StepData.coverCap, hXp]
    exact le_trans (by nlinarith) hw1
  have hD : a.bulk.IsRegular X.sym r X.M X.u 32 (2 * B * s.δ i) (2 * B * s.ω i) := by
    rw [hXs, hXM, hXu]
    exact (hbulk.mono_exp (hu i) hp).mono (by linarith) (by linarith)
  have hKw : K * X.M' ≤ w' := by rw [hXM']; exact hK
  refine ⟨rfl, ⟨hr, hD, s1, s2⟩, ?_, hl, hKw, hag.mono (by rw [hXg]; exact hww)⟩
  exact
    { coarse := by change Periods.IsCoarse X.g U U'; rw [hXg]; exact hc
      long := hl.mono hKw
      order := by omega
      smooth := by
        change a.smooth.IsRegular U r X.M X.u 32 _
        rw [hXM, hXu]; exact hsm
      cover := by
        change a.cover.IsRegular U X.M X.u 32 _
        rw [hXM, hXu]; exact hcv
      small := ⟨by linarith, s1⟩
      small' := ⟨by linarith, s2⟩ }

end SigmaModel.CountTransferCover
