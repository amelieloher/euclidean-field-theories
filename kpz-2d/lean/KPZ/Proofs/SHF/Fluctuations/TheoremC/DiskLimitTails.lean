module

public import KPZ.Proofs.SHF.Fluctuations.TheoremC.DiskLimit

/-!
# Theorem C(e): the tails of the mass of a disk in the limit

Source: `paper-shf/sections/06-fluctuations.tex:157` ("As in the proof of Proposition 2.4(v),
Lemma 6.2(ii) passes to the limit") and `06:176` ("This passes to the limit `v → 0`").

With the notation of `DiskLimit.lean`: lower bounds on the upper tail of `D_k` (`limit_high`) and
upper bounds on its lower tail (`limit_left`) pass to `log M - log T`, at the cost of a constant
`1` in the level, and `|log(πd²)| + 1` in the left tail.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.PartEProof

open Transfer

variable {η : Mollifier} {vs : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}

/-- **The high values pass to the limit.** -/
theorem limit_high (hN : RefSeqLimit η vs N P Z₀) {d T : ℝ} (hd : 0 < d) (hT : 0 < T)
    (hpos : ∀ᵐ ω ∂P, 0 < (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal)
    (hγ : Tendsto (eqγ η vs N) atTop (𝓝 (flowFreeEnergy P Z₀ 1)))
    (hA' : Tendsto (eqA η vs N (T - 1 / 2)) atTop (𝓝 (flowSize P Z₀ 1 (T - 1 / 2))))
    {z b : ℝ} (hz : 0 ≤ z) {a : ℝ≥0∞}
    (hhigh : ∀ᶠ k in atTop, a ≤ N.P k {ω | eqγ η vs N k * T + z * eqA η vs N (T - 1 / 2) k - b ≤
      eqD η vs N T (d * Real.sqrt T) k ω}) :
    a ≤ P {ω | flowFreeEnergy P Z₀ 1 * T + z * flowSize P Z₀ 1 (T - 1 / 2) - b - 1 +
      Real.log (Real.pi * d ^ 2) ≤
        Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T} := by
  have hq : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT)
  set γ := flowFreeEnergy P Z₀ 1
  set A' := flowSize P Z₀ 1 (T - 1 / 2)
  set c := γ * T + z * A' - b - 1 / 2 + Real.log (Real.pi * d ^ 2) + Real.log T with hc
  have h := le_measure_log_ge (lawConv_leftDisk hN hT (d * Real.sqrt T))
    (fun k => (measurable_eqM hN hT _ k).aemeasurable)
    (measurable_flow_disk hN.2.2.1 0 T (measurableSet_leftDisk _)).aemeasurable
    (fun k => ae_eqM_pos hN hT hq k) hpos (c := c) (lam := 1 / 2) (by norm_num) (a := a) (by
      filter_upwards [hhigh, ev_close hγ (show 0 < 1 / (4 * T) by positivity),
        ev_close hA' (show 0 < 1 / (4 * (z + 1)) by positivity)] with k hk hγk hAk
      refine hk.trans (measure_mono_ae ?_)
      filter_upwards [ae_log_eqM hN hd hT k] with ω hlog hω
      have hω : eqγ η vs N k * T + z * eqA η vs N (T - 1 / 2) k - b ≤
        eqD η vs N T (d * Real.sqrt T) k ω := hω
      show c ≤ Real.log (eqM η vs N T (d * Real.sqrt T) k ω)
      have h1 : γ * T - 1 / 4 ≤ eqγ η vs N k * T := by
        have := mul_le_mul_of_nonneg_right hγk.1 hT.le
        rw [sub_mul, div_mul_eq_mul_div, one_mul, div_mul_cancel_right₀ hT.ne'] at this
        linarith
      have h2 : z * A' - 1 / 4 ≤ z * eqA η vs N (T - 1 / 2) k := by
        have := mul_le_mul_of_nonneg_left hAk.1 hz
        have h3 : z * (1 / (4 * (z + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        nlinarith
      rw [hlog, hc]
      linarith)
  refine h.trans (measure_mono fun ω hω => ?_)
  have hω : c - 1 / 2 ≤ Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal := hω
  show γ * T + z * A' - b - 1 + Real.log (Real.pi * d ^ 2) ≤
    Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T
  rw [hc] at hω
  linarith

/-- **The left tail passes to the limit.** -/
theorem limit_left (hN : RefSeqLimit η vs N P Z₀) {d T : ℝ} (hd : 0 < d) (hT : 0 < T)
    (hpos : ∀ᵐ ω ∂P, 0 < (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal)
    (hγ : Tendsto (eqγ η vs N) atTop (𝓝 (flowFreeEnergy P Z₀ 1)))
    (hA : Tendsto (eqA η vs N T) atTop (𝓝 (flowSize P Z₀ 1 T))) {F : ℝ → ℝ}
    (htail : ∀ᶠ k in atTop, ∀ y : ℝ, 0 ≤ y →
      N.P k {ω | eqD η vs N T (d * Real.sqrt T) k ω ≤ eqγ η vs N k * T - y * eqA η vs N T k} ≤
        ENNReal.ofReal (F y))
    {x : ℝ} (hx : |Real.log (Real.pi * d ^ 2)| + 1 ≤ x) :
    P {ω | Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T ≤
      flowFreeEnergy P Z₀ 1 * T - x * flowSize P Z₀ 1 T} ≤
        ENNReal.ofReal (F (x - (|Real.log (Real.pi * d ^ 2)| + 1))) := by
  have hq : 0 < d * Real.sqrt T := mul_pos hd (Real.sqrt_pos.2 hT)
  set γ := flowFreeEnergy P Z₀ 1
  set A := flowSize P Z₀ 1 T
  set a₁ := |Real.log (Real.pi * d ^ 2)| + 1 with ha₁
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  set c := γ * T - x * A + Real.log T with hc
  have h := measure_log_le_le (lawConv_leftDisk hN hT (d * Real.sqrt T))
    (measurable_flow_disk hN.2.2.1 0 T (measurableSet_leftDisk _)).aemeasurable
    (fun k => ae_eqM_pos hN hT hq k) hpos (c := c) (lam := 1 / 2) (by norm_num)
    (B := ENNReal.ofReal (F (x - a₁))) (by
      filter_upwards [htail, ev_close hγ (show 0 < 1 / (4 * T) by positivity),
        ev_close hA (show 0 < 1 / (4 * (x + 1)) by positivity)] with k hk hγk hAk
      refine (measure_mono_ae ?_).trans (hk (x - a₁) (by linarith))
      filter_upwards [ae_log_eqM hN hd hT k] with ω hlog hω
      have hω : Real.log (eqM η vs N T (d * Real.sqrt T) k ω) ≤ c + 1 / 2 := hω
      show eqD η vs N T (d * Real.sqrt T) k ω ≤
        eqγ η vs N k * T - (x - a₁) * eqA η vs N T k
      have h1 : eqγ η vs N k * T ≥ γ * T - 1 / 4 := by
        have := mul_le_mul_of_nonneg_right hγk.1 hT.le
        rw [sub_mul, div_mul_eq_mul_div, one_mul, div_mul_cancel_right₀ hT.ne'] at this
        linarith
      have h2 : x * eqA η vs N T k ≤ x * A + 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hAk.2 hx0
        have h3 : x * (1 / (4 * (x + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        nlinarith
      have hA1 := one_le_eqA η vs N T k
      have h4 : a₁ ≤ a₁ * eqA η vs N T k := le_mul_of_one_le_right (by positivity) hA1
      have h5 := neg_abs_le (Real.log (Real.pi * d ^ 2))
      rw [hlog, hc] at hω
      nlinarith)
  refine (measure_mono fun ω hω => ?_).trans h
  have hω : Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal - Real.log T ≤
    γ * T - x * A := hω
  show Real.log (Z₀ 0 T ω (leftDisk (d * Real.sqrt T))).toReal ≤ c
  rw [hc]
  linarith

end KPZ.SHF.PartEProof
