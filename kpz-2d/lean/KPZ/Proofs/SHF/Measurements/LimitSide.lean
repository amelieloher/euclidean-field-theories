module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.Measurements.Spread
public import KPZ.Proofs.SHF.Measurements.Futures
public import KPZ.Proofs.SHF.Measurements.LogLaw

/-!
# The limit side of Proposition 5.3, given uniform prelimit moments

Source: `paper-shf/sections/05-coupling.tex:86-91` (Steps 1-2 of the proof of Proposition 5.3,
`p.meas`).

For limit data with `TwoFutureConclusions` along `φ`, assume that the prelimit heat masses
`∫ p_b(y - x) ν^{(k),i}_t(dx)` (both futures) are a.s. positive, and that their logarithms
`F_b(ν^{(k),i}_t, y)` have bounded fourth moments for large `k` ((e.unif.M); these are the
prelimit facts still to be derived from Lemma 4.3 at a general θ). Then (`limit_side`), with
`T = R²`:
* `𝒩_R < ∞`, (e.N.id), and `E[F_{2T}(ν^{(k)}_0,0) - F_T(ν^{(k)}_0,0)] → E[F_{2T}(ν_0,0) - F_T(ν_0,0)]`;
* for every `y`: `F_T(ν^1_T, y) ∈ L²`, `F_T(ν^1_T,0) F_T(ν^1_T,y)` integrable, the identity of
  (e.kappa.id), and `½E[U^{(k)}(0)U^{(k)}(y)] → κ_T(y)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.MeasurementsProof

/-- The heat-mass observables of the two futures: which future, the time, a positive heat time,
the point. -/
abbrev HeatIndex : Type := Bool × ℝ≥0 × {b : ℝ // 0 < b} × Plane

/-- The coordinate of `StationaryObs ⊕ StationaryObs` of a heat-mass observable. -/
def heatObs : HeatIndex → StationaryObs ⊕ StationaryObs
  | (true, t, b, y) => Sum.inl (Sum.inr (Sum.inl (t, b.1, y)))
  | (false, t, b, y) => Sum.inr (Sum.inr (Sum.inl (t, b.1, y)))

theorem enorm_pow_eq (a : ℝ) (n : ℕ) : ‖a‖ₑ ^ n = ENNReal.ofReal (|a| ^ n) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg a)]

/-- `|a - b|² ≤ 2 + a⁴ + b⁴`. -/
theorem enorm_sub_sq_le (a b : ℝ) :
    ‖a - b‖ₑ ^ 2 ≤ 2 + (‖a‖ₑ ^ 4 + ‖b‖ₑ ^ 4) := by
  rw [enorm_pow_eq, enorm_pow_eq, enorm_pow_eq, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sq_abs, show |a| ^ 4 = (a ^ 2) ^ 2 by rw [← sq_abs a]; ring,
    show |b| ^ 4 = (b ^ 2) ^ 2 by rw [← sq_abs b]; ring]
  nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]

/-- `|½(a - b)(c - d)|² ≤ a⁴ + b⁴ + c⁴ + d⁴`. -/
theorem enorm_half_mul_sq_le (a b c d : ℝ) :
    ‖(1 / 2 : ℝ) * ((a - b) * (c - d))‖ₑ ^ 2 ≤
      0 + ((‖a‖ₑ ^ 4 + ‖b‖ₑ ^ 4) + (‖c‖ₑ ^ 4 + ‖d‖ₑ ^ 4)) := by
  simp only [enorm_pow_eq, zero_add]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ∀ x : ℝ, |x| ^ 4 = (x ^ 2) ^ 2 := fun x => by rw [← sq_abs x]; ring
  rw [sq_abs, h4, h4, h4, h4]
  have hab : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have hcd : (c - d) ^ 2 ≤ 2 * (c ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (c + d)]
  have e : ((1 / 2 : ℝ) * ((a - b) * (c - d))) ^ 2 = (1 / 4) * ((a - b) ^ 2 * (c - d) ^ 2) := by
    ring
  rw [e]
  have hx : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hy : 0 ≤ (c - d) ^ 2 := sq_nonneg _
  have h1 : (a - b) ^ 2 * (c - d) ^ 2 ≤ ((a - b) ^ 2) ^ 2 / 2 + ((c - d) ^ 2) ^ 2 / 2 := by
    nlinarith [sq_nonneg ((a - b) ^ 2 - (c - d) ^ 2)]
  have h2 : ((a - b) ^ 2) ^ 2 ≤ 8 * ((a ^ 2) ^ 2 + (b ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), mul_le_mul hab hab hx (by positivity)]
  have h3 : ((c - d) ^ 2) ^ 2 ≤ 8 * ((c ^ 2) ^ 2 + (d ^ 2) ^ 2) := by
    nlinarith [sq_nonneg (c ^ 2 - d ^ 2), mul_le_mul hcd hcd hy (by positivity)]
  nlinarith

/-- A pointwise bound by a constant and a sum gives the bound on the integrals. -/
theorem lintegral_le_const_add_sum {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {F : Ω₀ → ℝ≥0∞} {A B : Ω₀ → ℝ≥0∞} (c : ℝ≥0∞)
    (hA : AEMeasurable A μ) (hF : ∀ ω, F ω ≤ c + (A ω + B ω)) :
    ∫⁻ ω, F ω ∂μ ≤ c + ((∫⁻ ω, A ω ∂μ) + ∫⁻ ω, B ω ∂μ) :=
  calc ∫⁻ ω, F ω ∂μ ≤ ∫⁻ ω, c + (A ω + B ω) ∂μ := lintegral_mono hF
    _ = c + ((∫⁻ ω, A ω ∂μ) + ∫⁻ ω, B ω ∂μ) := by
        rw [lintegral_add_left measurable_const, lintegral_add_left' hA, lintegral_const,
          measure_univ, mul_one]

theorem memLp_of_lintegral_pow {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {f : Ω₀ → ℝ}
    (hf : AEStronglyMeasurable f μ) {n : ℕ} (hn : n ≠ 0) (h : ∫⁻ ω, ‖f ω‖ₑ ^ n ∂μ ≠ ⊤) :
    MemLp f n μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by exact_mod_cast hn) (by simp)]
  · simpa only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] using h.lt_top
  · exact hf

theorem rpow_four (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
  rw [← ENNReal.rpow_natCast]; norm_num

variable {η : Mollifier} {θ : ℝ} {S : TwoFutureSequence η (unitLength η θ)} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν1 ν2 : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω}
  {Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}

/-- **The limit side of Proposition 5.3** (Steps 1-2 for the limit objects, and the convergence of
the means), given a.s. positive prelimit heat masses whose logarithms have bounded fourth moments
for large `k`, for both futures. -/
theorem limit_side (hC : TwoFutureConclusions η θ S φ P ν1 ν2 Z1 Z2 Ψ)
    (hpos1 : ∀ k t (b : ℝ) y, 0 < b →
      ∀ᵐ ω ∂S.P (φ k), 0 < (heatMass b (S.measure (φ k) t ω) y).toReal)
    (hpos2 : ∀ k t (b : ℝ) y, 0 < b → ∀ᵐ ω ∂S.P (φ k),
      0 < (heatMass b (heightMeasure (S.H2 (φ k)) (unitLength η θ) t ω) y).toReal)
    (hmom1 : ∀ t (b : ℝ) y, 0 < b → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ ω, ‖measureHeight b (S.measure (φ k) t ω) y‖ₑ ^ 4 ∂S.P (φ k) ≤ ENNReal.ofReal M)
    (hmom2 : ∀ t (b : ℝ) y, 0 < b → ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ ω, ‖measureHeight b (heightMeasure (S.H2 (φ k)) (unitLength η θ) t ω) y‖ₑ ^ 4
        ∂S.P (φ k) ≤ ENNReal.ofReal M)
    {R : ℝ} (hR : 0 < R) :
    let T := (R ^ 2).toNNReal
    let X : Plane → Ω → ℝ := fun y ω => measureHeight (R ^ 2) (ν1 T ω) y
    (limitSpreadENN P (ν1 0) R < ⊤ ∧
      limitSpread P (ν1 0) R = 1 + (∫ ω, (measureHeight (2 * R ^ 2) (ν1 0 ω) 0 -
        measureHeight (R ^ 2) (ν1 0 ω) 0) ∂P) / Real.log 2 ∧
      Tendsto (fun k => ∫ ω, (measureHeight (2 * R ^ 2) (S.measure (φ k) 0 ω) 0 -
        measureHeight (R ^ 2) (S.measure (φ k) 0 ω) 0) ∂S.P (φ k)) atTop
        (𝓝 (∫ ω, (measureHeight (2 * R ^ 2) (ν1 0 ω) 0 - measureHeight (R ^ 2) (ν1 0 ω) 0) ∂P))) ∧
    ∀ y : Plane, MemLp (X y) 2 P ∧ Integrable (fun ω => X 0 ω * X y ω) P ∧
      futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y =
        ∫ ω, (X 0 ω - (P[X 0 | measureSigma (ν1 0)]) ω) *
          (X y ω - (P[X y | measureSigma (ν1 0)]) ω) ∂P ∧
      Tendsto (fun k => ∫ ω, (1 / 2 : ℝ) *
        ((measureHeight (R ^ 2) (S.measure (φ k) T ω) 0 -
            measureHeight (R ^ 2) (heightMeasure (S.H2 (φ k)) (unitLength η θ) T ω) 0) *
          (measureHeight (R ^ 2) (S.measure (φ k) T ω) y -
            measureHeight (R ^ 2) (heightMeasure (S.H2 (φ k)) (unitLength η θ) T ω) y))
          ∂S.P (φ k)) atTop (𝓝 (futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y)) := by
  intro T X
  -- the heat masses as one family
  set Yk : ∀ k, HeatIndex → S.Ω (φ k) → ℝ := fun k j => Sum.elim
      (stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)))
      (stationaryObs (fun t => heightMeasure (S.H2 (φ k)) (unitLength η θ) t)
        (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k)))) (heatObs j) with hYk
  set Yl : HeatIndex → Ω → ℝ := fun j =>
    Sum.elim (stationaryObs ν1 Z1) (stationaryObs ν2 Z2) (heatObs j) with hYl
  have hF : FddTendsto (fun k => S.P (φ k)) Yk P Yl := fun n j => hC.2.2.2 n (heatObs ∘ j)
  have hposJ : ∀ k j, ∀ᵐ ω ∂S.P (φ k), 0 < Yk k j ω := by
    rintro k ⟨_ | _, t, ⟨b, hb⟩, y⟩
    exacts [hpos2 k t b y hb, hpos1 k t b y hb]
  have hmomJ : ∀ j, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∫⁻ ω, ‖Real.log (Yk k j ω)‖ₑ ^ 4 ∂S.P (φ k) ≤ ENNReal.ofReal M := by
    rintro ⟨_ | _, t, ⟨b, hb⟩, y⟩
    exacts [hmom2 t b y hb, hmom1 t b y hb]
  have htight : ∀ j, TightNearZero (fun k => Yk k j) (fun k => S.P (φ k)) := by
    intro j
    obtain ⟨M, hM⟩ := hmomJ j
    refine tightNearZero_of_log_moment (aemeasurable_of_fddTendsto hF j).1 (fun k => hposJ k j)
      (p := 4) (by norm_num) (le_max_right M 0) (hM.mono fun k hk => ?_)
    simp only [rpow_four]
    exact hk.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hL := fddTendsto_log hF htight
  have hlpos : ∀ j, ∀ᵐ ω ∂P, 0 < Yl j ω := fun j => ae_pos_of_fddTendsto hF j (htight j)
  have hmeasL : ∀ k j, AEMeasurable (fun ω => ‖Real.log (Yk k j ω)‖ₑ ^ 4) (S.P (φ k)) :=
    fun k j => ((aemeasurable_of_fddTendsto hL j).1 k).enorm.pow_const 4
  -- moment bounds for the logarithms in the limit
  have hlimL : ∀ j, ∃ M : ℝ, ∫⁻ ω, ‖Real.log (Yl j ω)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal M := by
    intro j
    obtain ⟨M, hM⟩ := hmomJ j
    have hc := (hL 1 (fun _ => j)).continuous_comp (g := fun x : Fin 1 → ℝ => x 0)
      (continuous_apply 0)
    exact ⟨M, KPZ.SHF.TendstoInDistribution.lintegral_enorm_pow_le hc hM⟩
  have hmemL : ∀ j, MemLp (fun ω => Real.log (Yl j ω)) 2 P := by
    intro j
    obtain ⟨M, hM⟩ := hlimL j
    have h4 : MemLp (fun ω => Real.log (Yl j ω)) (4 : ℕ) P :=
      memLp_of_lintegral_pow (aemeasurable_of_fddTendsto hL j).2.aestronglyMeasurable
        (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)
    exact h4.mono_exponent (by norm_num)
  have hR2 : 0 < R ^ 2 := by positivity
  set jT : HeatIndex := (true, 0, ⟨R ^ 2, hR2⟩, 0)
  set j2T : HeatIndex := (true, 0, ⟨2 * R ^ 2, by positivity⟩, 0)
  set j8T : HeatIndex := (true, 0, ⟨8 * (R ^ 2), by positivity⟩, 0)
  refine ⟨?_, fun y => ?_⟩
  · -- Step 1
    obtain ⟨M1, hM1⟩ := hmomJ jT
    obtain ⟨M2, hM2⟩ := hmomJ j2T
    have hconv := tendsto_integral_of_fddTendsto hL ![j2T, jT]
      (G := fun x => x 0 - x 1) (by fun_prop)
      (M := 2 + (ENNReal.ofReal M2 + ENNReal.ofReal M1)) (by finiteness) (by
        filter_upwards [hM1, hM2] with k h1 h2
        refine (lintegral_le_const_add_sum (B := fun ω => ‖Real.log (Yk k jT ω)‖ₑ ^ 4) 2
          (hmeasL k j2T) fun ω => enorm_sub_sq_le _ _).trans ?_
        gcongr)
    have hgood : ∀ᵐ ω ∂P, heatMass (8 * R ^ 2) (ν1 0 ω) 0 < ⊤ ∧ 0 < heatMass (R ^ 2) (ν1 0 ω) 0 := by
      filter_upwards [hlpos j8T, hlpos jT] with ω h8 h1
      exact ⟨(ENNReal.toReal_pos_iff.1 h8).2, (ENNReal.toReal_pos_iff.1 h1).1⟩
    have hint : Integrable (fun ω => measureHeight (2 * R ^ 2) (ν1 0 ω) 0 -
        measureHeight (R ^ 2) (ν1 0 ω) 0) P :=
      ((hmemL j2T).sub (hmemL jT)).integrable (by norm_num)
    obtain ⟨h1, h2⟩ := limitSpread_eq (hC.1.2.1 0) hR hgood hint
    exact ⟨h1, h2, hconv.1⟩
  · -- Step 2
    set a0 : HeatIndex := (true, T, ⟨R ^ 2, hR2⟩, 0)
    set b0 : HeatIndex := (false, T, ⟨R ^ 2, hR2⟩, 0)
    set ay : HeatIndex := (true, T, ⟨R ^ 2, hR2⟩, y)
    set by' : HeatIndex := (false, T, ⟨R ^ 2, hR2⟩, y)
    have hX0 : MemLp (X 0) 2 P := hmemL a0
    have hXy : MemLp (X y) 2 P := hmemL ay
    obtain ⟨-, -, hcov⟩ := futureCovariance_eq_condCov hC.2.1.random_one hC.2.1 hC.1.2.2.2.1
      T (R ^ 2) y hX0 hXy
    refine ⟨hXy, hX0.integrable_mul hXy, hcov, ?_⟩
    obtain ⟨Ma, hMa⟩ := hmomJ a0
    obtain ⟨Mb, hMb⟩ := hmomJ b0
    obtain ⟨Mc, hMc⟩ := hmomJ ay
    obtain ⟨Md, hMd⟩ := hmomJ by'
    have hconv := tendsto_integral_of_fddTendsto hL ![a0, b0, ay, by']
      (G := fun x => (1 / 2 : ℝ) * ((x 0 - x 1) * (x 2 - x 3))) (by fun_prop)
      (M := 0 + ((ENNReal.ofReal Ma + ENNReal.ofReal Mb) +
        (ENNReal.ofReal Mc + ENNReal.ofReal Md))) (by finiteness) (by
        filter_upwards [hMa, hMb, hMc, hMd] with k h1 h2 h3 h4
        refine (lintegral_le_const_add_sum
          (A := fun ω => ‖Real.log (Yk k a0 ω)‖ₑ ^ 4 + ‖Real.log (Yk k b0 ω)‖ₑ ^ 4)
          (B := fun ω => ‖Real.log (Yk k ay ω)‖ₑ ^ 4 + ‖Real.log (Yk k by' ω)‖ₑ ^ 4)
          0 ((hmeasL k a0).add (hmeasL k b0)) fun ω => enorm_half_mul_sq_le _ _ _ _).trans ?_
        rw [lintegral_add_left' (hmeasL k a0), lintegral_add_left' (hmeasL k ay)]
        gcongr)
    have hlim : ∫ ω, (fun x : Fin 4 → ℝ => (1 / 2 : ℝ) * ((x 0 - x 1) * (x 2 - x 3)))
        (fun i => Real.log (Yl (![a0, b0, ay, by'] i) ω)) ∂P =
        futureCovariance P (ν1 T) (ν2 T) (R ^ 2) y := by
      rw [futureCovariance, ← integral_const_mul]
      rfl
    rw [hlim] at hconv
    exact hconv.1

end KPZ.SHF.MeasurementsProof
