module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Statements.Window
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityWindow
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments

/-!
# Proposition 4.1 of the SHF paper, Step 2: the uniform bounds in the unit `R_*(θ)`

`paper-shf/sections/04-stationary.tex:138` uses (e.unif.M) of Lemma 4.3 for the measures
`ν^{(k)}_t`. `Stationary.partRegularity.Stmt` is stated for the data of Theorem A at every `θ`,
with `ν^{(k)}_t = e^{H_t - F_{R²}(H_0, 0)} dx` and `ε_k e^{2π/v_k} = R = R_*(θ)` (Theorem A is
"the proposition in the unit of length `R_*(θ)`", `04-stationary.tex:55`). Here (e.unif.M) is proved
directly in the original unit:

* `window_of_length`: `(ε, v)` with `ε e^{2π/v} = R`, `v ≤ 1`, lies in the window
  `𝔉(1 + |log R|)`;
* `prelimit_bound`: for `v_k ≤ 1`, `L_k ≥ 8`, `ε_k ≤ L_k`, almost surely
  `0 < ∫ p_b(y - x) ν^{(k)}_t(dx) < ∞`, and `‖F_b(ν^{(k)}_t, y)‖_p ≤ C` for `b ∈ [B⁻¹, B]`,
  `t ∈ [0, B]`, `|y| ≤ B`, with `C = C(η, R, B, p)`: since
  `F_b(ν_t, y) = (F_b(H_t, y) - F_1(H_0, 0)) - (F_{R²}(H_0, 0) - F_1(H_0, 0))`, both brackets are
  bounded by `smoothed_increment_bound_window`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

open UniformBoundsProof

variable {η : Mollifier}

/-- `(ε, v)` with `ε e^{2π/v} = R` and `v ≤ 1` lies in the window `𝔉(1 + |log R|)`. -/
public theorem window_of_length {R ε v : ℝ} (hε : 0 < ε) (hv : 0 < v)
    (hv1 : v ≤ 1) (h : lengthOf ε v = R) : Window (1 + |Real.log R|) ε v where
  d_pos := hε
  v_pos := hv
  v_le := hv1.trans (le_add_of_nonneg_right (abs_nonneg _))
  log_le := by
    rw [lengthOf] at h
    have hlog : Real.log (1 / ε) = 2 * Real.pi / v - Real.log R := by
      rw [← h, Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    rw [hlog]
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    have h2 : (2 * Real.pi)⁻¹ * -Real.log R ≤ |Real.log R| := by
      rcases le_total 0 (-Real.log R) with hn | hn
      · calc (2 * Real.pi)⁻¹ * -Real.log R ≤ 1 * -Real.log R :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hπ) hn
          _ ≤ |Real.log R| := by rw [one_mul]; exact neg_le_abs _
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (abs_nonneg _)
    rw [mul_sub, h1]
    linarith

/-- **(e.unif.M) in the unit `R`**: for `v_k ≤ 1`, `L_k ≥ 8`, `ε_k ≤ L_k`, the heat masses of
`ν^{(k)}_t` are positive and finite, and `‖F_b(ν^{(k)}_t, y)‖_p ≤ C` for `b ∈ [B⁻¹, B]`,
`t ∈ [0, B]`, `|y| ≤ B`. -/
public theorem prelimit_bound (η : Mollifier) {R : ℝ} (hR : 0 < R) {B p : ℝ} (hB : 1 ≤ B)
    (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ (S : StationarySequence η R) (k : ℕ),
      S.v k ≤ 1 → 8 ≤ S.side k → S.eps k ≤ S.side k →
      ∀ (b t : ℝ) (y : Plane), B⁻¹ ≤ b → b ≤ B → 0 ≤ t → t ≤ B → ‖y‖ ≤ B →
        (∀ᵐ ω ∂S.P k, 0 < (heatMass b (S.measure k t ω) y).toReal) ∧
        eLpNorm (fun ω => measureHeight b (S.measure k t ω) y) (ENNReal.ofReal p) (S.P k) ≤
          ENNReal.ofReal C := by
  set B' := max B (max (R ^ 2) (R ^ 2)⁻¹) with hB'
  have hR2 : 0 < R ^ 2 := by positivity
  have hBB' : B ≤ B' := le_max_left _ _
  have hB'1 : 1 ≤ B' := hB.trans hBB'
  have hB'0 : 0 < B' := zero_lt_one.trans_le hB'1
  have hR2B : R ^ 2 ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have hRiB : (R ^ 2)⁻¹ ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  have hBR : B'⁻¹ ≤ R ^ 2 := inv_le_of_inv_le₀ hR2 hRiB
  obtain ⟨K, hK, hmain⟩ := smoothed_increment_bound_window η (V := 1 + |Real.log R|)
    (le_add_of_nonneg_right (abs_nonneg _)) hB'1 hp
  refine ⟨K + K, by positivity, ?_⟩
  intro S k hv hL hεL b t y hb hbB ht htB hy
  have hb0 : 0 < b := (inv_pos.2 (zero_lt_one.trans_le hB)).trans_le hb
  have hb' : B'⁻¹ ≤ b := (inv_anti₀ (zero_lt_one.trans_le hB) hBB').trans hb
  have hl8 : 8 ≤ ENNReal.ofReal (S.side k) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hL
  have hl0 : 0 < ENNReal.ofReal (S.side k) := lt_of_lt_of_le (by norm_num) hl8
  have hlt : ENNReal.ofReal (S.side k) < ⊤ := ENNReal.ofReal_lt_top
  have hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) := ENNReal.ofReal_le_ofReal hεL
  have hw := window_of_length (S.eps_pos k) (S.v_pos k) hv (S.length_eq k)
  have hH := S.stationary k
  have h₁ := hmain (S.eps k) (S.v k) hw _ hl8 hlt hdl (S.Ω k) (S.P k) (S.ξ k) (S.H k)
    (S.white k) hH b t y hb' (hbB.trans hBB') ht (htB.trans hBB') (hy.trans hBB')
  have h₂ := hmain (S.eps k) (S.v k) hw _ hl8 hlt hdl (S.Ω k) (S.P k) (S.ξ k) (S.H k)
    (S.white k) hH (R ^ 2) 0 0 hBR hR2B le_rfl hB'0.le (by simp [hB'0.le])
  have hbd := bounded_ae hl0 hlt hH t
  refine ⟨?_, ?_⟩
  · filter_upwards [hbd] with ω ⟨C', hC'⟩
    unfold StationarySequence.measure heightMeasure
    rw [heatMass_withDensity hb0 (S.H k t ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hC' x)), ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact Real.exp_pos _
  · have hae : (fun ω => measureHeight b (S.measure k t ω) y) =ᵐ[S.P k]
        (fun ω => smoothedHeight b (S.H k t ω) y - smoothedHeight 1 (S.H k 0 ω) 0) -
          (fun ω => smoothedHeight (R ^ 2) (S.H k 0 ω) 0 - smoothedHeight 1 (S.H k 0 ω) 0) := by
      filter_upwards [hbd] with ω ⟨C', hC'⟩
      unfold StationarySequence.measure heightMeasure
      rw [measureHeight_withDensity hb0 (S.H k t ω).continuous.measurable
        (fun x => (le_abs_self _).trans (hC' x))]
      simp only [Pi.sub_apply]
      ring
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_sub_le hp1).trans ?_
    rw [ENNReal.ofReal_add hK.le hK.le]
    exact add_le_add h₁ h₂

end KPZ.SHF.StationaryProof
