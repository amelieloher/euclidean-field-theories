module

public import Phi44.Statements.S8a.Reference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The denominators of the two coefficients of the flow are positive (paper lines 1680, 1736–1740, 1797–1800)

`betaCoef` and `betaPrimeCoef` (`StepObjects`, `e.beta`) are literal formulas which divide by `P̄_{m+1}`, by
`\overline{∂_t C_{m+1}⁻¹}` (inside `𝗉_{m+1}`) and by `-𝗌(∂_ν C_{m+1}⁻¹)`. `StepCoefficientDomains.Stmt` asserts that the three are
positive at every stiffness and every scheduled mass of a stop, with no energy involved: the arguments at which Proposition 8.12
(`S8b`) reads the coefficients. It is a consequence of Lemma 8.3, proved here from its statement
(`StepCoefficientDomains.of_partRef`).
-/

@[expose] public section

open Filter Topology

namespace Phi44

/-- **The domain of the two coefficients** (paper lines 1736–1740 and 1797–1800; used for Proposition 8.12, lines 2114–2124).
Not a numbered statement.

Paper: the totals of `∂_t C_m⁻¹` and `P_m` are `d_m²` and `d_m⁴`, and `|𝗌(∂_ν C_m⁻¹) + 2d_m²| ≤ C(t² + e^{-cL/ℓ_m})` (Lemma 8.3);
`e.beta` divides by `P̄_{m+1}` and `-𝗌(∂_ν C_{m+1}⁻¹)`, and `𝗉_{m+1}` by `\overline{∂_t C_{m+1}⁻¹}`.

Lean form: for the torus of depth `M`, a stop and `m < n`, at level `m + 1` (side `N' = levelSide Q b M (m + 1)`), at every
`ν ∈ [1/2, 2]` and the scheduled mass `t_{m+1} = s.sched (m + 1)`, which is the `b²t_m` of `betaCoef`, `betaPrimeCoef`
(`Stop.sched_succ`). `θ` is small depending on `b` only, as in the setting of Section 8 (line 1655): then `t_{m+1} ≤ θ` and
`e^{-cN'}` with `N' ≥ θ^{-1/2}` are small against `2d_{m+1}²`. -/
def StepCoefficientDomains.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ᶠ θ in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N' := levelSide Q b M (m + 1)
      let t' := s.sched (m + 1)
      0 < tensorTotal (quarticProfile b (m + 1) N' ν t') ∧
      0 < matrixTotal (refInvDerivT b (m + 1) N' ν t') ∧
      0 < -secondMoment (refInvDerivNu b (m + 1) N' ν t')

/-- `0 ≤ τ_m ≤ 2` for `b ≥ 3`. -/
private theorem tau_le_two {b : ℕ} (hb : 3 ≤ b) (m : ℕ) : 0 ≤ tau b m ∧ tau b m ≤ 2 := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hx0 : (0 : ℝ) ≤ ((b : ℝ) ^ 2)⁻¹ := by positivity
  have hx : ((b : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨Finset.sum_nonneg fun _ _ => pow_nonneg hx0 _, ?_⟩
  calc tau b m ≤ ∑ h ∈ Finset.range m, (1 / 2 : ℝ) ^ h :=
        Finset.sum_le_sum fun h _ => pow_le_pow_left₀ hx0 hx h
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
        have : (0 : ℝ) < (1 / 2) ^ m := by positivity
        linarith

/-- The mass at the levels `m ≤ n` of a stop is at most `θ` (paper line 398). -/
private theorem sched_le {b : ℕ} {θ : ℝ} {M : ℕ} (s : Stop b θ M) {m : ℕ} (hm : m ≤ s.n) : s.sched m ≤ θ := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (by have := s.three_le_b; omega : 1 ≤ b)
  calc s.sched m ≤ s.θ' * 1 :=
        mul_le_mul_of_nonneg_left (zpow_le_one_of_nonpos₀ hb (by omega)) s.θ'_pos.le
    _ ≤ θ := by rw [mul_one]; exact s.upper

/-- Lemma 8.3 gives the positivity of the three denominators. -/
theorem StepCoefficientDomains.of_partRef (h : ReferenceTotals.partRef.Stmt) : StepCoefficientDomains.Stmt := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  intro b _ hb hodd
  have hcont : Tendsto (fun θ : ℝ => C * (θ ^ 2 + √θ / c)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun θ : ℝ => C * (θ ^ 2 + √θ / c) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually_lt_const (by norm_num : (0 : ℝ) < 2 / 9),
    Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ hθ1
  intro Q _ hQ M s m hm ν hν N' t'
  have ht0 : 0 < t' := s.sched_pos _
  have htθ : t' ≤ θ := sched_le s hm
  have hM : m + 1 ≤ M := (Nat.succ_le_of_lt hm).trans s.n_le
  have hN2 : 1 ≤ t' * (N' : ℝ) ^ 2 := s.one_le_sched_mul_sq hQ hM
  have hNe : Even N' := hQ.2.2.1.mul_right _
  obtain ⟨-, -, -, -, hT, -, hP, -, hS, -⟩ := h b hb hodd N' hNe (m + 1) ν hν t' ⟨ht0, htθ.trans hθ1.2⟩ hN2
  obtain ⟨hτ0, hτ2⟩ := tau_le_two hb (m + 1)
  have hd : 0 < 1 + t' * tau b (m + 1) := by positivity
  -- `d² ≥ 1/9`
  have hd9 : (1 : ℝ) / 9 ≤ ((1 + t' * tau b (m + 1))⁻¹) ^ 2 := by
    have h3 : 1 + t' * tau b (m + 1) ≤ 3 := by nlinarith [hθ1.2]
    have : (3 : ℝ)⁻¹ ≤ (1 + t' * tau b (m + 1))⁻¹ := inv_anti₀ hd h3
    nlinarith
  -- `e^{-cN'} ≤ √θ / c`
  have hexp : Real.exp (-c * N') ≤ √θ / c := by
    have hN0 : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N')
    have h1 : 1 ≤ √θ * N' := by
      rw [← Real.sqrt_sq hN0.le, ← Real.sqrt_mul hθ1.1.le, Real.one_le_sqrt]
      exact hN2.trans (mul_le_mul_of_nonneg_right htθ (sq_nonneg _))
    have h2 : c * N' ≤ Real.exp (c * N') := by linarith [Real.add_one_le_exp (c * N')]
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by have := hθ1.1; positivity), inv_div]
    refine le_trans ?_ h2
    rw [div_le_iff₀ (Real.sqrt_pos.2 hθ1.1)]
    nlinarith
  refine ⟨by rw [hP]; positivity, by rw [hT]; positivity, ?_⟩
  have hsq : t' ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ ht0.le htθ 2
  have hb1 : C * (t' ^ 2 + Real.exp (-c * N')) ≤ C * (θ ^ 2 + √θ / c) :=
    mul_le_mul_of_nonneg_left (add_le_add hsq hexp) hC.le
  linarith [(abs_le.1 hS).2]

end Phi44
