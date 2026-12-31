module

public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Proposition.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityFatou
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityUnit
import KPZ.Proofs.SHF.Measurements.SpreadPath

/-!
# Proposition 4.1 of the SHF paper, Step 2: the heat masses of the limit measures

`paper-shf/sections/04-stationary.tex:138` (Step 2): "by Lemma 4.5(iv) the integrals
`∫ p_b(y - x) ν^{(k)}_0(dx) = e^{F_b(ν^{(k)}_0, y)}` converge in law to `∫ p_b(y - x) ν_0(dx) < ∞` …
By (e.unif.M) the variables `F_b(ν^{(k)}_0, y)` are bounded in every `L^p`, uniformly in `k`. So the
limit is positive almost surely, `F_b(ν^{(k)}_0, y) → F_b(ν_0, y)` in law, and the bound on its norm
follows by Fatou's lemma. Positivity and finiteness for all `(b, y)` at once follow from countably
many, since `p_b(y - x) ≤ C p_{b'}(y' - x)` for all `x` when `b < b'`." The same at every time `t`
(Step 3, last sentence, `04-stationary.tex:162`).

In the encoding the heat masses of the limit are observables of `StationaryConclusions` (the
convergence is part of the hypothesis, `IsStationaryLimitAlong`, in the form
`(heatMass b ν_t y).toReal`, which is `0` where the mass is infinite). The positivity of the limit of
`toReal` — obtained from the uniform `L^p` bound on the logarithms (`fatou_log`) — therefore gives
positivity **and** finiteness at once.

* `fddTendsto_single`: one coordinate of a convergence in finite-dimensional law;
* `eventually_seq`: along a strictly increasing `φ`, eventually `v ≤ 1`, `L ≥ 8`, `ε ≤ L`;
* `limit_bound`: `0 < ∫ p_b(y - x) ν_t(dx) < ∞` a.s. and `‖F_b(ν_t, y)‖_p ≤ C` on compact boxes;
* `heatKernel_shift_le`: `p_b(y - x) ≤ (b'/b) e^{|y|²/(2(b' - b))} p_{b'}(x)` for `b < b'`;
* `heatMass_pos_lt_top_all`: positivity and finiteness for all `(b, y)` from countably many.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- One coordinate of a convergence in finite-dimensional law converges in law. -/
public theorem fddTendsto_single {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ∀ k, J → Ω k → ℝ} {Z : J → Ω' → ℝ}
    (h : FddTendsto P X P' Z) (j : J) :
    TendstoInDistribution (fun k => X k j) atTop (Z j) P P' :=
  (h 1 fun _ => j).continuous_comp (continuous_apply (0 : Fin 1))

/-- Along a strictly increasing subsequence, eventually `v ≤ 1`, `L ≥ 8` and `ε ≤ L`. -/
public theorem eventually_seq {R : ℝ} (hR : 0 < R) (S : StationarySequence η R) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    ∀ᶠ k in atTop, S.v (φ k) ≤ 1 ∧ 8 ≤ S.side (φ k) ∧ S.eps (φ k) ≤ S.side (φ k) := by
  have hφt := hφ.tendsto_atTop
  have hv := ((tendsto_order.1 ((tendsto_v hR S).comp hφt)).2 1 one_pos)
  have hL := (S.tendsto_side.comp hφt).eventually (eventually_ge_atTop 8)
  have hε := ((tendsto_order.1 (S.tendsto_eps.comp hφt)).2 1 one_pos)
  filter_upwards [hv, hL, hε] with k hvk hLk hεk
  exact ⟨hvk.le, hLk, by
    change S.eps (φ k) < 1 at hεk
    change 8 ≤ S.side (φ k) at hLk
    linarith⟩

/-- **Step 2, Fatou** (`04-stationary.tex:138`): for limit data along a strictly increasing `φ`,
`0 < ∫ p_b(y - x) ν_t(dx) < ∞` almost surely and `‖F_b(ν_t, y)‖_p ≤ C` for `b ∈ [B⁻¹, B]`,
`t ≤ B`, `|y| ≤ B`, with `C = C(η, θ, B, p)`. -/
public theorem limit_bound (η : Mollifier) (θ : ℝ) {B p : ℝ} (hB : 1 ≤ B) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ (S : StationarySequence η (unitLength η θ)) (φ : ℕ → ℕ), StrictMono φ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω),
        FddTendsto (fun k => S.P (φ k))
          (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
          (stationaryObs ν Z) →
      ∀ (b : ℝ) (t : ℝ≥0) (y : Plane), B⁻¹ ≤ b → b ≤ B → (t : ℝ) ≤ B → ‖y‖ ≤ B →
        (∀ᵐ ω ∂P, 0 < (heatMass b (ν t ω) y).toReal) ∧
        eLpNorm (fun ω => measureHeight b (ν t ω) y) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal C := by
  have hR : 0 < unitLength η θ := Real.exp_pos _
  obtain ⟨C, -, hpre⟩ := prelimit_bound η hR hB hp
  refine ⟨C, ?_⟩
  intro S φ hφ Ω _ P _ ν Z hconv b t y hb hbB htB hy
  have hj := fddTendsto_single hconv (Sum.inr (Sum.inl (t, b, y)))
  refine fatou_log (X := fun k ω => (heatMass b (S.measure (φ k) t ω) y).toReal)
    (Y := fun ω => (heatMass b (ν t ω) y).toReal) hj (fun ω => ENNReal.toReal_nonneg) ?_ hp ?_
  · filter_upwards [eventually_seq hR S hφ] with k ⟨h1, h2, h3⟩
    exact (hpre S (φ k) h1 h2 h3 b t y hb hbB t.2 htB hy).1
  · filter_upwards [eventually_seq hR S hφ] with k ⟨h1, h2, h3⟩
    exact (hpre S (φ k) h1 h2 h3 b t y hb hbB t.2 htB hy).2

/-- `p_b(y - x) ≤ (b'/b) e^{|y|²/(2(b' - b))} p_{b'}(x)` for `0 < b < b'`. -/
public theorem heatKernel_shift_le {b b' : ℝ} (hb : 0 < b) (hbb : b < b') (x y : Plane) :
    heatKernel b (y - x) ≤
      b' / b * Real.exp (‖y‖ ^ 2 / (2 * (b' - b))) * heatKernel b' x := by
  have hb' : 0 < b' := hb.trans hbb
  have hd : 0 < b' - b := sub_pos.2 hbb
  have hpi := Real.pi_pos
  unfold heatKernel
  have hc : b' / b * (2 * Real.pi * b')⁻¹ = (2 * Real.pi * b)⁻¹ := by
    field_simp
  have hn : ‖x‖ ≤ ‖y - x‖ + ‖y‖ := by
    calc ‖x‖ = ‖y - (y - x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      _ = ‖y - x‖ + ‖y‖ := add_comm _ _
  set u := ‖y - x‖
  set w := ‖y‖
  have hu : 0 ≤ u := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hx2 : ‖x‖ ^ 2 ≤ (u + w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have key : -u ^ 2 / (2 * b) ≤ w ^ 2 / (2 * (b' - b)) + -‖x‖ ^ 2 / (2 * b') := by
    have h1 : -‖x‖ ^ 2 / (2 * b') ≥ -(u + w) ^ 2 / (2 * b') :=
      div_le_div_of_nonneg_right (neg_le_neg hx2) (by positivity)
    have h2 : -u ^ 2 / (2 * b) ≤ w ^ 2 / (2 * (b' - b)) + -(u + w) ^ 2 / (2 * b') := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg (u * (b' - b) - w * b), mul_pos hb hd, mul_pos hb hb', mul_pos hd hb']
    linarith
  calc (2 * Real.pi * b)⁻¹ * Real.exp (-u ^ 2 / (2 * b))
      ≤ (2 * Real.pi * b)⁻¹ * (Real.exp (w ^ 2 / (2 * (b' - b))) *
          Real.exp (-‖x‖ ^ 2 / (2 * b'))) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (by positivity)
    _ = b' / b * Real.exp (w ^ 2 / (2 * (b' - b))) *
          ((2 * Real.pi * b')⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * b'))) := by
        rw [← hc]
        ring

/-- **Positivity and finiteness for all `(b, y)` from countably many** (`04-stationary.tex:138`):
if `∫ p_{n+1} dν < ∞` for every `n ∈ ℕ` and `∫ p_1 dν > 0`, then `0 < ∫ p_b(y - x) ν(dx) < ∞` for
all `b > 0` and `y`. -/
public theorem heatMass_pos_lt_top_all {ν : Measure Plane}
    (hfin : ∀ n : ℕ, heatMass ((n : ℝ) + 1) ν 0 < ⊤) (hpos : 0 < heatMass 1 ν 0) :
    ∀ b : ℝ, 0 < b → ∀ y : Plane, 0 < heatMass b ν y ∧ heatMass b ν y < ⊤ := by
  intro b hb y
  have hν : ν ≠ 0 := by
    rintro rfl
    simp [heatMass] at hpos
  have hmeas : Measurable fun x : Plane => ENNReal.ofReal (heatKernel b (y - x)) :=
    ENNReal.measurable_ofReal.comp
      ((MeasurementsProof.continuous_heatKernel_space b).comp
        (continuous_const.sub continuous_id)).measurable
  refine ⟨?_, ?_⟩
  · unfold heatMass
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun x => ENNReal.ofReal (heatKernel b (y - x))) =
        Set.univ := by
      ext x
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ,
        iff_true]
      exact MeasurementsProof.heatKernel_pos' hb _
    rw [hsupp, Measure.measure_univ_pos]
    exact hν
  · set n : ℕ := Nat.ceil b
    have hbn : b < (n : ℝ) + 1 := (Nat.le_ceil b).trans_lt (lt_add_one _)
    set c := ((n : ℝ) + 1) / b * Real.exp (‖y‖ ^ 2 / (2 * ((n : ℝ) + 1 - b)))
    have hc : 0 ≤ c := by positivity
    calc heatMass b ν y
        ≤ ∫⁻ x, ENNReal.ofReal c * ENNReal.ofReal (heatKernel ((n : ℝ) + 1) (0 - x)) ∂ν := by
          unfold heatMass
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul hc, MeasurementsProof.heatKernel_zero_sub]
          exact ENNReal.ofReal_le_ofReal (heatKernel_shift_le hb hbn x y)
      _ = ENNReal.ofReal c * heatMass ((n : ℝ) + 1) ν 0 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin n)

end KPZ.SHF.StationaryProof
