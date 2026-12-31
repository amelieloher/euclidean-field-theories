module

public import Phi44Eps.Statements.S15.ResponseStatements
public import Phi44Eps.Statements.S16.Facts
public import Phi44Eps.Statements.S18A.CostStatements
public import Phi44Eps.Statements.P1b.CriticalDynamicsStmt
public import Phi44Eps.Statements.P1b.DynamicExponentStmt

/-!
# Logarithms of critical costs

Tools for Theorem G (`paper/phi44eps.tex`, lines 7994–8000).
* `exists_settings`: the constants of a statement on critical costs can be chosen, with one length `s₀` for all couplings.
* `tendsto_log_div_of_cost`: "We divide by `log L(κ)` and by `log L` and use (e.exist.growth)" (line 7999).
* `critical_numbers_eq`: the length and the mobility of a critical dynamics are those of the critical limit of the responses on tori.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace TheoremG

/-- The constants can be chosen, and then one length `s₀` is admissible for all couplings and all small `ε` (line 5975: `s₀ = R_* e^{C/ḡ}`). So no statement of the form `ForCriticalSettings` is vacuous. -/
theorem exists_settings {P : (ℝ → ℝ) → ℝ → (ℝ≥0∞ → ℝ → Prop) → Prop} (h : ForCriticalSettings P) (hs : ObsStartLength.Stmt) :
    ∃ (C : ℝ → ℝ) (s₀ ε₁ : ℝ), (∀ s, 0 < C s) ∧ 0 < s₀ ∧ 0 < ε₁ ∧ ∀ ε ∈ Set.Ioo 0 ε₁, ∃ S : ℝ≥0∞ → ℝ → Prop, P C ε S ∧ ∀ g : ℝ≥0∞, 0 < g → S g s₀ := by
  obtain ⟨gb, hgb, r₀, C, hr₀, hC, h⟩ := h
  obtain ⟨A, hA, hs⟩ := hs
  obtain ⟨Rs, ⟨ε₂, hε₂, hs⟩, hR⟩ := (hs.and (eventually_ge_atTop r₀)).exists
  obtain ⟨ε₃, hε₃, h⟩ := h Rs hR
  have hR0 : 0 < Rs := hr₀.trans_le hR
  set b := min gb 1 with hb
  have hb0 : 0 < b := lt_min hgb one_pos
  refine ⟨C, Rs * Real.exp (A / b), min (min ε₂ ε₃) (b / A), hC, by positivity, lt_min (lt_min hε₂ hε₃) (by positivity), fun ε hε => ⟨_, h ε hε.1 ?_, fun g hg => ⟨?_, fun R hR' => ?_⟩⟩⟩
  · exact hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact le_mul_of_one_le_right hR0.le (Real.one_le_exp (by positivity))
  · exact (hs ε g b hε.1 (hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))) hg hb0 (min_le_right _ _) (hε.2.le.trans (min_le_right _ _)) R hR').trans (min_le_left _ _)

/-- If a time `t` is comparable with `L^β N(L)`, where `log N(R)/log R → γ`, then `log t/log L → β + γ`. -/
theorem tendsto_log_div_of_cost {ι : Type*} {l : Filter ι} {N : ℝ → ℝ≥0∞} {L t : ι → ℝ} {γ β C C' R₀ : ℝ} (hN0 : ∀ R, R₀ ≤ R → N R ∈ Set.Ioo 0 ⊤)
    (hN : Tendsto (fun R => Real.log (N R).toReal / Real.log R) atTop (𝓝 γ)) (hL : Tendsto L l atTop) (hC : 0 < C) (hC' : 0 < C')
    (h1 : ∀ᶠ i in l, .ofReal (L i ^ β) * N (L i) ≤ .ofReal (C * t i)) (h2 : ∀ᶠ i in l, .ofReal (t i) ≤ .ofReal (C' * L i ^ β) * N (L i)) :
    Tendsto (fun i => Real.log (t i) / Real.log (L i)) l (𝓝 (β + γ)) := by
  have hl : Tendsto (fun i => Real.log (L i)) l atTop := Real.tendsto_log_atTop.comp hL
  have lim : ∀ c : ℝ, Tendsto (fun i => β + Real.log (N (L i)).toReal / Real.log (L i) + c / Real.log (L i)) l (𝓝 (β + γ)) := fun c => by
    simpa using (tendsto_const_nhds.add (hN.comp hL)).add (hl.const_div_atTop c)
  have key : ∀ᶠ i in l, 0 < Real.log (L i) ∧ β * Real.log (L i) + Real.log (N (L i)).toReal - Real.log C ≤ Real.log (t i) ∧
      Real.log (t i) ≤ β * Real.log (L i) + Real.log (N (L i)).toReal + Real.log C' := by
    filter_upwards [h1, h2, hL.eventually_ge_atTop R₀, hL.eventually_gt_atTop 1] with i a1 a2 a3 a4
    have hn := hN0 _ a3
    have n0 : 0 < (N (L i)).toReal := ENNReal.toReal_pos hn.1.ne' hn.2.ne
    have p0 : 0 < L i ^ β := Real.rpow_pos_of_pos (by linarith) β
    rw [← ENNReal.ofReal_toReal hn.2.ne, ← ENNReal.ofReal_mul p0.le, ENNReal.ofReal_le_ofReal_iff'] at a1
    rw [← ENNReal.ofReal_toReal hn.2.ne, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at a2
    have b1 : L i ^ β * (N (L i)).toReal ≤ C * t i := a1.resolve_right (not_le.2 (by positivity))
    have t0 : 0 < t i := pos_of_mul_pos_right ((by positivity : 0 < L i ^ β * (N (L i)).toReal).trans_le b1) hC.le
    have c1 := Real.log_le_log (by positivity) b1
    have c2 := Real.log_le_log t0 a2
    rw [Real.log_mul p0.ne' n0.ne', Real.log_rpow (by linarith), Real.log_mul hC.ne' t0.ne'] at c1
    rw [Real.log_mul (by positivity) n0.ne', Real.log_mul hC'.ne' p0.ne', Real.log_rpow (by linarith)] at c2
    exact ⟨Real.log_pos a4, by linarith, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-Real.log C)) (lim (Real.log C')) ?_ ?_
  · filter_upwards [key] with i ⟨h, a, _⟩
    rw [le_div_iff₀ h]; field_simp; linarith
  · filter_upwards [key] with i ⟨h, _, a⟩
    rw [div_le_iff₀ h]; field_simp; linarith

/-- The numbers of the critical dynamics are those of the critical limit of the responses, which define `γ(ε)`. -/
theorem critical_numbers_eq (hR : ResponseLimits.Stmt) (hM : MobilityOfResponse.Stmt) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Site → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → Field} (h : IsCriticalDynamics ε g W φ P) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun p : ℝ × ℕ+ => torusSpinResponse ε g p.1 p.2 κ (zeroWave p.2)) (criticalLimit ε g) (𝓝 (criticalZeroResponse ε g κ)) ∧ 0 < criticalZeroResponse ε g κ ∧
      responseLength ε (criticalZeroResponse ε g) κ = relaxLength ε φ P κ ∧ responseInvMobility (criticalZeroResponse ε g) κ = invMobility φ P κ := by
  obtain ⟨h1, h2, h3, -⟩ := hR ε hε g hg hg' Ω P W φ h κ hκ
  obtain ⟨m1, m2, -⟩ := hM ε hε g hg hg' Ω P W φ h κ hκ
  have e : criticalZeroResponse ε g κ = ∑' x, responseKernel φ P κ 0 x := h1.limUnder_eq
  have pos : 0 < criticalZeroResponse ε g κ := by rw [e]; exact pos_of_mul_pos_right (m2 ▸ m1.pos) hκ.le
  refine ⟨e ▸ h1, pos, tendsto_nhds_unique ?_ h2, ?_⟩
  · exact (e ▸ h1).rpow_const (.inl pos.ne')
  · rw [responseInvMobility, invMobility, m2, e]

/-- Theorem F gives a critical dynamics, with its critical initial law, for every coupling. -/
theorem exists_criticalDynamics (hF : CriticalDynamics.Stmt) : ∃ ε₁ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₁, ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → CriticalObjectsWellDefined ε g ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsProbabilityMeasure P ∧ IsCriticalDynamics ε g W φ P := by
  obtain ⟨ε₁, h1, h⟩ := hF
  refine ⟨ε₁, h1, fun ε hε g hg hg' => ?_⟩
  obtain ⟨a, -, ⟨Ω, _, P, W, φ₀, hP, hd⟩, Q, -, -, -, -, -, H⟩ := h ε hε g hg hg'
  obtain ⟨φ, h0, hφ⟩ := (H Ω P W φ₀ hd).1
  exact ⟨a, Ω, _, P, W, φ, hP, ⟨h0 ▸ hd, hφ⟩⟩

/-- A bound by `c x` with `c > 0` remains true for a larger constant. -/
theorem le_ofReal_mul_of_le {c c' x : ℝ} {y : ℝ≥0∞} (h0 : 0 < c ∧ c ≤ c') (hy : y ≤ .ofReal (c * x)) : y ≤ .ofReal (c' * x) := by
  rcases le_total 0 x with hx | hx
  · exact hy.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h0.2 hx))
  · exact (hy.trans (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0.1.le hx)).le).trans zero_le

/-! ### The statements of Section 18 on critical costs hold for one choice of the constants -/

/-- The statement of Proposition 18.3 remains true for larger constants. -/
theorem monotone_exponent : IsMonotoneInConstants fun _ ε S => ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → S g s₀ →
    (∀ R : ℝ, 4 * s₀ ≤ R → criticalCost ε g s₀ R ∈ Set.Ioo 0 ⊤) ∧ Tendsto (fun R : ℝ => Real.log (criticalCost ε g s₀ R).toReal / Real.log R) atTop (𝓝 γ) := by
  rintro C C' ε S S' - hS ⟨γ, hγ, h⟩
  exact ⟨γ, hγ, fun g s₀ hg hs => h g s₀ hg (hS g s₀ hs)⟩

/-- The bounds of Proposition 18.6 on the mobility remain true for larger constants. -/
theorem monotone_mobility : IsMonotoneInConstants fun C ε S => ∀ (g : ℝ≥0∞) (s₀ : ℝ), 0 < g → g < ⊤ → S g s₀ → ∃ Cg : ℝ, 0 < Cg ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ᶠ κ in 𝓝[>] (0 : ℝ), criticalCost ε g s₀ (relaxLength ε φ P κ) ≤ .ofReal (C s₀ * invMobility φ P κ) ∧
        .ofReal (invMobility φ P κ) ≤ .ofReal Cg * criticalCost ε g s₀ (relaxLength ε φ P κ) := by
  intro C C' ε S S' hC hS h g s₀ hg hg' hs
  obtain ⟨D, hD, h⟩ := h g s₀ hg hg' (hS g s₀ hs)
  exact ⟨D, hD, fun Ω _ P _ W φ hφ => (h Ω P W φ hφ).mono fun κ h => ⟨le_ofReal_mul_of_le (hC s₀) h.1, h.2⟩⟩

/-- The quotient of the logarithms of `a(κ)` and `L(κ)` tends to the number of Proposition 18.3. -/
theorem tendsto_quotient_of_cost {ε γ s₀ c C' : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℝ≥0 → Ω → Field}
    (hγ : (∀ R : ℝ, 4 * s₀ ≤ R → criticalCost ε g s₀ R ∈ Set.Ioo 0 ⊤) ∧ Tendsto (fun R : ℝ => Real.log (criticalCost ε g s₀ R).toReal / Real.log R) atTop (𝓝 γ))
    (hL : Tendsto (relaxLength ε φ P) (𝓝[>] 0) atTop) (hc : 0 < c) (hC' : 0 < C')
    (h : ∀ᶠ κ in 𝓝[>] (0 : ℝ), criticalCost ε g s₀ (relaxLength ε φ P κ) ≤ .ofReal (c * invMobility φ P κ) ∧
      .ofReal (invMobility φ P κ) ≤ .ofReal C' * criticalCost ε g s₀ (relaxLength ε φ P κ)) :
    Tendsto (fun κ => Real.log (invMobility φ P κ) / Real.log (relaxLength ε φ P κ)) (𝓝[>] 0) (𝓝 γ) := by
  simpa using tendsto_log_div_of_cost (β := 0) hγ.1 hγ.2 hL hc hC' (h.mono fun κ h => by simpa using h.1) (h.mono fun κ h => by simpa using h.2)

end TheoremG

end Phi44Eps.Proofs
