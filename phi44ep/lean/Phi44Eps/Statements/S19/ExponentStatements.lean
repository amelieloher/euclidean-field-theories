module

public import Phi44Eps.Statements.P1b.DynamicExponentStmt

/-!
# Proposition 19.1: the upper bound for the exponent (`p.upper`, paper, lines 8006–8019)

The proposition has two sentences. The first one, e.upper, is about the inverse mobility and does not use Theorem G: `ExponentUpperBound.partGrowth`. The second one, `γ(ε) ≤ γ₊`, is a consequence of the first one and of Theorem G:
`ExponentUpperBound.partExponent`, and `ExponentUpperBound.partExponent_of` proves it from the two.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps

/-- **Proposition 19.1, Upper bound for the exponent** (`p.upper`, line 8006), the first sentence. Paper: "There is an absolute constant `C` such that, for `0 < ε < ε_*`, every `0 < g < ∞` and `γ₊ = γ₂ε² + Cε²/log(1/ε)`,
`log a(κ) ≤ γ₊ log L(κ) + C_{g,ε}` for all sufficiently small `κ > 0`."

Form.
* `a(κ)` and `L(κ)` are the numbers e.mobility and e.length of a critical dynamics, on any probability space. `HasMobility φ P κ` (Theorem F) says that the limit in e.mobility exists and is positive, so that both are meaningful (rule J).
* The constant `C_{g,ε}` and the bound `κ₀` for `κ` depend on `g` and `ε`, not on the solution. `ε_* < 1`, so `log(1/ε) > 0`. -/
def ExponentUpperBound.partGrowth.Stmt : Prop :=
  ∃ C > (0 : ℝ), ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₁, ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∃ Cg : ℝ, ∃ κ₀ > (0 : ℝ),
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ κ ∈ Set.Ioo 0 κ₀, HasMobility φ P κ ∧
        Real.log (invMobility φ P κ) ≤ (gammaTwo * ε ^ 2 + C * ε ^ 2 / Real.log (1 / ε)) * Real.log (relaxLength ε φ P κ) + Cg

/-- **Proposition 19.1, Upper bound for the exponent**, the second sentence (line 8013). Paper: "Hence the exponent of Theorem G satisfies `γ(ε) ≤ γ₊`."

Form. `γ(ε) = mobilityExponent ε`, and `MobilityExponentWellDefined ε` says that the limits in its definition exist. The proof uses Theorem G, see `ExponentUpperBound.partExponent_of`. -/
def ExponentUpperBound.partExponent.Stmt : Prop :=
  ∃ C > (0 : ℝ), ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 ε₁,
    MobilityExponentWellDefined ε ∧ mobilityExponent ε ≤ gammaTwo * ε ^ 2 + C * ε ^ 2 / Real.log (1 / ε)

/-- The second sentence of Proposition 19.1 from the first one and Theorem G: "(e.upper), divided by `log L(κ)`, and (e.thm.G) give `γ(ε) ≤ γ₊`" (line 8600). -/
theorem ExponentUpperBound.partExponent_of (hG : DynamicExponentExists.Stmt) (h : ExponentUpperBound.partGrowth.Stmt) : ExponentUpperBound.partExponent.Stmt := by
  obtain ⟨ε₀, h0, hG⟩ := hG
  obtain ⟨C, hC, ε₁, h1, h⟩ := h
  refine ⟨C, hC, min ε₀ ε₁, ⟨lt_min h0 h1.1, (min_le_right _ _).trans_lt h1.2⟩, fun ε he => ?_⟩
  obtain ⟨hW, hG⟩ := hG ε ⟨he.1, he.2.trans_le (min_le_left _ _)⟩
  refine ⟨hW, ?_⟩
  obtain ⟨-, ⟨Ω, _, P, W, φ, hP, hφ⟩, hG⟩ := hG 1 one_pos ENNReal.one_lt_top
  obtain ⟨-, hL, hlim, -⟩ := hG Ω P W φ hφ
  obtain ⟨Cg, κ₀, hκ, h⟩ := h ε ⟨he.1, he.2.trans_le (min_le_right _ _)⟩ 1 one_pos ENNReal.one_lt_top
  have hlog := Real.tendsto_log_atTop.comp hL
  have h2 := (tendsto_const_nhds (x := Cg)).div_atTop hlog
  have h3 := h2.const_add (gammaTwo * ε ^ 2 + C * ε ^ 2 / Real.log (1 / ε))
  rw [add_zero] at h3
  refine le_of_tendsto_of_tendsto hlim h3 ?_
  filter_upwards [hlog.eventually_gt_atTop 0, Ioo_mem_nhdsGT hκ] with κ h4 h5
  simp only [Function.comp_apply] at h4 ⊢
  rw [div_le_iff₀ h4, add_mul, div_mul_cancel₀ _ h4.ne']
  exact (h Ω P W φ hφ κ h5).2

end Phi44Eps
