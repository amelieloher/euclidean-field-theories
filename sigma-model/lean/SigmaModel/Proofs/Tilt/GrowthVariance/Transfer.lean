module

public import SigmaModel.Proofs.Tilt.GrowthVariance.Coupling
public import SigmaModel.Proofs.Tilt.GrowthVariance.Lipschitz
public import SigmaModel.Proofs.Tilt.GrowthVariance.Chords
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# The variance of the test after one reverse step, P2:L5000–5009, L5508–5511
Target: `TiltGrowthVariance`.

The estimate of the variance under the residual law passes to the law after undoing the history,
with an error of second order in the inverse coupling.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist MeasureTheory ProbabilityTheory

/-- The history error is of second order in the inverse coupling. -/
theorem exp_neg_le_inv_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Real.exp (-c * b) ≤ 2 / c ^ 2 * b⁻¹ ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_pos hc hb).le
  have h2 : (c * b) ^ 2 / 2 ≤ Real.exp (c * b) := by
    have := (mul_pos hc hb).le
    linarith
  rw [neg_mul, Real.exp_neg]
  refine (inv_anti₀ (by positivity) h2).trans_eq ?_
  field_simp

/-- The variance of the test after one reverse step, from the variance under the residual law
and the history moment. -/
theorem variance_test_le {g : Grid} {φ : ℝ → ℝ} {n : ℕ} [LinearOrder g.TestLabel]
    (hn : 3 ≤ n) (hleg : Legal10 g φ)
    {St : StepData g.X g.Y g.Y g.TestLabel n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hprop : RuleProperties St C P c₀ cPath) (hsm : RuleSmooth St C P)
    (V : Config g.Y n) (ν μ : Measure (Config g.X n)) [IsProbabilityMeasure ν]
    (hμ : μ = (ν.bind fun q => (St.weights ∅).joint (q, V)).map
      fun z => (St.weights ∅).undo z.1 z.2)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτL : τ * (4 * g.L) ≤ 1) (hνA : ∀ᵐ q ∂ν, q ∈ chart τ)
    (hchart : ∀ q ∈ chart τ, (q, V) ∈ St.chart)
    {S : Set (Config g.X n)} (hS : μ Sᶜ = 0)
    (hhalf : ∀ v ∈ S, ∀ y, 1 / 2 ≤ ‖ambMean g φ y (fun z => (v z : Amb n))‖)
    (lam Λ Bh ch Cr b : ℝ) (hlam : 0 ≤ lam) (hΛ : 0 ≤ Λ) (hBh : 0 ≤ Bh) (hch : 0 < ch)
    (hb : 0 < b)
    (hm : ∀ q ∈ chart τ, ∀ z, St.moment ∅ (q, V) (St.block z) 1 ≤ Bh * Real.exp (-ch * b))
    (x : g.X)
    (hLip : ∃ c : g.X → ℝ, (∀ z, 0 ≤ c z) ∧ ∑ z, c z ≤ Λ ∧ ∀ q v : Config g.X n,
      1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖ →
      1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (v z : Amb n))‖ →
      |test g φ lam x v - test g φ lam x q| ≤ ∑ z, c z * ‖(v z : Amb n) - (q z : Amb n)‖)
    (hres : ∫ q, (test g φ lam x q - ∫ q', test g φ lam x q' ∂ν) ^ 2 ∂ν ≤
      Cr * b⁻¹ * (b⁻¹ + edgeCost V (g.index x))) :
    variance (test g φ lam x) μ ≤
      (8 * (Real.log 2 + lam * GrowthAsm.costBound) * Λ * Bh * (2 / ch ^ 2) + 2 * Cr) *
        (b⁻¹ ^ 2 + b⁻¹ * edgeCost V (g.index x)) := by
  have : NeZero g.coarse := g.coarse_pos
  obtain ⟨c, hc, hcΛ, hcL⟩ := hLip
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Real.log 2 + lam * GrowthAsm.costBound := ⟨_, rfl⟩
  have hB : 0 ≤ B := by
    rw [hBdef]
    exact add_nonneg (Real.log_nonneg one_le_two) (mul_nonneg hlam GrowthAsm.costBound_nonneg)
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = edgeCost V (g.index x) := ⟨_, rfl⟩
  have he : 0 ≤ e := by
    rw [hedef]
    exact GrowthAsm.edgeCost_nonneg _ _
  rw [← hBdef, ← hedef]
  rw [← hedef] at hres
  have hhalfA : ∀ q : Config g.X n, q ∈ chart τ →
      1 / 2 ≤ ‖ambMean g φ (g.index x) (fun z => (q z : Amb n))‖ := fun q hq =>
    half_le_ambMean hleg hτ hτL q hq (g.index x)
  have hSae : ∀ᵐ v ∂μ, v ∈ S := by
    rw [ae_iff]
    exact hS
  rw [hμ] at hSae ⊢
  have h := variance_step_le HistoryNormalisation.proof hn hleg.legal.1 hprop hsm V ν
    (CompactLocalCentres.isOpen_chart τ).measurableSet hνA hchart
    (mul_nonneg hBh (Real.exp_nonneg (-ch * b))) hm hSae (test g φ lam x)
    (measurable_test g φ lam x) B Λ _ hB c hc hcΛ
    (fun q hq => hBdef ▸ abs_test_le hleg lam hlam x q (hhalfA q hq))
    (fun v hv => hBdef ▸ abs_test_le hleg lam hlam x v (hhalf v hv _))
    (fun q hq v hv => hcL q v (hhalfA q hq) (hhalf v hv _)) hres
  refine h.trans ?_
  have h1 : 8 * B * Λ * (Bh * Real.exp (-ch * b)) ≤
      8 * B * Λ * Bh * (2 / ch ^ 2) * (b⁻¹ ^ 2 + b⁻¹ * e) := by
    have h2 : Real.exp (-ch * b) ≤ 2 / ch ^ 2 * (b⁻¹ ^ 2 + b⁻¹ * e) := by
      refine (exp_neg_le_inv_sq hch hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb.le) he)
    have h3 : 0 ≤ 8 * B * Λ * Bh := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linear_combination h4
  have h5 : 2 * (Cr * b⁻¹ * (b⁻¹ + e)) = 2 * Cr * (b⁻¹ ^ 2 + b⁻¹ * e) := by ring
  rw [h5, add_mul (8 * B * Λ * Bh * (2 / ch ^ 2))]
  exact add_le_add h1 le_rfl

end SigmaModel.TiltGrowthVariance
