module

public import SigmaModel.Proofs.Step.FormalBounds.SpinNorm
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Origin bound for the energy coefficient of `FormalBoundsParts` (L1934, L1943, L1962)

The row estimates for the root and gradient control the output vector. Each
energy row is assigned to its two endpoints, so at most eight rows contribute.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem anchorWeight_one_le (g : StepGrid) (T : Periods G) (T' : Periods G')
    {a : ℝ} (ha : 0 ≤ a) (Y : G') (l : Leg G G') :
    1 ≤ anchorWeight g T T' a Y l := by
  cases l with
  | pole => exact le_rfl
  | out Z => exact Real.one_le_exp (mul_nonneg ha (dist_nonneg T' Y Z))
  | noise x => exact Real.one_le_exp (mul_nonneg ha (dist_nonneg T _ x))

/-- Uniform weighted row bound for the two sorts of rows in the energy. -/
theorem rowKernel_bound (T : Periods G) {c B c₀ : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    {E : EdgeOf G → EdgeOf G → ℝ}
    (hE : KernelLe (fun e f => T.dist e.1 f.1) c E B B) (r : RowOf G) :
    Summable (fun x => Real.exp (c * T.dist r.2.1 x) * |rowKer T.step c₀ E r x|) ∧
    (∑' x, Real.exp (c * T.dist r.2.1 x) * |rowKer T.step c₀ E r x|) ≤
      (√c₀ + B) * (2 * Real.exp c) := by
  have hg := grad_bound T hc
  by_cases hr : r.1 = 0
  · have h := (kernel_scale (Real.sqrt_nonneg c₀) hg).1 r.2
    simp only [rowKer, hr, ite_true]
    refine ⟨by simpa only [Real.norm_eq_abs] using h.1, ?_⟩
    have h' : (∑' x, Real.exp (c * T.dist r.2.1 x) * |√c₀ * gradKer T.step r.2 x|) ≤
        √c₀ * (2 * Real.exp c) := by simpa only [Real.norm_eq_abs] using h.2
    exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
  · obtain ⟨_, h⟩ := weighted_mul T (Prod.fst : EdgeOf G → G) Prod.fst id
      hc hB hB (by positivity) (by positivity) hE hg
    have hrow := h.1 r.2
    simp only [rowKer, hr, ite_false]
    refine ⟨by simpa only [Real.norm_eq_abs, id_eq] using hrow.1, ?_⟩
    have h' : (∑' x, Real.exp (c * T.dist r.2.1 x) *
        |kerMul E (gradKer T.step) r.2 x|) ≤ B * (2 * Real.exp c) := by
      simpa only [Real.norm_eq_abs, id_eq] using hrow.2
    exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (by positivity))

end SigmaModel.FormalBoundsEstimates
