module

public import YMFlow.M456.Proofs.MovingMoments.Resid
public import YMFlow.M456.Proofs.MovingMoments.Gauss

/-!
# l.movingmoments: the replacement at one level (13:281-291)

The residual bound of `Resid` gives the data `Repl` of `Moments` for the field `𝖵` of `f` and the
divergence `g = δ_H𝖵`, with `‖g - Z‖₂ ≤ S^{1/2}`; with x.linearsolution ((e.linearresidual) and the
`ℓ¹` bound) the number `S` is at most `C r^{-4}` plus the errors of the comparisons and of Step 1.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- `‖h‖₂ ≤ S^{1/2}` if `E h² ≤ S`. -/
theorem lpLe_two_of_integral_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → ℝ}
    (hm : MemLp h 2 μ) {S : ℝ} (hS : ∫ x, h x ^ 2 ∂μ ≤ S) : LpLe μ 2 h (Real.sqrt S) := by
  refine ⟨hm.1, ?_⟩
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have e : ∫ x, ‖h x‖ ^ (ENNReal.toReal 2) ∂μ = ∫ x, h x ^ 2 ∂μ := by
    congr 1
    funext x
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [e, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hS (by norm_num)

/-- **The replacement data at one level** (13:281-291): the residual of `Resid` as the data `Repl`. -/
theorem repl_of_resid {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {H : Field (Torus L) (SU N) → ℝ} (hN : 0 < N) (hH : HS.IsSmooth H) (hG : GaugeInv H)
    (hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))))
    {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} (hM : ∀ V B, Mq V B = HS.vHess H V B)
    {α : ℝ} (hα : 0 < α) {z : Pt (Torus L)} {r : ℕ} (hr1 : 1 ≤ r) (hL : 4 * r < (L : ℕ))
    (hT : Sixth.TreeClaims N) {q₀ : Plaq ℤ} (hq₀ : PlaqWithin (InCube 0 r) q₀) (a₀ : LieIdx N)
    (k : Link ℤ → Link ℤ → ℝ) (f : Field ℤ (Lie N)) (hf : ∀ e, ¬ InBox r e → f e = 0) {B Λ δ D : ℝ}
    (hB : 0 ≤ B) (hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hDb : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, ∀ e' ∈ YMFlow.Lib.Misc.boxLinks r, LpLe μ 2 (fun U =>
      matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
        k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))) δ)
    (hZ : ∀ q, PlaqWithin (InCube 0 r) q → ∀ a, LpLe μ 6 (Zq α z r q a) B)
    (hDd : ∀ q, PlaqWithin (InCube 0 r) q → ∀ a, ∀ e ∈ YMFlow.Lib.Misc.boxLinks r,
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e) -
        curlTest q e • lieBasis N a‖) D) :
    Repl μ α z r q₀ a₀ f (divH H (Vf (Real.sqrt α)⁻¹ z r (torusF z r f))) B Λ D
      (Real.sqrt (∫ U, Zq α z r q₀ a₀ U ^ 2 ∂μ - 2 * lieInner (testField q₀ (lieBasis N a₀)) f +
        2 * (Λ * D) + (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e') + Λ ^ 2 * δ +
          (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2))) := by
  obtain ⟨hdiv, hres⟩ := resid_le hN hH hG hμ hM hα hr1 hL hT hq₀ a₀ k f hf hΛ hδ hD0 hDb (hDd q₀ hq₀ a₀)
  have hX : ∀ a, HS.IsSmooth (xc (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) a) := fun a =>
    isSmooth_Vf_cmp _ z r _ a
  have hgc := IsSmooth.continuous (isSmooth_divH hH hX)
  have hm : MemLp (fun U => divH H (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) U - Zq α z r q₀ a₀ U) 2 μ :=
    memLp_of_continuous (hgc.sub (continuous_Zq α z r q₀ a₀)) μ 2
  exact
    { hα := hα, hr := hr1, hL := hL, hT := hT, hB := hB, hD0 := hD0, hδ := Real.sqrt_nonneg _, hf := hf,
      hΛ := hΛ, hZ := hZ, hD := hDd, hdiv := hdiv, hres := lpLe_two_of_integral_sq hm hres }

/-- The number `S` of the residual with (e.linearresidual): if `E Z² ≤ ⟨f_{q,a}, C f_{q,a}⟩ + V₁` and the
filtered solution `f = f̃` satisfies `⟨f_q, Cf_q⟩ - 2⟨f_q, f̃⟩ + ⟨f̃, Kf̃⟩ ≤ ρ`, then
`S ≤ ρ + V₁ + 2ΛD + Λ²δ + (D_N(1+r)² + N²/2)α⁻¹Λ²`. -/
theorem resid_num_le {r : ℕ} {f h : Field ℤ (Lie N)} (hf : ∀ e, ¬ InBox r e → f e = 0) (Cv Kk : Kern)
    {EZ V₁ ρ Λ D δ Cs : ℝ} (hvar : EZ ≤ lieInner h (Cv.act h) + V₁)
    (hlin : lieInner h (Cv.act h) - 2 * lieInner h f + lieInner f (Kk.act f) ≤ ρ) :
    EZ - 2 * lieInner h f + 2 * (Λ * D) +
        (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, Kk e e' * inner ℝ (f e) (f e') + Λ ^ 2 * δ + Cs) ≤
      ρ + V₁ + 2 * (Λ * D) + Λ ^ 2 * δ + Cs := by
  have hS : ∀ e ∉ YMFlow.Lib.Misc.boxLinks r, f e = 0 := fun e he => hf e fun h' => he (YMFlow.Lib.Misc.mem_boxLinks.mpr h')
  rw [← lieInner_act_eq hS hS Kk]
  linarith

end YMFlow.M456.Proofs.MovingMoments
