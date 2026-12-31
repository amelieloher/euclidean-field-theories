module

public import YMFlow.M456.Proofs.MovingMoments.Energy
public import YMFlow.M456.Proofs.MovingMoments.Moments
public import YMFlow.Lib.Haar.Haar06

/-!
# l.movingmoments: the residual of `𝖵` (13:281-289)

For `μ = e^{-H}·Haar` with `H` smooth and gauge invariant, the classical divergence `g = δ_H𝖵` of the
field `𝖵 = Vf α^{-1/2} z r F` is its divergence in `L²(μ)`, and Bochner's identity (library
`bochner_int`) gives `E[g² + |d𝖵|²] = E[|∇𝖵|² + Hess H(𝖵,𝖵) + (N²/2)|𝖵|²]`. With `E[Z g] = E[W]`
(integration by parts) and `(g - Z)² = g² - 2Zg + Z²`:
`E(g - Z)² ≤ E Z² - 2⟨f_{q₀,a₀}, f⟩ + 2ΛD + Σ k(e,e')⟨f_e,f_{e'}⟩ + Λ²δ + (D_N(1+r)² + N²/2)α⁻¹Λ²`.
This is the identity of the proof of l.hs (13:281) in the form used here.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- The classical divergence of a smooth field is its divergence in `L²(μ)`, and Bochner's identity. -/
theorem bochner_mu {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H)
    (hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))))
    {X : Field (Torus L) (SU N) → Field (Torus L) (Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a)) :
    HS.IsDivergence μ X (divH H X) ∧
      ∫ U, (divH H X U ^ 2 + HS.twoNormSq (dX X U)) ∂μ =
        ∫ U, (M2.HSForm.covDerivSq X U + HS.vHess H U (X U) + (N : ℝ) ^ 2 / 2 * HS.vNormSq (X U)) ∂μ := by
  obtain ⟨⟨d, hd⟩⟩ := integral_rho hH hμ
  refine ⟨⟨memLp_of_continuous (continuous_field hX) μ 2,
    memLp_of_continuous (IsSmooth.continuous (isSmooth_divH hH hX)) μ 2, fun F hF => ?_⟩, ?_⟩
  · rw [d.integral_eq, d.integral_eq, hd]
    exact div_identity hH hX hF
  · rw [d.integral_eq, d.integral_eq, hd]
    exact bochner_int hH hX

/-- The mean of the integrand of Bochner's formula at `𝖵` (13:270-274). -/
theorem integral_bochner_le {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {H : Field (Torus L) (SU N) → ℝ} (hN : 0 < N) (hH : HS.IsSmooth H) (hG : GaugeInv H)
    {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} (hM : ∀ V B, Mq V B = HS.vHess H V B)
    {α : ℝ} (hα : 0 < α) (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ)) (k : Link ℤ → Link ℤ → ℝ)
    (f : Field ℤ (Lie N)) {Λ δ : ℝ} (hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ) (hδ : 0 ≤ δ)
    (hD : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, ∀ e' ∈ YMFlow.Lib.Misc.boxLinks r, LpLe μ 2 (fun U =>
      matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
        k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))) δ) :
    ∫ U, (M2.HSForm.covDerivSq (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) U +
        HS.vHess H U (Vf (Real.sqrt α)⁻¹ z r (torusF z r f) U) +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (Vf (Real.sqrt α)⁻¹ z r (torusF z r f) U)) ∂μ ≤
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e') + Λ ^ 2 * δ +
        (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2 := by
  set Dm : Link ℤ → Link ℤ → Field (Torus L) (SU N) → ℝ := fun e e' U =>
    matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
      k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) with hDm
  set Q₀ := ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e')
  set Cs := (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2
  have hDi : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, ∀ e' ∈ YMFlow.Lib.Misc.boxLinks r, Integrable (Dm e e') μ := fun e he e' he' =>
    lpLe_integrable (by norm_num) (hD e he e' he')
  have hDint : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, ∀ e' ∈ YMFlow.Lib.Misc.boxLinks r, ∫ U, Dm e e' U ∂μ ≤ δ := fun e he e' he' =>
    (le_abs_self _).trans (YMFlow.Lib.Misc.lpLe_abs_integral_le (lpLe_exp_mono (by norm_num) (hD e he e' he')) hδ)
  have hSi : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, Integrable (fun U => ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U) μ :=
    fun e he => integrable_finsetSum _ fun e' he' => (hDi e he e' he').const_mul _
  have hS : Integrable (fun U => ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U) μ :=
    integrable_finsetSum _ hSi
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun e _ => norm_nonneg _).trans hΛ
  have hint : ∫ U, ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U ∂μ ≤ Λ ^ 2 * δ := by
    rw [integral_finsetSum _ hSi]
    calc ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∫ U, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U ∂μ
        = ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * ∫ U, Dm e e' U ∂μ := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [integral_finsetSum _ fun e' he' => (hDi e he e' he').const_mul _]
          exact Finset.sum_congr rfl fun e' _ => integral_const_mul _ _
      _ ≤ ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * δ :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' =>
            mul_le_mul_of_nonneg_left (hDint e he e' he') (by positivity)
      _ = (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖) ^ 2 * δ := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul]
      _ ≤ Λ ^ 2 * δ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => norm_nonneg _) hΛ 2) hδ
  have hQi : Integrable (fun U => Q₀ + ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U) μ :=
    (integrable_const Q₀).add hS
  have hRi : Integrable (fun U => Q₀ + ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ * Dm e e' U + Cs) μ :=
    hQi.add (integrable_const Cs)
  have hle := integral_mono (integrable_of_continuous (continuous_bochner hH _ z r _) μ) hRi
    (fun U => bochner_le hN hH hG hM hα z hr k f hΛ U)
  refine hle.trans ?_
  rw [integral_add hQi (integrable_const Cs), integral_add (integrable_const Q₀) hS, integral_const,
    integral_const, probReal_univ, one_smul, one_smul]
  linarith

/-- **The residual** (13:281-289): `g = δ_H𝖵` is a divergence of `𝖵` in `L²(μ)` and
`E(g - Z)² ≤ E Z² - 2⟨f_{q₀,a₀}, f⟩ + 2ΛD + Σ k(e,e')⟨f_e, f_{e'}⟩ + Λ²δ + C_N(r)α⁻¹Λ²`. -/
theorem resid_le {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]
    {H : Field (Torus L) (SU N) → ℝ} (hN : 0 < N) (hH : HS.IsSmooth H) (hG : GaugeInv H)
    (hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U))))
    {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} (hM : ∀ V B, Mq V B = HS.vHess H V B)
    {α : ℝ} (hα : 0 < α) {z : Pt (Torus L)} {r : ℕ} (hr1 : 1 ≤ r) (hL : 4 * r < (L : ℕ))
    (hT : Sixth.TreeClaims N) {q₀ : Plaq ℤ} (hq₀ : PlaqWithin (InCube 0 r) q₀) (a₀ : LieIdx N)
    (k : Link ℤ → Link ℤ → ℝ) (f : Field ℤ (Lie N)) (hf : ∀ e, ¬ InBox r e → f e = 0) {Λ δ D : ℝ}
    (hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hDb : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, ∀ e' ∈ YMFlow.Lib.Misc.boxLinks r, LpLe μ 2 (fun U =>
      matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
        k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))) δ)
    (hDd : ∀ e ∈ YMFlow.Lib.Misc.boxLinks r, LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q₀) (lieBasis N a₀))
      (rootedField z r U) (linkAt z e) - curlTest q₀ e • lieBasis N a₀‖) D) :
    HS.IsDivergence μ (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) (divH H (Vf (Real.sqrt α)⁻¹ z r (torusF z r f))) ∧
    ∫ U, (divH H (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) U - Zq α z r q₀ a₀ U) ^ 2 ∂μ ≤
      ∫ U, Zq α z r q₀ a₀ U ^ 2 ∂μ - 2 * lieInner (testField q₀ (lieBasis N a₀)) f + 2 * (Λ * D) +
        (∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e') + Λ ^ 2 * δ +
          (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2) := by
  set X := Vf (Real.sqrt α)⁻¹ z r (torusF z r f)
  set g := divH H X
  set Z := Zq (N := N) α z r q₀ a₀
  have hX : ∀ a, HS.IsSmooth (xc X a) := fun a => isSmooth_Vf_cmp _ z r _ a
  obtain ⟨hdiv, hB⟩ := bochner_mu hH hμ hX
  refine ⟨hdiv, ?_⟩
  have hgc : Continuous g := IsSmooth.continuous (isSmooth_divH hH hX)
  have hZc : Continuous Z := continuous_Zq α z r q₀ a₀
  have hr2 : 2 * r < (L : ℕ) := by omega
  -- the expansion of the square
  have e1 : ∫ U, (g U - Z U) ^ 2 ∂μ = ∫ U, g U ^ 2 ∂μ - 2 * ∫ U, Z U * g U ∂μ + ∫ U, Z U ^ 2 ∂μ := by
    have hi1 : Integrable (fun U => g U ^ 2) μ := integrable_of_continuous (hgc.pow 2) μ
    have hi2 : Integrable (fun U => 2 * (Z U * g U)) μ :=
      (integrable_of_continuous (hZc.mul hgc) μ).const_mul 2
    have hi3 : Integrable (fun U => Z U ^ 2) μ := integrable_of_continuous (hZc.pow 2) μ
    have hi12 : Integrable (fun U => g U ^ 2 - 2 * (Z U * g U)) μ := hi1.sub hi2
    rw [← integral_const_mul, ← integral_sub hi1 hi2, ← integral_add hi12 hi3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only; ring)
  -- the energy
  have e2 : ∫ U, g U ^ 2 ∂μ ≤ ∫ U, (g U ^ 2 + HS.twoNormSq (dX X U)) ∂μ :=
    integral_mono (integrable_of_continuous (hgc.pow 2) μ)
      (integrable_of_continuous ((hgc.pow 2).add (continuous_twoNormSq_dX hX)) μ)
      fun U => le_add_of_nonneg_right (YMFlow.Lib.Misc.twoNormSq_nonneg _)
  have e3 := integral_bochner_le hN hH hG hM hα z hr2 k f hΛ hδ hDb
  rw [hB] at e2
  -- the integration by parts
  have e4 : ∫ U, Z U * g U ∂μ = ∫ U, Wq z r q₀ a₀ f U ∂μ := by
    rw [integral_mul_div hdiv (isSmooth_Zq α z r q₀ a₀) (fun g' hg' W => Zq_gauge hT hr1 hL hq₀ α a₀ g' hg' W)]
    congr 1
    funext U
    exact vDeriv_Zq hα z r q₀ a₀ f U
  have hW := lpLe_Wq_sub hf hD0 hDd
  have hΛD : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * D ≤ Λ * D := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hΛ hD0
  have hW1 := lpLe_mono (lpLe_exp_mono (p := 1) (by norm_num) hW) hΛD
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun e _ => norm_nonneg _).trans hΛ
  have e5 := YMFlow.Lib.Misc.lpLe_abs_integral_le hW1 (mul_nonneg hΛ0 hD0)
  have hWi : Integrable (fun U => Wq z r q₀ a₀ f U - lieInner (testField q₀ (lieBasis N a₀)) f) μ :=
    lpLe_integrable (le_refl _) hW1
  have hWi' : Integrable (Wq z r q₀ a₀ f) μ := by
    have := hWi.add (integrable_const (lieInner (testField q₀ (lieBasis N a₀)) f))
    refine this.congr (Filter.Eventually.of_forall fun U => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  rw [integral_sub hWi' (integrable_const _), integral_const, probReal_univ, one_smul] at e5
  rw [e1, e4]
  have e6 := (abs_le.mp e5).1
  linarith

end YMFlow.M456.Proofs.MovingMoments
