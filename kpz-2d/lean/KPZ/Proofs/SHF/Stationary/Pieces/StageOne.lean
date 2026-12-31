module

public import KPZ.Proofs.SHF.Stationary.Pieces.TailProb
public import KPZ.Proofs.SHF.Stationary.Pieces.CompactOne

/-!
# Lemma 4.5(iii): the tails of `Γ_k` beyond `N`, uniformly in `k`

`paper-shf/sections/04-stationary.tex:124`. The expression `Γ_k` is the integral of
`h(x, z) = p_ς(z.1 - x) g(z.2)` (one piece, `hOne`) or of
`h(x, z_1, z_2) = p_{ς_1}(z_1.1 - x) p_{ς_2}(z_2.1 - z_1.2) g(z_2.2)` (two pieces, `hTwo`) against
`ν^{(k)}_{s₀} ⊗ 𝒵^{(k)} (⊗ 𝒵^{(k)})`. Its tail `∫_{|u| ≥ N} h` exceeds `δ` with probability at
most `ε` for `N ≥ N₀`, for all `k` (`tail_one`, `tail_two`): by the mean identity on events of the
past, the Gaussian bounds of `TailDet` and `prob_of_mean`, `tail_choose`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-- The integrand of one piece, `p_ς(z.1 - x) g(z.2)`. -/
@[expose] def hOne (ς : ℝ) (g : Plane → ℝ) (u : Plane × (Plane × Plane)) : ℝ :=
  heatKernel ς (u.2.1 - u.1) * g u.2.2

/-- The integrand of two pieces, `p_{ς_1}(z_1.1 - x) p_{ς_2}(z_2.1 - z_1.2) g(z_2.2)`, with the
variables grouped as `((x, z_1), z_2)`. -/
@[expose] def hTwo (ς₁ ς₂ : ℝ) (g : Plane → ℝ) (u : (Plane × (Plane × Plane)) × (Plane × Plane)) :
    ℝ :=
  heatKernel ς₁ (u.1.2.1 - u.1.1) * heatKernel ς₂ (u.2.1 - u.1.2.2) * g u.2.2

/-- The regrouping `((x, z_1), z_2) ↦ (x, (z_1, z_2))`. -/
@[expose] def assoc3 (u : (Plane × (Plane × Plane)) × (Plane × Plane)) :
    Plane × ((Plane × Plane) × (Plane × Plane)) :=
  (u.1.1, (u.1.2, u.2))

variable {ς ς₁ ς₂ : ℝ} {g : Plane → ℝ}

theorem continuous_hOne (hg : Continuous g) : Continuous (hOne ς g) := by
  unfold hOne
  exact ((continuous_heatKernel ς).comp (continuous_fst.comp continuous_snd |>.sub
    continuous_fst)).mul (hg.comp (continuous_snd.comp continuous_snd))

theorem continuous_hTwo (hg : Continuous g) : Continuous (hTwo ς₁ ς₂ g) := by
  unfold hTwo
  have h1 : Continuous (fun u : (Plane × (Plane × Plane)) × (Plane × Plane) =>
      heatKernel ς₁ (u.1.2.1 - u.1.1)) :=
    (continuous_heatKernel ς₁).comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub
      (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun u : (Plane × (Plane × Plane)) × (Plane × Plane) =>
      heatKernel ς₂ (u.2.1 - u.1.2.2)) :=
    (continuous_heatKernel ς₂).comp ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  exact (h1.mul h2).mul (hg.comp (continuous_snd.comp continuous_snd))

theorem hOne_nonneg (hς : 0 ≤ ς) (hg0 : ∀ y, 0 ≤ g y) (u : Plane × (Plane × Plane)) :
    0 ≤ hOne ς g u :=
  mul_nonneg (heatKernel_nonneg' hς _) (hg0 _)

theorem hTwo_nonneg (hς₁ : 0 ≤ ς₁) (hς₂ : 0 ≤ ς₂) (hg0 : ∀ y, 0 ≤ g y)
    (u : (Plane × (Plane × Plane)) × (Plane × Plane)) : 0 ≤ hTwo ς₁ ς₂ g u :=
  mul_nonneg (mul_nonneg (heatKernel_nonneg' hς₁ _) (heatKernel_nonneg' hς₂ _)) (hg0 _)

theorem ofReal_hOne (hς : 0 ≤ ς) (u : Plane × (Plane × Plane)) :
    ENNReal.ofReal (hOne ς g u) = F1 ς (fun y => ENNReal.ofReal (g y)) u := by
  rw [hOne, ENNReal.ofReal_mul (heatKernel_nonneg' hς _)]
  rfl

theorem ofReal_hTwo (hς₁ : 0 ≤ ς₁) (hς₂ : 0 ≤ ς₂)
    (u : (Plane × (Plane × Plane)) × (Plane × Plane)) :
    ENNReal.ofReal (hTwo ς₁ ς₂ g u) = F2 ς₁ ς₂ (fun y => ENNReal.ofReal (g y)) (assoc3 u) := by
  rw [hTwo, ENNReal.ofReal_mul (mul_nonneg (heatKernel_nonneg' hς₁ _) (heatKernel_nonneg' hς₂ _)),
    ENNReal.ofReal_mul (heatKernel_nonneg' hς₁ _)]
  rfl

theorem norm_assoc3 (u : (Plane × (Plane × Plane)) × (Plane × Plane)) :
    ‖assoc3 u‖ = ‖u‖ := by
  simp only [assoc3, Prod.norm_def, max_assoc]

theorem measurable_assoc3 : Measurable assoc3 :=
  MeasurableEquiv.prodAssoc.measurable

/-- The regrouping preserves the product measures. -/
theorem lintegral_assoc3 (μ : Measure Plane) (ζ₁ ζ₂ : Measure (Plane × Plane)) [SFinite ζ₁]
    [SFinite ζ₂] (f : Plane × ((Plane × Plane) × (Plane × Plane)) → ℝ≥0∞) :
    ∫⁻ u, f (assoc3 u) ∂((μ.prod ζ₁).prod ζ₂) = ∫⁻ u, f u ∂(μ.prod (ζ₁.prod ζ₂)) :=
  (measurePreserving_prodAssoc μ ζ₁ ζ₂).lintegral_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding f

/-- The constant `2T/T · e^{q²/(2T)} ∫ g` of the first term. -/
@[expose] def cA (T q : ℝ) (g : C_c(Plane, ℝ)) : ℝ :=
  2 * T / T * Real.exp (q ^ 2 / (2 * T)) * ∫ y, g y

/-- The constant `K · 4T/(2T) · e^{q²/(4T)} ∫ g` of the second term. -/
@[expose] def cB (T q K : ℝ) (g : C_c(Plane, ℝ)) : ℝ :=
  K * (2 * (2 * T) / (2 * T) * Real.exp (q ^ 2 / (2 * (2 * T)))) * ∫ y, g y

theorem cA_nonneg {T q : ℝ} (hT : 0 < T) {g : C_c(Plane, ℝ)} (hg0 : ∀ y, 0 ≤ g y) :
    0 ≤ cA T q g :=
  mul_nonneg (by positivity) (integral_nonneg hg0)

theorem cB_nonneg {T q K : ℝ} (hT : 0 < T) (hK : 0 ≤ K) {g : C_c(Plane, ℝ)}
    (hg0 : ∀ y, 0 ≤ g y) : 0 ≤ cB T q K g :=
  mul_nonneg (by positivity) (integral_nonneg hg0)

/-- The tail bound with real constants. -/
theorem bound_split {T q R : ℝ} (hT : 0 < T) (g : C_c(Plane, ℝ)) (hg0 : ∀ y, 0 ≤ g y)
    (hq : ∀ y, g y ≠ 0 → ‖y‖ ≤ q) (ν : Measure Plane) {K E : ℝ} (hK : 0 ≤ K)
    {ψN : Plane → ℝ≥0∞}
    (hψ : ∀ x, ψN x ≤ {x : Plane | R ≤ ‖x‖}.indicator
        (fun x => ∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y)) x +
      ENNReal.ofReal K * ENNReal.ofReal E *
        ∫⁻ y, ENNReal.ofReal (heatKernel (2 * T) (y - x)) * ENNReal.ofReal (g y)) :
    ∫⁻ x, ψN x ∂ν ≤
      ENNReal.ofReal (cA T q g) *
          ∫⁻ x in {x : Plane | R ≤ ‖x‖}, ENNReal.ofReal (heatKernel (2 * T) (0 - x)) ∂ν +
        ENNReal.ofReal (cB T q K g * E) * heatMass (2 * (2 * T)) ν 0 := by
  have hI : ENNReal.ofReal (∫ y, g y) = ∫⁻ y, ENNReal.ofReal (g y) :=
    ofReal_integral_eq_lintegral_ofReal
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      (ae_of_all _ hg0)
  refine (lintegral_tail_split hT g hq ν hψ).trans_eq ?_
  have h1 : 0 ≤ 2 * T / T * Real.exp (q ^ 2 / (2 * T)) := by positivity
  have h2 : 0 ≤ 2 * (2 * T) / (2 * T) * Real.exp (q ^ 2 / (2 * (2 * T))) := by positivity
  have hIg : 0 ≤ ∫ y, g y := integral_nonneg hg0
  have key : ∀ (a a' Ig : ℝ) (X Y : ℝ≥0∞), 0 ≤ a → 0 ≤ a' → 0 ≤ Ig →
      ENNReal.ofReal a * ENNReal.ofReal Ig * X +
          ENNReal.ofReal K * ENNReal.ofReal E * (ENNReal.ofReal a' * ENNReal.ofReal Ig * Y) =
        ENNReal.ofReal (a * Ig) * X + ENNReal.ofReal (K * a' * Ig * E) * Y := by
    intro a a' Ig X Y ha ha' hIg'
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK]
    ring
  rw [← hI]
  exact key _ _ _ _ _ h1 h2 hIg

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}

/-- **The tails of one piece**, uniformly in `k`. -/
theorem tail_one (hS : IsSeq S) (s₀ : ℝ≥0) {s t : ℝ} (hς : 0 < ς) (hs : (s₀ : ℝ) ≤ s)
    (hst : s < t) (g : C_c(Plane, ℝ)) (hg0 : ∀ y, 0 ≤ g y) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → ∀ k, S.P k {ω | ENNReal.ofReal δ <
      ∫⁻ u in {u : Plane × (Plane × Plane) | N ≤ ‖u‖}, ENNReal.ofReal (hOne ς g u)
        ∂((S.measure k s₀ ω).prod (S.kernels k s t ω))} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, -, hq⟩ := exists_norm_bound g
  have hτ : 0 < t - s := sub_pos.2 hst
  have hT : 0 < ς + (t - s) := by linarith
  set G : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) with hGdef
  have hG : Measurable G := ENNReal.measurable_ofReal.comp g.continuous.measurable
  have hqG : ∀ y, G y ≠ 0 → ‖y‖ ≤ q := fun y hy => hq y fun h => hy (by simp [G, h])
  have hset (N : ℝ) (μ : Measure (Plane × (Plane × Plane))) :
      ∫⁻ u in {u : Plane × (Plane × Plane) | N ≤ ‖u‖}, ENNReal.ofReal (hOne ς g u) ∂μ =
        ∫⁻ u, tailOne ς G N u ∂μ := by
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
    refine lintegral_congr fun u => ?_
    simp only [tailOne, indicator, ofReal_hOne hς.le, G]
  simp_rw [hset]
  refine tail_choose hS s₀ (b := 2 * (ς + (t - s))) (U := ς + (t - s)) (q := q)
    (c1 := cA (ς + (t - s)) q g) (c := cB (ς + (t - s)) q 4 g) (by positivity) hT
    (cA_nonneg hT hg0) hδ hε ?_
  intro N R hqR hRN k lam M hlam hM
  refine prob_of_mean hS k s₀
    (measurable_lintegral_one hS k s₀ hst (measurable_tailOne ς hG N)).aemeasurable
    (cA_nonneg hT hg0) (mul_nonneg (cB_nonneg hT (by norm_num) hg0) (Real.exp_pos _).le) ?_ hδ
    hlam hM
  intro A hA hA'
  have hmean := mean_one_fn η (S.white k) (S.eps_pos k) (S.v_pos k).le (eps_le_side hS k)
    (side_pos hS k).1 (side_pos hS k).2 (S.stationary k) hA hA' hs hst
    (measurable_tailOne ς hG N)
  simp only [measure_eq, StationarySequence.kernels] at hmean ⊢
  rw [hmean]
  refine lintegral_mono fun ω => ?_
  refine bound_split hT g hg0 hq _ (K := 4) (by norm_num) fun x => ?_
  have h := psi_one_le hς hτ hG hqG hqR hRN x
  have e : 2 * ς + 2 * (t - s) = 2 * (ς + (t - s)) := by ring
  rw [e] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_ofNat]

/-- **The tails of two pieces**, uniformly in `k`. -/
theorem tail_two (hS : IsSeq S) (s₀ : ℝ≥0) {p p' : ℝ × ℝ × ℝ} (hς₁ : 0 < p.1)
    (hς₂ : 0 < p'.1) (hs₁ : (s₀ : ℝ) ≤ p.2.1) (hst₁ : p.2.1 < p.2.2) (hpq : p.2.2 ≤ p'.2.1)
    (hst₂ : p'.2.1 < p'.2.2) (g : C_c(Plane, ℝ)) (hg0 : ∀ y, 0 ≤ g y) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → ∀ k, S.P k {ω | ENNReal.ofReal δ <
      ∫⁻ u in {u : (Plane × (Plane × Plane)) × (Plane × Plane) | N ≤ ‖u‖},
        ENNReal.ofReal (hTwo p.1 p'.1 g u)
        ∂(((S.measure k s₀ ω).prod (S.kernels k p.2.1 p.2.2 ω)).prod
          (S.kernels k p'.2.1 p'.2.2 ω))} ≤ ENNReal.ofReal ε := by
  obtain ⟨q, -, hq⟩ := exists_norm_bound g
  have hτ₁ : 0 < p.2.2 - p.2.1 := sub_pos.2 hst₁
  have hτ₂ : 0 < p'.2.2 - p'.2.1 := sub_pos.2 hst₂
  set T := p.1 + (p.2.2 - p.2.1) + p'.1 + (p'.2.2 - p'.2.1) with hTdef
  have hT : 0 < T := by linarith
  set G : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) with hGdef
  have hG : Measurable G := ENNReal.measurable_ofReal.comp g.continuous.measurable
  have hqG : ∀ y, G y ≠ 0 → ‖y‖ ≤ q := fun y hy => hq y fun h => hy (by simp [G, h])
  have hset (N : ℝ) (μ : Measure ((Plane × (Plane × Plane)) × (Plane × Plane))) :
      ∫⁻ u in {u : (Plane × (Plane × Plane)) × (Plane × Plane) | N ≤ ‖u‖},
        ENNReal.ofReal (hTwo p.1 p'.1 g u) ∂μ =
        ∫⁻ u, tailTwo p.1 p'.1 G N (assoc3 u) ∂μ := by
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
    refine lintegral_congr fun u => ?_
    simp only [tailTwo, indicator, ofReal_hTwo hς₁.le hς₂.le, G, mem_ofPred_eq, norm_assoc3]
  simp_rw [hset]
  have hmX (N : ℝ) (k : ℕ) := measurable_lintegral_two hS k s₀ hst₁ hst₂
    ((measurable_tailTwo p.1 p'.1 hG N).comp measurable_assoc3)
  refine tail_choose hS s₀ (b := 2 * T) (U := T) (q := q) (c1 := cA T q g) (c := cB T q 16 g)
    (by positivity) hT (cA_nonneg hT hg0) hδ hε ?_
  intro N R hqR hRN k lam M hlam hM
  refine prob_of_mean hS k s₀ (hmX N k).aemeasurable (cA_nonneg hT hg0)
    (mul_nonneg (cB_nonneg hT (by norm_num) hg0) (Real.exp_pos _).le) ?_ hδ hlam hM
  intro A hA hA'
  have hmean := mean_two_fn η (S.white k) (S.eps_pos k) (S.v_pos k).le (eps_le_side hS k)
    (side_pos hS k).1 (side_pos hS k).2 (S.stationary k) hA hA' hs₁ hst₁ hpq hst₂
    (measurable_tailTwo p.1 p'.1 hG N)
  simp only [measure_eq, StationarySequence.kernels] at hmean ⊢
  have e (ω : S.Ω k) : ∫⁻ u, tailTwo p.1 p'.1 G N (assoc3 u)
      ∂(((heightMeasure (S.H k) 1 s₀ ω).prod
        (kernelFlow η (S.eps k) (S.v k) (S.ξ k) p.2.1 p.2.2 ω)).prod
          (kernelFlow η (S.eps k) (S.v k) (S.ξ k) p'.2.1 p'.2.2 ω)) =
      ∫⁻ u, tailTwo p.1 p'.1 G N u ∂((heightMeasure (S.H k) 1 s₀ ω).prod
        ((kernelFlow η (S.eps k) (S.v k) (S.ξ k) p.2.1 p.2.2 ω).prod
          (kernelFlow η (S.eps k) (S.v k) (S.ξ k) p'.2.1 p'.2.2 ω))) :=
    lintegral_assoc3 _ _ _ (tailTwo p.1 p'.1 G N)
  simp_rw [Function.comp_apply, e]
  rw [hmean]
  refine lintegral_mono fun ω => ?_
  refine bound_split hT g hg0 hq _ (K := 16) (by norm_num) fun x => ?_
  have h := psi_two_le hς₁ hτ₁ hς₂ hτ₂ hG hqG hqR hRN x
  have e : 2 * p.1 + 2 * (p.2.2 - p.2.1) + 2 * p'.1 + 2 * (p'.2.2 - p'.2.1) = 2 * T := by
    rw [hTdef]; ring
  rw [e] at h
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_ofNat]

end KPZ.SHF.PiecesProof
