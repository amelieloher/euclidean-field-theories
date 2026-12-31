module

public import YMFlow.M2.Statements.Linear

/-!
# t.expansion: the covariance as `E⟨∂F, H⁻¹∂F'⟩`, and facts of the flow (05:193-198)

* `F ∘ periodic` is smooth on the torus when `F` is a smooth function of the links of a finite set.
* By Lemma l.hs (HSBound) for `f = F' ∘ periodic`: the solution `H⁻¹∂f` exists, and every solution
  gives `E⟨∂F, H⁻¹∂f⟩ = cov[F, f]` (05:193-195).
* `g_m⁻¹/β_m = σ_m/√Λ + c_m/β_m + c'_m √Λ/(σ_m β_m²)` for `Λ = β_m² var_m`, `cgm_{*,m} = 1/var_m`.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.TheoremF

open YMFlow

variable {N : ℕ}

/-- `F ∘ periodic` is smooth on every torus. -/
theorem isSmooth_torusObs {L : ℕ+} {F : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hF : DependsOn F (X : Set (Link ℤ))) (hk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) :
    HS.IsSmooth (torusObs L F) := by
  intro U
  let A : (Link (Torus L) → Lie N) →L[ℝ] (X → Lie N) :=
    ContinuousLinearMap.pi fun e : X => ContinuousLinearMap.proj (projLink L e.1)
  have h : (fun a : Link (Torus L) → Lie N => torusObs L F (HS.expMul a U)) =
      chart F X (periodic L U) ∘ A := by
    funext a
    simp only [Function.comp_apply, chart, torusObs]
    apply hF
    intro e he
    have he' : e ∈ X := he
    simp [HS.expMul, YMFlow.expMul, extendZero, he', periodic, A]
  rw [h]
  refine ContDiffAt.comp (0 : Link (Torus L) → Lie N) ?_ A.contDiff.contDiffAt
  rw [map_zero]
  exact hk _

/-- `∫(a - Ea)(b - Eb) = E[ab] - Ea Eb` for a probability measure. -/
theorem integral_cov {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    ∫ x, (a x - ∫ y, a y ∂μ) * (b x - ∫ y, b y ∂μ) ∂μ =
      ∫ x, a x * b x ∂μ - (∫ x, a x ∂μ) * ∫ x, b x ∂μ := by
  set A := ∫ y, a y ∂μ
  set B := ∫ y, b y ∂μ
  have e : (fun x => (a x - A) * (b x - B)) = fun x => (a x * b x - B * a x) - (A * b x - A * B) := by
    funext x; ring
  have i1 : Integrable (fun x => a x * b x - B * a x) μ := hab.sub (ha.const_mul B)
  have i2 : Integrable (fun x => A * b x - A * B) μ := (hb.const_mul A).sub (integrable_const _)
  have i3 : Integrable (fun x => B * a x) μ := ha.const_mul B
  have i4 : Integrable (fun x => A * b x) μ := hb.const_mul A
  rw [e, integral_sub i1 i2, integral_sub hab i3, integral_sub i4 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **05:193-195**: by Lemma l.hs, the solution `H⁻¹∂F'` exists, and at every solution
`E⟨∂F, H⁻¹∂F'⟩ = E[FF'] - E[F] E[F']`. -/
theorem meanGradPair_eq (hHS : M2.HSBound.Stmt N) {L : ℕ+} (μ : Measure (Field (Torus L) (SU N)))
    (hlaw : IsHSLaw μ) [IsProbabilityMeasure μ] {F F' : Field ℤ (SU N) → ℝ} {X X' : Finset (Link ℤ)}
    (hF : DependsOn F (X : Set (Link ℤ))) (hFk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (hF' : DependsOn F' (X' : Set (Link ℤ))) (hF'k : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F' X')
    (hi1 : Integrable (torusObs L F) μ) (hi2 : Integrable (torusObs L F') μ)
    (hi3 : Integrable (fun U => torusObs L F U * torusObs L F' U) μ)
    (hi4 : Integrable (fun U => torusObs L F' U * torusObs L F' U) μ) :
    (∃ Xs, IsHSInverse μ (gradField (torusObs L F')) Xs) ∧
      ∀ Xs, IsHSInverse μ (gradField (torusObs L F')) Xs →
        meanGradPair μ (torusObs L F) Xs = ∫ U, torusObs L F U * torusObs L F' U ∂μ -
          (∫ U, torusObs L F U ∂μ) * ∫ U, torusObs L F' U ∂μ := by
  have hL2 : MemLp (torusObs L F') 2 μ :=
    (memLp_two_iff_integrable_sq hi2.aestronglyMeasurable).2 (by simpa only [sq] using hi4)
  obtain ⟨Xf, -, -, -, -, -, -, -, -, -, -, -, -, hcov, -, hinv, -⟩ :=
    hHS (Link (Torus L)) μ hlaw (torusObs L F') hL2
  obtain ⟨hXf, huniq⟩ := hinv (isSmooth_torusObs hF' hF'k)
  refine ⟨⟨Xf, hXf⟩, fun Xs hXs => ?_⟩
  have hae := huniq Xs hXs
  have h1 : meanGradPair μ (torusObs L F) Xs = HS.meanGradPair μ (torusObs L F) Xf := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with U hU
    rw [hU]
  rw [h1, ← hcov _ (isSmooth_torusObs hF hFk), integral_cov hi1 hi2 hi3]

/-- `g_m⁻¹/β_m` through `Λ = β_m² var_m` when `cgm_{*,m} = 1/var_m`. -/
theorem w_eq {σ β var c c' : ℝ} {cg : ENNReal} (hσ : 0 < σ) (hβ : 0 < β) (hv : 0 < var)
    (hcg : cg = ENNReal.ofReal var⁻¹) :
    (σ * Real.sqrt cg.toReal + c + c' / (σ * Real.sqrt cg.toReal)) * β⁻¹ =
      σ * (Real.sqrt (β ^ 2 * var))⁻¹ + c * β⁻¹ ^ 1 +
        c' * β⁻¹ ^ 2 * Real.sqrt (β ^ 2 * var) * σ⁻¹ := by
  have h1 : cg.toReal = var⁻¹ := by rw [hcg, ENNReal.toReal_ofReal (inv_nonneg.2 hv.le)]
  have h2 : Real.sqrt (β ^ 2 * var) = β * Real.sqrt var := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  have hs : 0 < Real.sqrt var := Real.sqrt_pos.2 hv
  rw [h1, Real.sqrt_inv, h2]
  field_simp

end YMFlow.M2.Proofs.TheoremF
