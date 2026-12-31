module

public import KPZ.Proofs.Foundations.Flow.Weak.ConditionalStep
import KPZ.Proofs.Foundations.Flow.Weak.SmoothingInput
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Uniform local error estimates

After any strictly positive amount of time, the bounds on the oscillation
and spatial derivatives make the conditional one-step estimate integrable.
-/

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal

namespace KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem sq_moment_under_bound {f g : Ω → ℝ} (hm : Measurable f)
    (hi : Integrable g P) (hb : ∀ᵐ ω ∂P, f ω ^ 2 ≤ g ω) :
    MemLp f 2 P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ ∫ ω, g ω ∂P := by
  have hsq : Integrable (fun ω => f ω ^ 2) P :=
    hi.mono' (hm.pow_const 2).aestronglyMeasurable
      (hb.mono fun ω h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h)
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq, integral_mono_ae hsq hi hb⟩

private theorem k_bound (C : ℝ) (N : ℕ) {A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    C * Real.exp (N * A) * (1 + Real.exp A) ^ N ≤
      (C * (2 : ℝ) ^ N) * Real.exp ((2 * N : ℕ) * A) := by
  have h₁ : 1 + Real.exp A ≤ 2 * Real.exp A := by linarith only [Real.one_le_exp hA]
  calc
    _ ≤ C * Real.exp (N * A) * (2 * Real.exp A) ^ N := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℝ) * N * A = N * A + N * A by ring, Real.exp_add]
      ring

/-- At each time the deterministic-start height has a version measured by the past. -/
public theorem flowWeak_adapted_height (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h2 : FlowBasic.Stmt)
    {s q : ℝ} (hsq : s ≤ q) {h : Height} (hp : IsPeriodic l h) :
    ∃ Y : Ω → Height, Measurable[flowTimeSigma ξ s q] Y ∧
      (fun ω => flow η d v ξ s q h ω) =ᵐ[P] Y := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hsq).2.1
  refine ⟨fun ω => Ψ ((q, h), ω), hΨm.comp (measurable_const.prodMk measurable_id), ?_⟩
  exact (hΨ q ⟨hsq, le_rfl⟩).mono fun _ he => he h hp

/-- Uniform second-moment bounds for a flow increment corrected by the noise and by the
local drift, and a bound on its conditional mean of order `τ^(3/2)`. -/
public theorem flowWeak_uniform_step (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (h1 : FlowSmoothing.Stmt) (h2 : FlowBasic.Stmt)
    {s r : ℝ} (hsr : s < r) {h : Height} (hp : IsPeriodic l h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, r ≤ q → ∀ x : Plane,
      let H := fun t ω => flow η d v ξ s t h ω
      let F := fun ω => flowWeakDrift (pairPotential η d v 0) (H q ω, x)
      MemLp F 2 P ∧ (∫ ω, F ω ^ 2 ∂P) ≤ M ∧
      ∀ τ, 0 < τ → τ ≤ 1 →
        let D := fun ω => H (q + τ) ω x - H q ω x - noiseField η d v ξ q (q + τ) x ω
        let E := fun ω => D ω - τ * F ω
        MemLp D 2 P ∧ (∫ ω, D ω ^ 2 ∂P) ≤ M * τ ^ 2 ∧ MemLp E 2 P ∧
        (∫ ω, E ω ^ 2 ∂P) ≤ M * τ ^ 2 ∧
        ∃ K : Ω → ℝ, MemLp K 2 P ∧ (∫ ω, K ω ^ 2 ∂P) ≤ M ∧
          ∀ᵐ ω ∂P, |condExp (flowTimeSigma ξ s q) P E ω| ≤ K ω * τ ^ (3 / 2 : ℝ) := by
  obtain ⟨C, N, hC, hstep⟩ := flowWeak_conditional_step η hd hv hdl hlt hξ h2
  obtain ⟨B, hB, hsmooth⟩ := flowWeak_smoothing_input η hd hv hdl hlt hξ h1 h2 hsr 3
  let w := pairPotential η d v 0
  let k := C * (2 : ℝ) ^ N
  let b₀ := 2 + |w|
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  let C₁ := k * B (2 * N)
  let C₂ := k ^ 2 * B (4 * N)
  let C₃ := b₀ ^ 2 * B 4
  have hC₁ : 0 ≤ C₁ := mul_nonneg hk (hB _)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (sq_nonneg _) (hB _)
  have hC₃ : 0 ≤ C₃ := mul_nonneg (sq_nonneg _) (hB _)
  let M := 2 * C₁ + C₂ + 2 * C₃
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M, hM, fun q hrq x => ?_⟩
  dsimp only
  let H := fun t ω => flow η d v ξ s t h ω
  let F := fun ω => flowWeakDrift w (H q ω, x)
  have hsq : s ≤ q := hsr.le.trans hrq
  obtain ⟨Y, hYm, hY⟩ := flowWeak_adapted_height η hd hv hdl hlt hξ h2 hsq hp
  obtain ⟨A, hAm, hAexp, hA⟩ := hsmooth q hrq
  let G := fun ω => flowWeakDrift w (Y ω, x)
  let K := fun ω => C * Real.exp (N * A ω) * (1 + Real.exp (A ω)) ^ N
  have hle : (flowTimeSigma ξ s q) ≤ (inferInstance : MeasurableSpace Ω) := Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hAma := hAm.mono hle le_rfl
  have hGm : Measurable[(flowTimeSigma ξ s q)] G :=
    (flowWeak_measurable_drift w).comp (hYm.prodMk measurable_const)
  have hFG : F =ᵐ[P] G := hY.mono fun ω hω => congrArg (fun u => flowWeakDrift w (u, x)) hω
  have hKa : Measurable K :=
    ((hAma.const_mul (N : ℝ)).exp.const_mul C).mul ((hAma.exp.const_add 1).pow_const N)
  have hK₀ : ∀ ω, 0 ≤ K ω := by intro ω; dsimp only [K]; positivity
  have hgood : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ IsPeriodic l (Y ω) ∧ ContDiff ℝ (⊤ : ℕ∞) (Y ω) ∧
      osc (Y ω) ≤ A ω ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x,
        ‖iteratedFDeriv ℝ i (Y ω) x‖ ≤ Real.exp (A ω) := by
    have hper := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hsq).2.2.1
    filter_upwards [hA, hY, hper] with ω hw hy hp'
    obtain ⟨h₀, hosc, hsm, hd'⟩ := hw h hp
    rw [← hy]
    exact ⟨h₀, (hp' h hp).1, hsm, hosc, hd'⟩
  have hK₁ : ∀ᵐ ω ∂P, K ω ≤ k * Real.exp ((2 * N : ℕ) * A ω) :=
    hgood.mono fun ω hω => k_bound C N hC hω.1
  have hKi : Integrable K P :=
    ((hAexp (2 * N)).1.const_mul k).mono' hKa.aestronglyMeasurable
      (hK₁.mono fun ω hω => by rw [Real.norm_of_nonneg (hK₀ ω)]; exact hω)
  have hKI₁ : (∫ ω, K ω ∂P) ≤ C₁ := by
    refine (integral_mono_ae hKi ((hAexp (2 * N)).1.const_mul k) hK₁).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hAexp (2 * N)).2 hk
  have hK₂ : ∀ᵐ ω ∂P, K ω ^ 2 ≤ k ^ 2 * Real.exp ((4 * N : ℕ) * A ω) := by
    filter_upwards [hK₁] with ω hω
    have hs := pow_le_pow_left₀ (hK₀ ω) hω 2
    refine hs.trans_eq ?_
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hKLp := sq_moment_under_bound hKa ((hAexp (4 * N)).1.const_mul (k ^ 2)) hK₂
  have hKI₂ : (∫ ω, K ω ^ 2 ∂P) ≤ C₂ := by
    refine hKLp.2.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hAexp (4 * N)).2 (sq_nonneg _)
  have hG₂ : ∀ᵐ ω ∂P, G ω ^ 2 ≤ b₀ ^ 2 * Real.exp ((4 : ℕ) * A ω) := by
    filter_upwards [hgood] with ω hω
    have hs := flowWeak_drift_exp_bound w (hω.2.2.1.of_le (by simp)) hω.1 x
      (hω.2.2.2.2 1 (by decide) (by decide) x) (hω.2.2.2.2 2 (by decide) (by decide) x)
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs, mul_pow, pow_two (Real.exp _), ← Real.exp_add] at hsq'
    convert hsq' using 3; norm_num; ring
  have hGLp := sq_moment_under_bound (hGm.mono hle le_rfl)
    ((hAexp 4).1.const_mul (b₀ ^ 2)) hG₂
  have hFLp := hGLp.1.ae_eq hFG.symm
  have hFI₃ : (∫ ω, F ω ^ 2 ∂P) ≤ C₃ := by
    rw [integral_congr_ae (hFG.mono fun _ hω => congrArg (· ^ 2) hω)]
    refine hGLp.2.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hAexp 4).2 (sq_nonneg _)
  refine ⟨hFLp, hFI₃.trans (by dsimp only [M]; linarith only [hC₁, hC₂, hC₃]),
    fun τ hτ hτ₁ => ?_⟩
  let D := fun ω => H (q + τ) ω x - H q ω x - noiseField η d v ξ q (q + τ) x ω
  let D' := fun ω => flow η d v ξ q (q + τ) (Y ω) ω x - Y ω x -
    noiseField η d v ξ q (q + τ) x ω
  let E := fun ω => D ω - τ * F ω
  have hYb : ∀ᵐ ω ∂P, IsPeriodic l (Y ω) ∧ ContDiff ℝ 3 (Y ω) ∧ osc (Y ω) ≤ A ω ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i (Y ω) y‖ ≤ Real.exp (A ω) :=
    hgood.mono fun ω ⟨_, hp, hs, ho, hd'⟩ => ⟨hp, hs.of_le (by simp), ho, hd'⟩
  have hstep' := hstep s q τ hτ hτ₁ x Y hYm A (fun ω => Real.exp (A ω)) hYb hKi
    (Eventually.of_forall hK₀)
  obtain ⟨hD'Lp, hD'₂, hcond⟩ := hstep'
  have heq : D =ᵐ[P] D' := by
    have hck := (h2 η d v l hd hv hdl hlt Ω P ξ hξ s q hsq).2.2.2.2.1 (q + τ)
      (le_add_of_nonneg_right hτ.le)
    filter_upwards [hY, hck] with ω hy hω
    dsimp only [D, D', H]
    rw [← hy, hω h hp]
  have hDLp := hD'Lp.ae_eq heq.symm
  have hD₂ : (∫ ω, D ω ^ 2 ∂P) ≤ C₁ * τ ^ 2 := by
    rw [integral_congr_ae (heq.mono fun _ hω => congrArg (· ^ 2) hω)]
    exact hD'₂.trans (mul_le_mul_of_nonneg_right hKI₁ (sq_nonneg _))
  have hELp : MemLp E 2 P := hDLp.sub (hFLp.const_mul τ)
  have hE₂ : (∫ ω, E ω ^ 2 ∂P) ≤ M * τ ^ 2 := by
    have hiD := (memLp_two_iff_integrable_sq hDLp.aestronglyMeasurable).1 hDLp
    have hiF := (memLp_two_iff_integrable_sq hFLp.aestronglyMeasurable).1 hFLp
    have hiE := (memLp_two_iff_integrable_sq hELp.aestronglyMeasurable).1 hELp
    calc
      _ ≤ ∫ ω, 2 * D ω ^ 2 + (2 * τ ^ 2) * F ω ^ 2 ∂P := by
        refine integral_mono hiE ((hiD.const_mul 2).add (hiF.const_mul _)) (fun ω => ?_)
        dsimp only [E]
        nlinarith only [sq_nonneg (D ω + τ * F ω)]
      _ ≤ _ := by
        rw [integral_add (hiD.const_mul _) (hiF.const_mul _), integral_const_mul, integral_const_mul]
        have hI := mul_le_mul_of_nonneg_left hFI₃ (by positivity : 0 ≤ 2 * τ ^ 2)
        dsimp only [M]
        nlinarith only [hD₂, hI, mul_nonneg hC₂ (sq_nonneg τ)]
  refine ⟨hDLp, hD₂.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)), hELp, hE₂,
    K, hKLp.1, hKI₂.trans ?_, ?_⟩
  · dsimp only [M]; linarith only [hC₁, hC₂, hC₃]
  · dsimp only [M]; linarith only [hC₁, hC₃]
  · have hFcond : condExp (flowTimeSigma ξ s q) P (fun ω => τ * F ω) =ᵐ[P] fun ω => τ * G ω :=
      (condExp_congr_ae (hFG.mono fun ω he => congrArg (τ * ·) he)).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hle (hGm.const_mul τ).stronglyMeasurable
          ((hGLp.1.integrable (by norm_num)).const_mul τ)))
    have hEcond : condExp (flowTimeSigma ξ s q) P E =ᵐ[P] fun ω => condExp (flowTimeSigma ξ s q) P D' ω - τ * G ω :=
      (condExp_sub (hDLp.integrable (by norm_num)) ((hFLp.integrable (by norm_num)).const_mul τ) _).trans
        ((condExp_congr_ae heq).sub hFcond)
    filter_upwards [hEcond, hcond] with ω he hb
    exact he ▸ hb

end KPZ.Foundations
