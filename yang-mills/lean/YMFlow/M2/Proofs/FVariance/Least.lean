module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Haar.Haar05
public import YMFlow.Lib.Haar.PB1
public import YMFlow.Lib.Taylor.Taylor28

/-!
# x.fvariance: the least energy fields (05:136-138)

For a law `μ` of the subsection, a smooth `f ∈ L²(μ)` with `v = var_μ f > 0`, Lemma l.hs gives the
solution `𝖷_f = H⁻¹∂f`; every solution `𝖷` of `H𝖷 = ∂f`, divided by `v`, satisfies the constraint and has
the least energy `1/v`, and every field of least energy is `𝖷/v` almost everywhere. The value
`E[f ∂*𝖷] = E⟨∂f, 𝖷⟩ = v` comes from the covariance clause of l.hs, and the energy of `𝖷` from the
defining identity of `H⁻¹` tested against `𝖷` itself.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.FVariance

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The energy of `c𝖷` for `𝖷 ∈ 𝔡(μ)` with square integrable witnesses `g`, `G`:
`ofReal (c² E[g² + |G|²])`. -/
private theorem energy_smul {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ)
    {X : (ι → SU N) → (ι → Lie N)} (hX : HS.InFd μ X) {g : (ι → SU N) → ℝ}
    {G : (ι → SU N) → HS.TwoForm ι N} (hg : HS.IsDivergence μ X g) (hG : HS.IsExtDeriv X G)
    (hG2 : MemLp G 2 μ) (c : ℝ) :
    HS.energy μ (c • X) =
      ENNReal.ofReal (c ^ 2 * ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ) := by
  haveI := hμ.1
  obtain ⟨d⟩ := YMFlow.Lib.Haar.IsLaw.data hμ
  rw [YMFlow.Lib.Haar.energy_eq d (YMFlow.Lib.Taylor.inFd_smul c hX)
    (YMFlow.Lib.Taylor.isDiv_smul c hg) (YMFlow.Lib.Taylor.isExt_smul c hG) (hG2.const_smul c)]
  have hint : Integrable (fun U => g U ^ 2 + HS.twoNormSq (G U)) μ :=
    ((memLp_two_iff_integrable_sq hg.2.1.1).1 hg.2.1).add
      (YMFlow.Lib.Haar.integrable_twoNormSq hG2)
  have hnn : ∀ U, 0 ≤ c ^ 2 * (g U ^ 2 + HS.twoNormSq (G U)) := fun U =>
    mul_nonneg (sq_nonneg c) (add_nonneg (sq_nonneg _) (YMFlow.Lib.Misc.twoNormSq_nonneg _))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Filter.Eventually.of_forall hnn)]
  refine lintegral_congr fun U => ?_
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, HS.twoNormSq, mul_pow, ← Finset.mul_sum]
  ring

/-- **The least energy fields of l.hs** (02:136-140, 05:136-138), for a smooth `f ∈ L²(μ)` with
`v = var_μ f > 0`: a solution of `H𝖷 = ∂f` exists; for every solution `𝖷`, `𝖷/v` lies in `𝔡(μ)`,
satisfies the constraint and has the least energy; every admissible field of least energy is `𝖷/v`
almost everywhere; and the least energy is `ofReal v⁻¹`. -/
theorem least_fields (hB : M2.HSBound.Stmt N) {μ : Measure (ι → SU N)} (hμ : HS.IsLaw μ)
    {f : (ι → SU N) → ℝ} (hf : MemLp f 2 μ) (hs : HS.IsSmooth f) {v : ℝ}
    (hvdef : v = ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) (hv : 0 < v) :
    HS.leastEnergy μ f = ENNReal.ofReal v⁻¹ ∧
    (∃ Xs, HS.IsInverse μ (HS.grad f) Xs) ∧
    ∀ Xs, HS.IsInverse μ (HS.grad f) Xs →
      (HS.InFd μ (fun U => v⁻¹ • Xs U) ∧
        (∃ g, HS.IsDivergence μ (fun U => v⁻¹ • Xs U) g ∧ ∫ U, f U * g U ∂μ = 1) ∧
        HS.energy μ (fun U => v⁻¹ • Xs U) = HS.leastEnergy μ f) ∧
      ∀ X, HS.InFd μ X → (∃ g, HS.IsDivergence μ X g ∧ ∫ U, f U * g U ∂μ = 1) →
        HS.energy μ X = HS.leastEnergy μ f → X =ᵐ[μ] fun U => v⁻¹ • Xs U := by
  haveI := hμ.1
  obtain ⟨Xf, -, -, -, -, -, -, -, -, -, -, -, -, hcov, -, hsm, hle⟩ := hB ι μ hμ f hf
  obtain ⟨hinv, huniq⟩ := hsm hs
  subst hvdef
  obtain ⟨hLE, -, -, -, -, hun⟩ := hle hv
  rw [one_div] at hLE
  refine ⟨hLE, ⟨Xf, hinv⟩, fun Xs hXs => ?_⟩
  have hae : Xs =ᵐ[μ] Xf := huniq Xs hXs
  -- `E⟨∂f, 𝖷⟩ = var f` (the covariance clause of l.hs)
  have hval : HS.meanGradPair μ f Xs = ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ := by
    have e1 : HS.meanGradPair μ f Xs = HS.meanGradPair μ f Xf := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with U hU
      rw [hU]
    rw [e1, ← hcov f hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [sq]
  obtain ⟨-, -, hFd, hform⟩ := hXs
  obtain ⟨-, -, ⟨g, hg⟩, ⟨G, hG, hG2⟩⟩ := id hFd
  set v := ∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ with hv_def
  -- `E[f ∂*𝖷] = v` and `E[(∂*𝖷)² + |d𝖷|²] = v`
  have hfg : ∫ U, f U * g U ∂μ = v := by rw [← hg.2.2 f hs]; exact hval
  have hen : ∫ U, (g U ^ 2 + HS.twoNormSq (G U)) ∂μ = v := by
    rw [← hval, show HS.meanGradPair μ f Xs = ∫ U, ∑ e, inner ℝ (HS.grad f U e) (Xs U e) ∂μ from rfl,
      ← hform Xs hFd g G g G hg hG hG2 hg hG hG2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [YMFlow.Lib.Haar.twoInner_self, sq]
  have hvne : v ≠ 0 := hv.ne'
  refine ⟨⟨YMFlow.Lib.Taylor.inFd_smul v⁻¹ hFd, ⟨v⁻¹ • g, YMFlow.Lib.Taylor.isDiv_smul v⁻¹ hg, ?_⟩,
    ?_⟩, fun X hX hc hE => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) v⁻¹]
    rw [integral_const_mul, hfg, inv_mul_cancel₀ hvne]
  · rw [show (fun U => v⁻¹ • Xs U) = v⁻¹ • Xs from rfl, energy_smul hμ hFd hg hG hG2, hen, hLE]
    congr 1
    field_simp
  · refine (hun X hX hc (hE.trans (by rw [hLE, one_div]))).trans ?_
    filter_upwards [hae] with U hU
    rw [hU]

end YMFlow.M2.Proofs.FVariance
