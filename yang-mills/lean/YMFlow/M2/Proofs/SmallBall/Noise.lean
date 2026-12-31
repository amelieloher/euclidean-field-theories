module

public import YMFlow.M2.Proofs.SmallBall.Haar
public import YMFlow.M1.Defs.FlowData
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart02

/-!
# SmallBall, helper: the laws of one step, the noise on a ball, the lower bound of the block law

`isProbabilityMeasure_*` are copied from `tests/Tests.lean` (with `isProbabilityMeasure_normalised`).
`noiseLaw_ball_ge`: the noise law of a ball `{fd · V < s}` is at least `haar{fd · 1 < s} e^{-P}` when
`γρ ≤ P` on the ball (the normaliser is at most one since `ρ ≥ 0`). `blockLaw_ge`: the block law of
an event `E` is at least `μ(A) p^{#Y}` when, for `U ∈ A`, every noise field with `ζ_e` in sets `P U e`
of noise probability `≥ p` (`e ∈ Y`) gives a field of `E` (for every `ω`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ}

theorem isProbabilityMeasure_normalised {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (w : α → ℝ≥0∞) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ ⊤)
    (hw : ∀ x, a ≤ w x ∧ w x ≤ b) :
    IsProbabilityMeasure ((∫⁻ x, w x ∂μ)⁻¹ • μ.withDensity w) := by
  have h1 : a ≤ ∫⁻ x, w x ∂μ := by
    calc a = ∫⁻ _, a ∂μ := by simp
      _ ≤ ∫⁻ x, w x ∂μ := lintegral_mono fun x => (hw x).1
  have h2 : ∫⁻ x, w x ∂μ ≤ b := by
    calc ∫⁻ x, w x ∂μ ≤ ∫⁻ _, b ∂μ := lintegral_mono fun x => (hw x).2
      _ = b := by simp
  have h0 : ∫⁻ x, w x ∂μ ≠ 0 := by
    intro h
    rw [h] at h1
    exact ha (nonpos_iff_eq_zero.1 h1)
  have htop : ∫⁻ x, w x ∂μ ≠ ⊤ := ne_top_of_le_ne_top hb h2
  refine ⟨?_⟩
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem isProbabilityMeasure_noiseLaw (γ : ℝ) : IsProbabilityMeasure (noiseLaw N γ) := by
  haveI := isProbabilityMeasure_haarSU N
  set B : ℝ := |γ| * 2 with hB
  have hbd : ∀ V : SU N, |(-γ) * rho V| ≤ B := by
    intro V
    obtain ⟨h0, h2⟩ := Lib.Misc.rho_mem_Icc' V
    rw [abs_mul, abs_neg, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  unfold noiseLaw
  exact isProbabilityMeasure_normalised (haarSU N) _
    (a := ENNReal.ofReal (Real.exp (-B))) (b := ENNReal.ofReal (Real.exp B))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    fun V => ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hbd V)).1])),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (hbd V)).2]))⟩

theorem isProbabilityMeasure_noiseField (Lc : ℕ+) (γ : ℝ) :
    IsProbabilityMeasure (noiseField N Lc γ) := by
  haveI := isProbabilityMeasure_noiseLaw (N := N) γ
  unfold noiseField
  infer_instance

/-- The map `(U, ζ, ω) ↦ (ζ_e Q_e(U, ω))_e` of the block average is measurable. -/
theorem measurable_blockMap {Lc Lf : ℕ+}
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) :
    Measurable fun p : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω Lc) =>
      fun e => p.2.1 e * Q p.1 p.2.2 e := by
  refine measurable_pi_iff.2 fun e => ?_
  have h1 : Measurable fun p : Field (Torus Lf) (SU N) ×
      (Field (Torus Lc) (SU N) × Ω Lc) => p.2.1 e :=
    (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun p : Field (Torus Lf) (SU N) ×
      (Field (Torus Lc) (SU N) × Ω Lc) => Q p.1 p.2.2 e :=
    (measurable_pi_apply e).comp
      (hQ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  exact h1.mul h2

theorem isProbabilityMeasure_blockLaw {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockLaw h Q hQ γ μ) := by
  haveI := isProbabilityMeasure_noiseField (N := N) Lc γ
  haveI := Lib.Misc.isProbabilityMeasure_omegaLaw Lc
  unfold blockLaw
  exact Measure.isProbabilityMeasure_map (measurable_blockMap Q hQ).aemeasurable

theorem isProbabilityMeasure_flowLaw {b : ℕ} (hb : 0 < b) (βstar : ℝ) (Q : QFun N b)
    (hQ : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
      Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2)
    (n : ℕ) (L' : ℕ+) (βs : ℕ → ℝ) :
    ∀ (m : ℕ) (h : Defined N b βstar n βs m),
      IsProbabilityMeasure (flowLaw b hb βstar Q hQ n L' βs m h)
  | 0, _ => isProbabilityMeasure_wilsonLaw N _ _
  | m + 1, h => by
      haveI := isProbabilityMeasure_flowLaw hb βstar Q hQ n L' βs m h.prev
      exact isProbabilityMeasure_blockLaw _ _ (hQ _) _ _

theorem continuous_fd_left (V : SU N) : Continuous fun ζ : SU N => fd ζ V := by
  have hc : Continuous fun ζ : SU N => Lib.SUChart.mat ζ := continuous_subtype_val
  exact (hc.sub continuous_const).norm

/-- **The noise on a ball.** -/
theorem noiseLaw_ball_ge {γ : ℝ} (hγ : 0 ≤ γ) (V : SU N) (s P : ℝ)
    (hP : ∀ ζ : SU N, fd ζ V < s → γ * rho ζ ≤ P) :
    haarSU N {W | fd W 1 < s} * ENNReal.ofReal (Real.exp (-P)) ≤
      noiseLaw N γ {ζ | fd ζ V < s} := by
  haveI := isProbabilityMeasure_haarSU N
  set w : SU N → ℝ≥0∞ := fun V => ENNReal.ofReal (Real.exp (-γ * rho V)) with hw
  have hB : MeasurableSet {ζ : SU N | fd ζ V < s} :=
    (isOpen_lt (continuous_fd_left V) continuous_const).measurableSet
  have hZ : ∫⁻ V, w V ∂haarSU N ≤ 1 := by
    calc ∫⁻ V, w V ∂haarSU N ≤ ∫⁻ _, 1 ∂haarSU N := lintegral_mono fun V => by
          rw [hw, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
          have := mul_nonneg hγ (Lib.Misc.rho_mem_Icc' V).1
          linarith
      _ = 1 := by simp
  have hZinv : 1 ≤ (∫⁻ V, w V ∂haarSU N)⁻¹ := ENNReal.one_le_inv.2 hZ
  change haarSU N {W | fd W 1 < s} * _ ≤ ((∫⁻ V, w V ∂haarSU N)⁻¹ • (haarSU N).withDensity w) _
  rw [Measure.smul_apply, withDensity_apply _ hB, smul_eq_mul, ← haar_ball_eq V s]
  calc haarSU N {ζ | fd ζ V < s} * ENNReal.ofReal (Real.exp (-P))
      = ∫⁻ _ in {ζ | fd ζ V < s}, ENNReal.ofReal (Real.exp (-P)) ∂haarSU N := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ ζ in {ζ | fd ζ V < s}, w ζ ∂haarSU N := by
        refine setLIntegral_mono' hB fun ζ hζ => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := hP ζ hζ
        linarith
    _ = 1 * ∫⁻ ζ in {ζ | fd ζ V < s}, w ζ ∂haarSU N := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left hZinv _

/-- The product measure of any set is at least the integral of the measures of its sections. -/
theorem prod_ge_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite ν] (G : Set (α × β)) :
    ∫⁻ x, ν (Prod.mk x ⁻¹' G) ∂μ ≤ μ.prod ν G := by
  rw [← measure_toMeasurable G, Measure.prod_apply (measurableSet_toMeasurable _ _)]
  exact lintegral_mono fun x => measure_mono (Set.preimage_mono (subset_toMeasurable _ _))

/-- **The lower bound of the block law.** -/
theorem blockLaw_ge {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc)
    (Q : Field (Torus Lf) (SU N) → Ω Lc → Field (Torus Lc) (SU N))
    (hQ : Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q p.1 p.2) (γ : ℝ)
    (μ : Measure (Field (Torus Lf) (SU N))) [IsProbabilityMeasure μ]
    (E : Set (Field (Torus Lc) (SU N))) (hE : MeasurableSet E)
    (A : Set (Field (Torus Lf) (SU N))) (hA : MeasurableSet A)
    (Y : Finset (Link (Torus Lc))) (P : Field (Torus Lf) (SU N) → Link (Torus Lc) → Set (SU N))
    (p : ℝ≥0∞) (hP : ∀ U ∈ A, ∀ e ∈ Y, p ≤ noiseLaw N γ (P U e))
    (hsub : ∀ U ∈ A, ∀ ζ : Field (Torus Lc) (SU N), (∀ e ∈ Y, ζ e ∈ P U e) →
      ∀ ω, (fun e => ζ e * Q U ω e) ∈ E) :
    μ A * p ^ Y.card ≤ blockLaw h Q hQ γ μ E := by
  classical
  haveI := isProbabilityMeasure_noiseLaw (N := N) γ
  haveI := isProbabilityMeasure_noiseField (N := N) Lc γ
  haveI := Lib.Misc.isProbabilityMeasure_omegaLaw Lc
  unfold blockLaw
  rw [Measure.map_apply (measurable_blockMap Q hQ) hE]
  set G : Set (Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω Lc)) :=
    {x | x.1 ∈ A ∧ ∀ e ∈ Y, x.2.1 e ∈ P x.1 e} with hG
  have hGE : G ⊆ (fun p : Field (Torus Lf) (SU N) × (Field (Torus Lc) (SU N) × Ω Lc) =>
      fun e => p.2.1 e * Q p.1 p.2.2 e) ⁻¹' E := fun x hx => hsub x.1 hx.1 x.2.1 hx.2 x.2.2
  refine le_trans ?_ (measure_mono hGE)
  refine le_trans ?_ (prod_ge_lintegral _ _ G)
  have hsec : ∀ U, A.indicator (fun _ => p ^ Y.card) U ≤
      ((noiseField N Lc γ).prod (omegaLaw Lc)) (Prod.mk U ⁻¹' G) := by
    intro U
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU]
      have hsub2 : (Set.univ.pi fun e => if e ∈ Y then P U e else Set.univ) ×ˢ
          (Set.univ : Set (Ω Lc)) ⊆ Prod.mk U ⁻¹' G := by
        rintro ⟨ζ, ω⟩ ⟨hζ, -⟩
        refine ⟨hU, fun e he => ?_⟩
        have := hζ e (Set.mem_univ e)
        simpa [he] using this
      refine le_trans ?_ (measure_mono hsub2)
      rw [Measure.prod_prod, measure_univ, mul_one, noiseField, Measure.pi_pi]
      calc p ^ Y.card = ∏ e ∈ Y, p := (Finset.prod_const p).symm
        _ = ∏ e, if e ∈ Y then p else 1 := by rw [Finset.prod_ite_mem, Finset.univ_inter]
        _ ≤ ∏ e, noiseLaw N γ (if e ∈ Y then P U e else Set.univ) := by
            refine Finset.prod_le_prod' fun e _ => ?_
            by_cases he : e ∈ Y
            · simp only [he, if_true]; exact hP U hU e he
            · simp [he]
    · rw [Set.indicator_of_notMem hU]; exact bot_le
  calc μ A * p ^ Y.card = ∫⁻ U, A.indicator (fun _ => p ^ Y.card) U ∂μ := by
        rw [lintegral_indicator_const hA, mul_comm]
    _ ≤ _ := lintegral_mono hsec

end YMFlow.M2.Proofs.SmallBall
