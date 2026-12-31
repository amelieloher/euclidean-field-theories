module

public import KPZ.Defs.Sec08
public import KPZ.Defs.SHF.Junction
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Corollary 3.5 of the SHF paper: the kernels at several times as a tested path measure

`paper-shf/sections/03-junction.tex:227–235`. For times `τ₀ < … < τ_{k+1}`, measurable
`A, B ≥ 0` with `β = ∬ A(x) p_T(y-x) B(y) dx dy ∈ (0, ∞)` (`T = τ_{k+1} - τ₀`), the law of ends
`ω = β⁻¹ A(x) p_T(y-x) B(y) dx dy` (`multiEnds`) and a bounded measurable `ψ` on `(ℝ²)^{k+2}`,
almost surely

`∫ (A(x₀) B(x_{k+1}) ∏_j K^I_{τ_j,τ_{j+1}}(x_j, x_{j+1})) ψ(x) dx`
`  = β 𝐌^I(ψ(X_{τ₀}, …, X_{τ_{k+1}}))`

(`multi_bochner`), a Bochner integral on each side; and `∫ A B ∏ K = β e^{G^I}` is finite
almost surely (`multi_lintegral_mass`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The finite measure `A(x) p_T(y - x) B(y) dx dy` on pairs of ends (before normalisation by
`β`), in the proof of Corollary 3.5 (`paper-shf/sections/03-junction.tex:229`). -/
@[expose] public noncomputable def multiEnds (A B : Plane → ℝ≥0∞) (T : ℝ) :
    Measure (Plane × Plane) :=
  (volume : Measure (Plane × Plane)).withDensity fun z =>
    A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1))

/-- The Bochner integral of `Q.toReal * ψ` through the positive and negative parts. -/
public theorem multi_integral_toReal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q : α → ℝ≥0∞} (hQ : Measurable Q) (hQf : ∫⁻ x, Q x ∂μ ≠ ⊤) {ψ : α → ℝ}
    (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) :
    ∫ x, (Q x).toReal * ψ x ∂μ =
      (∫⁻ x, Q x * ENNReal.ofReal (ψ x) ∂μ).toReal -
        (∫⁻ x, Q x * ENNReal.ofReal (-ψ x) ∂μ).toReal := by
  have hfin : ∀ᵐ x ∂μ, Q x < ⊤ := ae_lt_top hQ hQf
  have hint : Integrable (fun x => (Q x).toReal * ψ x) μ := by
    refine Integrable.mono'
      ((integrable_toReal_of_lintegral_ne_top hQ.aemeasurable hQf).mul_const M) ?_ ?_
    · exact (hQ.ennreal_toReal.mul hψ).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hM x) ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  congr 2
  · refine lintegral_congr_ae ?_
    filter_upwards [hfin] with x hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  · refine lintegral_congr_ae ?_
    filter_upwards [hfin] with x hx
    rw [← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

/-- The Bochner integral of a bounded measurable function against a finite measure, through the
positive and negative parts. -/
public theorem multi_integral_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ univ ≠ ⊤) {Φ : α → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ x, |Φ x| ≤ M) :
    ∫ x, Φ x ∂μ =
      (∫⁻ x, ENNReal.ofReal (Φ x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-Φ x) ∂μ).toReal := by
  have : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  refine integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (Integrable.of_bound hΦ.aestronglyMeasurable M (Eventually.of_forall fun x => ?_))
  rw [Real.norm_eq_abs]
  exact hM x

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
  {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}

/-- Evaluation of a path at finitely many times is measurable. -/
public theorem multi_measurable_eval {k : ℕ} (τ : Fin k → ℝ) :
    Measurable fun (X : Path) (i : Fin k) => X (τ i) :=
  measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _

/-- **The kernels at several times as a path measure (lintegral form).** Almost surely
`∫ A(x₀) B(x_{k+1}) ∏_j K^I_j G(x) dx = β ∫ G(X_{τ₀}, …) d𝐌^I` for the law `β⁻¹ multiEnds`. -/
public theorem multi_lintegral_eq (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {G : (Fin (k + 2) → Plane) → ℝ≥0∞} (hG : Measurable G) :
    ∀ᵐ ω ∂P, ∫⁻ x : Fin (k + 2) → Plane, A (x 0) * B (x (Fin.last (k + 1))) *
        ((∏ j : Fin (k + 1), transitionKernel η d v ξ I (τ j.castSucc) (τ j.succ)
          (x j.castSucc) (x j.succ) ω) * G x) =
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ *
        ∫⁻ X, G (fun i => X (τ i)) ∂pathMeasure η d v ξ I (τ 0) (τ (Fin.last (k + 1)))
          (Kernel.const Ω ((multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ)⁻¹ •
            multiEnds A B (τ (Fin.last (k + 1)) - τ 0))) ω := by
  set T := τ (Fin.last (k + 1)) - τ 0
  set β := multiEnds A B T univ
  have hm := hξ.measurable_uncurry
  have hGτ : Measurable fun X : Path => G (fun i => X (τ i)) := hG.comp (multi_measurable_eval τ)
  have hdens : Measurable fun z : Plane × Plane =>
      A z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) := by
    refine (hA.comp measurable_fst).mul (hB.comp measurable_snd) |>.mul ?_
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  filter_upwards [multi_split_ends η hξ hd hv hl hI τ hτ hA hB hG] with ω hω
  have hinner : Measurable fun z : Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Icc (τ 0) (τ (Fin.last (k + 1)))) X ω) *
        G (fun i => X (τ i)) ∂bridge (τ 0) (τ (Fin.last (k + 1))) z.1 z.2 := by
    have hw := Foundations.Measurability.measurable_weight η hd hv hl hm
      (hI.inter measurableSet_Icc) ((Metric.isBounded_Icc (τ 0)
        (τ (Fin.last (k + 1)))).subset inter_subset_right)
    have h := Foundations.Measurability.measurable_lintegral_bridge (Ω := Ω) (τ 0)
      (τ (Fin.last (k + 1)))
      (f := fun p => ENNReal.ofReal (weight η d v ξ (I ∩ Icc (τ 0) (τ (Fin.last (k + 1))))
        p.2 p.1.2) * G (fun i => p.2 (τ i)))
      ((ENNReal.measurable_ofReal.comp (hw.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst)))).mul (hGτ.comp measurable_snd))
    exact (h.comp (measurable_id.prodMk measurable_const) : _)
  rw [← hω, multi_lintegral_pathMeasure η hd hv hl hm hI _ _ _ hGτ ω, lintegral_smul_measure,
    multiEnds, lintegral_withDensity_eq_lintegral_mul _ hdens hinner, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hβ0 hβt, one_mul]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, mul_assoc]
  rfl

/-- The total mass of `𝐌^I` is the mass `e^{G^I}`. -/
public theorem multi_pathMeasure_univ (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ}
    {ω₀ : Measure (Plane × Plane)} {ω : Ω} :
    pathMeasure η d v ξ I s t (Kernel.const Ω ω₀) ω univ =
      mass η d v ξ I s t (Kernel.const Ω ω₀) ω := by
  rw [← lintegral_one, multi_lintegral_pathMeasure η hd hv hl hm hI _ _ _
    (G := fun _ => 1) measurable_const ω]
  simp only [mul_one, mass, Kernel.const_apply]

/-- The mass `β e^{G^I}` as the integral of `A B ∏ K`, almost surely. -/
public theorem multi_lintegral_mass (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ x : Fin (k + 2) → Plane, A (x 0) * B (x (Fin.last (k + 1))) *
        ∏ j : Fin (k + 1), transitionKernel η d v ξ I (τ j.castSucc) (τ j.succ)
          (x j.castSucc) (x j.succ) ω =
      multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ *
        mass η d v ξ I (τ 0) (τ (Fin.last (k + 1)))
          (Kernel.const Ω ((multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ)⁻¹ •
            multiEnds A B (τ (Fin.last (k + 1)) - τ 0))) ω := by
  have hm := hξ.measurable_uncurry
  filter_upwards [multi_lintegral_eq η hξ hd hv hl hI τ hτ hA hB hβ0 hβt (G := 1)
    measurable_const] with ω hω
  simp only [Pi.one_apply, mul_one, lintegral_const, one_mul] at hω
  rw [hω, multi_pathMeasure_univ η hd hv hl hm hI]

/-- **The kernels at several times as a tested path measure** (Bochner form), almost surely:
`∫ (A(x₀) B(x_{k+1}) ∏_j K^I_j).toReal ψ(x) dx = β ∫ ψ(X_{τ₀}, …, X_{τ_{k+1}}) d𝐌^I`. -/
public theorem multi_bochner (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I) {k : ℕ}
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) {A B : Plane → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M) :
    ∀ᵐ ω ∂P, ∫ x : Fin (k + 2) → Plane, (A (x 0) * B (x (Fin.last (k + 1))) *
        ∏ j : Fin (k + 1), transitionKernel η d v ξ I (τ j.castSucc) (τ j.succ)
          (x j.castSucc) (x j.succ) ω).toReal * ψ x =
      (multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ).toReal *
        ∫ X, ψ (fun i => X (τ i)) ∂pathMeasure η d v ξ I (τ 0) (τ (Fin.last (k + 1)))
          (Kernel.const Ω ((multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ)⁻¹ •
            multiEnds A B (τ (Fin.last (k + 1)) - τ 0))) ω := by
  set β := multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ with hβ
  set ω₀ := β⁻¹ • multiEnds A B (τ (Fin.last (k + 1)) - τ 0) with hω₀
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hprob : IsProbabilityMeasure ω₀ := by
    constructor
    rw [hω₀, Measure.smul_apply, smul_eq_mul, ← hβ, ENNReal.inv_mul_cancel hβ0 hβt]
  have hmass := junction_mass_const_ne_top hξ η hd hv hdl hI (τ 0) (τ (Fin.last (k + 1))) ω₀
  filter_upwards [multi_lintegral_eq η hξ hd hv hl hI τ hτ hA hB hβ0 hβt
      (G := fun x => ENNReal.ofReal (ψ x)) (ENNReal.measurable_ofReal.comp hψ),
    multi_lintegral_eq η hξ hd hv hl hI τ hτ hA hB hβ0 hβt
      (G := fun x => ENNReal.ofReal (-ψ x)) (ENNReal.measurable_ofReal.comp hψ.neg),
    multi_lintegral_mass η hξ hd hv hl hI τ hτ hA hB hβ0 hβt, hmass] with ω h₁ h₂ h₃ h₄
  have hQ : Measurable fun x : Fin (k + 2) → Plane => A (x 0) * B (x (Fin.last (k + 1))) *
      ∏ j : Fin (k + 1), transitionKernel η d v ξ I (τ j.castSucc) (τ j.succ)
        (x j.castSucc) (x j.succ) ω :=
    ((multi_measurable_ends (k := k) hA hB).mul
      (multi_measurable_prodKernel η hd hv hl hm hI τ ω) : _)
  have hQf : (∫⁻ x : Fin (k + 2) → Plane, A (x 0) * B (x (Fin.last (k + 1))) *
      ∏ j : Fin (k + 1), transitionKernel η d v ξ I (τ j.castSucc) (τ j.succ)
        (x j.castSucc) (x j.succ) ω) ≠ ⊤ := by
    rw [h₃]
    exact ENNReal.mul_ne_top hβt h₄
  have hpm : pathMeasure η d v ξ I (τ 0) (τ (Fin.last (k + 1))) (Kernel.const Ω ω₀) ω univ ≠ ⊤ := by
    rw [multi_pathMeasure_univ η hd hv hl hm hI]
    exact h₄
  rw [multi_integral_toReal_mul hQ hQf hψ hM,
    multi_integral_bounded hpm (Φ := fun X : Path => ψ (fun i => X (τ i)))
      (hψ.comp (multi_measurable_eval τ)) (fun X => hM _)]
  simp only [mul_assoc] at h₁ h₂ ⊢
  rw [h₁, h₂, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_sub]

end KPZ.SHF
