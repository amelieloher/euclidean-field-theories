module

public import KPZ.Proofs.SHF.Polymer.CM1.Bridge
public import KPZ.Proofs.SHF.Polymer.CM1.Prelimit
public import KPZ.Statements.SHF.JunctionMulti
public import KPZ.Proofs.SHF.TheoremE.PolymerSplit
import KPZ.Proofs.SHF.JunctionMulti
import KPZ.Proofs.SHF.Polymer.PiecesMean
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Theorem E(a), Step 1: the junction estimate between `N^ς(ψ)` and `K ∫ ψ d𝐏^v_T`

Source: `paper-shf/sections/07-polymer.tex:23-33` ((e.N) and (e.N.junction)): "By Corollary 3.5
with `f = g = p_1`, for `ς ≤ min(2Δ₀/3, 2)`,
`sup_{0<v≤1} E[(N^0(ψ) - N^ς(ψ))²] ≤ C m² e^{CT} ‖ψ‖²_∞/(1 + log(2/ς))`."

* `ae_multiZero_eq_polymer`: almost surely `N^0(ψ) = K^1_{0,T}(0,0) ∫ ψ(X_{t_0}, …) d𝐏^v_T` for
  `0 ≤ ψ` bounded continuous ((e.N); from `lintegral_polymer_eq`).
* `lintegral_sq_polymer_sub_le`: in the window `𝔉(1)`, at least one interior time (`m ≥ 1`):
  `E[(K ∫ ψ d𝐏^v_T - N^ς(ψ))²] ≤ B(ς)` (Corollary 3.5 and the a.s. identities).

`multiZero'`, `multiGap'`, `measurable_tk'`, `measurable_multiZero'`, `ae_gapIntegral_eq'` are
copies of the private declarations of `Polymer/CM1/Prelimit.lean`.
-/

open MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

open PolymerProof PolymerProof.CM1

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {m : ℕ}

theorem measurable_tk' (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) : Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Icc s t)
    measurableSet_Icc).2.1

variable (d v ξ) in
/-- `N^0 = 𝒵_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` of (e.ZP), as in Corollary 3.5. -/
@[expose] public noncomputable def multiZero' (t : Fin (m + 2) → ℝ) (b : ℝ) (ψ : (Fin (m + 2) → Plane) → ℝ)
    (ω : Ω) : ℝ :=
  ∫ x : Fin (m + 2) → Plane,
    (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
      (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
      (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

variable (d v ξ) in
/-- `N^ς = 𝒵^ς_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)`, as in Corollary 3.5. -/
@[expose] public noncomputable def multiGap' (t : Fin (m + 2) → ℝ) (b ς : ℝ) (ψ : (Fin (m + 2) → Plane) → ℝ)
    (ω : Ω) : ℝ :=
  ∫ x : Fin (m + 2) → Plane,
    (∏ i : Fin (m + 1), if i.val = 0 then
        (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ)) (t i.castSucc) (t i.succ)
          (x i.castSucc) (x i.succ) ω).toReal
      else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
        (transitionKernel η d v ξ (Icc (t i.castSucc + ς) (t i.succ)) (t i.castSucc + ς) (t i.succ)
          x' (x i.succ) ω).toReal) *
      (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))))

theorem measurable_multiZero' (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (b : ℝ) {ψ : (Fin (m + 2) → Plane) → ℝ}
    (hψ : Measurable ψ) : Measurable (multiZero' η d v ξ t b ψ) := by
  have hΦ : Measurable fun x : Fin (m + 2) → Plane =>
      heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1))) := by
    have hh : Measurable (heatKernel b) := by unfold heatKernel; fun_prop
    exact ((hh.comp (measurable_pi_apply 0)).mul hψ).mul (hh.comp (measurable_pi_apply _))
  have hF : Measurable (fun p : Ω × (Fin (m + 2) → Plane) =>
      (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (p.2 i.castSucc) (p.2 i.succ) p.1).toReal) *
        (heatKernel b (p.2 0) * ψ p.2 * heatKernel b (p.2 (Fin.last (m + 1))))) := by
    refine Measurable.mul (Finset.measurable_prod (f := fun (i : Fin (m + 1))
      (p : Ω × (Fin (m + 2) → Plane)) => (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (p.2 i.castSucc) (p.2 i.succ) p.1).toReal) _ fun i _ => ?_)
      (hΦ.comp measurable_snd)
    exact ((measurable_tk' η hξ hd hv (hmono (Fin.castSucc_lt_succ (i := i)))).comp
      (f := fun p : Ω × (Fin (m + 2) → Plane) => ((p.2 i.castSucc, p.2 i.succ), p.1))
      ((((measurable_pi_apply _).comp measurable_snd).prodMk
        ((measurable_pi_apply _).comp measurable_snd)).prodMk measurable_fst)).ennreal_toReal
  exact (hF.stronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun ω x => (∏ i : Fin (m + 1), (transitionKernel η d v ξ (Icc (t i.castSucc) (t i.succ))
        (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ) ω).toReal) *
        (heatKernel b (x 0) * ψ x * heatKernel b (x (Fin.last (m + 1)))))).measurable

/-- **The bridge, almost surely**: the gap integral of the mollified flow is Corollary 3.5's
`𝒵^ς(p_b ⊗ ψ ⊗ p_b)`. -/
theorem ae_gapIntegral_eq' (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς)
    (hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, gapIntegral (kernelFlow η d v ξ) b ς t ψ ω = multiGap' η d v ξ t b ς ψ ω := by
  set I := gapIntervals ς t hgap hς with hI
  have hdis := disjoint_gapIntervals ς t hgap hς hmono
  have hlf : ∀ᵐ ω ∂P, ∀ i, IsLocallyFiniteMeasure (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω) :=
    ae_all_iff.2 fun i => LimitPointsProof.ae_locallyFinite hd hv hξ.toIsWhiteNoise (I i).2
  have hchm := measurable_chainWeight m b b ς 0 0
  have hfin : ∀ᵐ ω ∂P, ∫⁻ z, chainWeight m b b ς 0 0 z
      ∂(piecesMeasure (kernelFlow η d v ξ) I ω) < ⊤ :=
    ae_lt_top' (aemeasurable_lintegral_piecesMeasure_kernelFlow η hξ hd hv hchm)
      (by rw [lintegral_piecesMeasure_kernelFlow η hξ hd hv hdis hchm,
            lintegral_chainWeight m _ (fun i => sub_pos.2 (I i).2) hb hb hς]
          exact ENNReal.ofReal_ne_top)
  filter_upwards [hlf, hfin] with ω hω hωf
  set k : Fin (m + 1) → Plane × Plane → ℝ≥0∞ := fun i z =>
    transitionKernel η d v ξ (Icc (I i).1.1 (I i).1.2) (I i).1.1 (I i).1.2 z.1 z.2 ω with hk_def
  have hk : ∀ i, Measurable (k i) := fun i =>
    (measurable_tk' η hξ.toIsWhiteNoise hd hv (I i).2).comp
      (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)
  have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity (k i)) := fun i => by
    have := hω i
    exact (inferInstance : SigmaFinite (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω))
  have hpm : piecesMeasure (kernelFlow η d v ξ) I ω =
      Measure.pi fun i => (volume : Measure (Plane × Plane)).withDensity (k i) := rfl
  rw [hpm] at hωf
  rw [gapIntegral_eq, gapPieces_eq ς t hgap hς, hpm, integral_gapIntegrand_eq hb hς hk ψ hωf.ne]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold multiIntegrand
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    simp [k, I, gapIntervals]
  · have hv0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [k, I, gapIntervals, hi, hv0]

/-- The bound of (e.N.junction) for one gap, with `K = C m e^{CT}` and `‖ψ‖_∞ ≤ M`:
`K² ‖p_b‖²_{L²} ‖p_b‖²_{L²} M² / (1 + log(2/ς))`. -/
@[expose] public noncomputable def junctionBound (C b : ℝ) (m : ℕ) (T ς M : ℝ) : ℝ :=
  (C * m * Real.exp (C * T)) ^ 2 / (1 + Real.log (2 / ς)) * (∫ x, heatKernel b x ^ 2) *
    (∫ x, heatKernel b x ^ 2) * M ^ 2

/-- A copy of the private `CM1.window_refCutoff`: the equation in units of `R_*` with `v ≤ 1`
lies in the window `𝔉(1)`. -/
theorem window_refCutoff' {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- The active set only enters through its intersection with `[s, t]`. -/
theorem transitionKernel_of_subset {I : Set ℝ} {s t : ℝ} (hsub : Icc s t ⊆ I) (x y : Plane)
    (ω : Ω) : transitionKernel η d v ξ I s t x y ω = transitionKernel η d v ξ (Icc s t) s t x y ω := by
  unfold transitionKernel
  rw [inter_eq_right.2 hsub, inter_self]

theorem ofReal_prod_toReal_mul {ι : Type*} [Fintype ι] (K : ι → ℝ≥0∞) {a : ℝ≥0∞}
    (h : (∏ i, K i) * a ≠ ⊤) : ENNReal.ofReal (∏ i, (K i).toReal) * a = (∏ i, K i) * a := by
  rw [← ENNReal.toReal_prod]
  by_cases hK : (∏ i, K i) = ⊤
  · have ha : a = 0 := by
      by_contra ha
      exact h (by rw [hK, ENNReal.top_mul ha])
    rw [ha, mul_zero, mul_zero]
  · rw [ENNReal.ofReal_toReal hK]

/-- **(e.N), almost surely**, for `0 ≤ ψ` bounded continuous: `N^0(ψ) = K^1_{0,T}(0,0) ∫ ψ d𝐏^v_T`,
with `N^0(ψ) = 𝒵_{t_0,…,t_{m+1}}(p_1 ⊗ ψ ⊗ p_1)` as in Corollary 3.5. -/
public theorem ae_multiZero_eq_polymer (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {t : Fin (m + 2) → ℝ} (hmono : StrictMono t)
    (ht0 : t 0 = 1) (htl : t (Fin.last (m + 1)) = T - 1) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ)
    (hψ : 0 ≤ ψ) :
    ∀ᵐ ω ∂P, multiZero' η (refCutoff v) v ξ t 1 ψ ω =
      heatKernel T 0 * (twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω).toReal *
        ∫ X, ψ (fun i => evalPath h X (t i)) ∂(mollifiedPolymer η v ξ T ω : Measure _) := by
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hψ' : ∀ x, (0 : ℝ) ≤ ψ x := fun x => hψ x
  have hG : Measurable fun x : Fin (m + 2) → Plane => ENNReal.ofReal (ψ x) :=
    ENNReal.measurable_ofReal.comp ψ.continuous.measurable
  filter_upwards [lintegral_polymer_eq η hv hξ hT h hmono ht0 htl hG,
    mollifiedPolymer_coe_ae η hv hξ (T := T) (by linarith)] with ω h1 h2
  obtain ⟨hfin, -, -⟩ := h2
  set μ := (mollifiedPolymer η v ξ T ω : Measure (PathOn 1 (T - 1)))
  have hψX : Measurable fun X : PathOn 1 (T - 1) => ψ (fun i => evalPath h X (t i)) :=
    ψ.continuous.measurable.comp (continuous_pi fun i => continuous_eval_const _).measurable
  have hint : ∫ X, ψ (fun i => evalPath h X (t i)) ∂μ =
      (∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => hψ' _)
      hψX.aestronglyMeasurable
  have hbound : ∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖ψ‖)) ?_
    calc ∫⁻ X, ENNReal.ofReal (ψ (fun i => evalPath h X (t i))) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ‖ψ‖ ∂μ := lintegral_mono fun X =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _))
      _ = ENNReal.ofReal ‖ψ‖ := by simp [μ]
  -- The integrand of `N^0` in `[0, ∞]`.
  set Q : (Fin (m + 2) → Plane) → ℝ≥0∞ := fun x => heatOne (x 0) * heatOne (x (Fin.last (m + 1))) *
    ((∏ j : Fin (m + 1), transitionKernel η (refCutoff v) v ξ (Icc 1 (T - 1))
      (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) * ENNReal.ofReal (ψ x)) with hQ
  have hQfin : ∫⁻ x, Q x ≠ ⊤ := by
    rw [← h1]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbound
  have hprod : Measurable fun x : Fin (m + 2) → Plane => ∏ j : Fin (m + 1),
      transitionKernel η (refCutoff v) v ξ (Icc 1 (T - 1)) (t j.castSucc) (t j.succ)
        (x j.castSucc) (x j.succ) ω := by
    refine Finset.measurable_prod _ fun j _ => ?_
    have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc 1 (T - 1) :=
      Icc_subset_Icc (mem_Icc_of_times hmono ht0 htl _).1 (mem_Icc_of_times hmono ht0 htl _).2
    simp_rw [transitionKernel_of_subset η hsub]
    exact (measurable_tk' η hξ hd hv.le (hmono (Fin.castSucc_lt_succ (i := j)))).comp
      (f := fun x : Fin (m + 2) → Plane => ((x j.castSucc, x j.succ), ω))
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk measurable_const)
  have hQm : Measurable Q :=
    ((measurable_heatOne.comp (measurable_pi_apply (0 : Fin (m + 2)))).mul
      (measurable_heatOne.comp (measurable_pi_apply (Fin.last (m + 1))))).mul (hprod.mul hG)
  have hreal : ∀ᵐ x, ENNReal.ofReal ((∏ i : Fin (m + 1), (transitionKernel η (refCutoff v) v ξ
      (Icc (t i.castSucc) (t i.succ)) (t i.castSucc) (t i.succ) (x i.castSucc) (x i.succ)
        ω).toReal) * (heatKernel 1 (x 0) * ψ x * heatKernel 1 (x (Fin.last (m + 1))))) = Q x := by
    filter_upwards [ae_lt_top hQm hQfin] with x hx
    have hsub : ∀ j : Fin (m + 1), Icc (t j.castSucc) (t j.succ) ⊆ Icc 1 (T - 1) := fun j =>
      Icc_subset_Icc (mem_Icc_of_times hmono ht0 htl _).1 (mem_Icc_of_times hmono ht0 htl _).2
    simp only [hQ, transitionKernel_of_subset η (hsub _)] at hx ⊢
    have h0 := Foundations.HeightHeat.kernel_pos one_pos (x 0)
    have hl := Foundations.HeightHeat.kernel_pos one_pos (x (Fin.last (m + 1)))
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (mul_nonneg h0.le (hψ' x)), ENNReal.ofReal_mul h0.le]
    have hne : (∏ j : Fin (m + 1), transitionKernel η (refCutoff v) v ξ
        (Icc (t j.castSucc) (t j.succ)) (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) *
          (heatOne (x 0) * ENNReal.ofReal (ψ x) * heatOne (x (Fin.last (m + 1)))) ≠ ⊤ := by
      refine ne_of_eq_of_ne ?_ hx.ne
      simp only [heatOne]
      ring
    have := ofReal_prod_toReal_mul _ hne
    simp only [heatOne] at this
    rw [this]
    simp only [heatOne]
    ring
  have hmz : multiZero' η (refCutoff v) v ξ t 1 ψ ω = (∫⁻ x, Q x).toReal := by
    rw [multiZero', integral_eq_lintegral_of_nonneg_ae, lintegral_congr_ae hreal]
    · exact Eventually.of_forall fun x => mul_nonneg
        (Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg)
        (mul_nonneg (mul_nonneg (Foundations.HeightHeat.kernel_pos one_pos _).le (hψ' x))
          (Foundations.HeightHeat.kernel_pos one_pos _).le)
    · refine AEStronglyMeasurable.mul ?_ (by
        unfold heatKernel; exact (Continuous.mul (by fun_prop) ψ.continuous |>.mul
          (by fun_prop)).aestronglyMeasurable)
      refine (Finset.measurable_prod _ fun j _ => ?_).aestronglyMeasurable
      exact ((measurable_tk' η hξ hd hv.le (hmono (Fin.castSucc_lt_succ (i := j)))).comp
        (f := fun x : Fin (m + 2) → Plane => ((x j.castSucc, x j.succ), ω))
        (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk
          measurable_const)).ennreal_toReal
  rw [hmz, ← h1, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Foundations.HeightHeat.kernel_pos (by linarith) _).le, hint]

/-- **(e.N.junction) for the polymer of the mollified equation**: there is `C > 0` (depending on
`η`) such that for `0 < v ≤ 1`, times `1 = t_0 < … < t_{m+1} = T - 1` with `m ≥ 1` and gaps at
least `Δ₀`, `0 < ς ≤ min(2Δ₀/3, 2)` and bounded continuous `ψ ≥ 0`,
`E[(K^1_{0,T}(0,0) ∫ ψ d𝐏^v_T - N^ς(ψ))²] ≤ (C m e^{C(T-2)})² ‖p_1‖⁴_{L²} ‖ψ‖²/(1 + log(2/ς))`. -/
public theorem lintegral_sq_polymer_sub_le : ∃ C : ℝ, 0 < C ∧
    ∀ (v : ℝ), 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (T : ℝ), 2 < T → ∀ (h : (1 : ℝ) ≤ T - 1) (m : ℕ), 1 ≤ m →
    ∀ (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = 1 → t (Fin.last (m + 1)) = T - 1 →
    ∀ (Δ₀ : ℝ), 0 < Δ₀ → (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
    ∀ ς : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 →
    ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ, 0 ≤ ψ →
      ∫⁻ ω, ENNReal.ofReal ((heatKernel T 0 * (twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω).toReal *
          ∫ X, ψ (fun i => evalPath h X (t i)) ∂(mollifiedPolymer η v ξ T ω : Measure _) -
          gapIntegral (kernelFlow η (refCutoff v) v ξ) 1 ς t ψ ω) ^ 2) ∂P ≤
        ENNReal.ofReal (junctionBound C 1 m (T - 2) ς ‖ψ‖) := by
  obtain ⟨C, hC, hcor⟩ := multi_partPlane η 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro v hv hv1 Ω _ P _ ξ hξ T hT h m hm t hmono ht0 htl Δ₀ hΔ hgapΔ ς hς hς1 hς2 ψ hψ
  have hW := window_refCutoff' hv hv1
  have hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc := fun i => by
    linarith [hgapΔ i]
  have hψb : ∀ x, |ψ x| ≤ ‖ψ‖ := fun x => by
    rw [← Real.norm_eq_abs]
    exact ψ.norm_coe_le_norm x
  have h1 := hcor (refCutoff v) v hW Ω P ξ hξ (m + 1) (by omega) t Δ₀ ς hΔ hgapΔ hς hς1 hς2
    (heatKernel 1) (heatKernel 1) ψ ‖ψ‖ (memLp_heatKernel one_pos) (memLp_heatKernel one_pos)
    ψ.continuous.measurable hψb
  have hA := ae_multiZero_eq_polymer η hv hξ.toIsWhiteNoise hT h hmono ht0 htl ψ hψ
  have hB := ae_gapIntegral_eq' η hξ hW.d_pos hW.v_pos.le hmono one_pos hς hgap ψ
  rw [lintegral_congr_ae (hA.mp (hB.mono fun ω hb ha => by rw [← ha, hb]))]
  refine h1.trans (le_of_eq ?_)
  congr 1
  simp only [junctionBound, htl, ht0]
  push_cast
  ring_nf

end KPZ.SHF.TheoremEProof
