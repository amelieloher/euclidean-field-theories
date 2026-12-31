module

public import KPZ.Proofs.SHF.Junction.MultiBochner
public import KPZ.Proofs.SHF.Junction.MultiActive
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.SHF.JunctionStarts
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.5 of the SHF paper: `𝒵(Φ)` and `𝒵^ς(Φ)` as tested path measures

`paper-shf/sections/03-junction.tex:226–236`: with the law of ends `β⁻¹ A(x) p_T(y-x) B(y)`
(`multiEnds`) and `Φ(x) = (A(x₀) B(x_m)).toReal ψ(x)`,
`𝒵(Φ) = β 𝐌^{I_0}(ψ(X_{τ₀}, …))` (`multi_Z_eq`) and `𝒵^ς(Φ) = β 𝐌^{I_k}(ψ(X_{τ₀}, …))`
(`multi_Zς_eq`), almost surely, where `I_j = multiActive τ ς j`. For `𝒵^ς` the replaced factors
are `∫ p_ς(x'-x) 𝒵_{τ_i+ς,τ_{i+1}}(x', y) dx' = K^{I_k}_{τ_i,τ_{i+1}}(x, y)` wherever the latter
is finite (`multi_factor_toReal`), which holds for almost every `x` since `β e^{G^{I_k}} < ∞`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : ℝ≥0∞}
  {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) {d v : ℝ}

omit [IsProbabilityMeasure P] in
/-- The kernel is positive. -/
public theorem multi_kernel_ne_zero (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) {s t : ℝ}
    (hst : s < t) (x y : Plane) (ω : Ω) : transitionKernel η d v ξ I s t x y ω ≠ 0 := by
  have hw : Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hm (hI.inter measurableSet_Icc) ((Metric.isBounded_Icc s t).subset inter_subset_right) ω)
  refine mul_ne_zero (ENNReal.ofReal_pos.2
    (Foundations.HeightHeat.kernel_pos (sub_pos.2 hst) _)).ne' ?_
  intro h
  rw [lintegral_eq_zero_iff hw] at h
  obtain ⟨X, hX⟩ := h.exists
  have hX' : ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) = 0 := hX
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hX'

/-- Each factor of a finite product of nonzero terms is finite. -/
private theorem multi_ne_top_of_prod {n : ℕ} {a : Fin n → ℝ≥0∞} (h0 : ∀ i, a i ≠ 0)
    (ht : ∏ i, a i ≠ ⊤) (i : Fin n) : a i ≠ ⊤ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at ht
  have hc : ∏ j ∈ Finset.univ.erase i, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  intro hi
  exact ht (by rw [hi, ENNReal.top_mul hc])

/-- **`𝒵(Φ) = β 𝐌^{I_0}(ψ)`**, almost surely. -/
public theorem multi_Z_eq (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (ς : ℝ)
    {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {φ ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hφ : ∀ x, φ x = (A (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) :
    ∀ᵐ ω ∂P, ∫ x : Fin (k + 2) → Plane, (∏ i : Fin (k + 1),
        (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
          (x i.castSucc) (x i.succ) ω).toReal) * φ x =
      (multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ).toReal *
        ∫ X, ψ (fun i => X (τ i)) ∂pathMeasure η d v ξ (multiActive τ ς 0) (τ 0)
          (τ (Fin.last (k + 1)))
          (Kernel.const Ω ((multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ)⁻¹ •
            multiEnds A B (τ (Fin.last (k + 1)) - τ 0))) ω := by
  filter_upwards [multi_bochner η hξ hd hv hdl (multiActive_measurableSet τ ς 0) τ hτ hA hB
    hβ0 hβt hψ hM] with ω hω
  rw [← hω]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hK : ∏ i : Fin (k + 1), (transitionKernel η d v ξ (multiActive τ ς 0) (τ i.castSucc)
      (τ i.succ) (x i.castSucc) (x i.succ) ω).toReal =
      ∏ i : Fin (k + 1), (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ))
        (τ i.castSucc) (τ i.succ) (x i.castSucc) (x i.succ) ω).toReal :=
    Finset.prod_congr rfl fun i _ => congrArg ENNReal.toReal
      (multi_kernel_congr η (multiActive_zero_inter hτ.monotone ς i) _ _ ω)
  simp only [hφ, ENNReal.toReal_mul, ENNReal.toReal_prod]
  rw [hK]
  ring

/-- **`𝒵^ς(Φ) = β 𝐌^{I_k}(ψ)`**, almost surely. -/
public theorem multi_Zς_eq (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) {ς : ℝ}
    (hς : 0 < ς) (hgap : ∀ i : Fin (k + 1), τ i.castSucc + ς < τ i.succ)
    {A B : Plane → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (hβ0 : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0)
    (hβt : multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤)
    {φ ψ : (Fin (k + 2) → Plane) → ℝ} (hψ : Measurable ψ) {M : ℝ} (hM : ∀ x, |ψ x| ≤ M)
    (hφ : ∀ x, φ x = (A (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ x) :
    ∀ᵐ ω ∂P, ∫ x : Fin (k + 2) → Plane, (∏ i : Fin (k + 1), if i.val = 0 then
        (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
          (x i.castSucc) (x i.succ) ω).toReal
      else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
        (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ)) (τ i.castSucc + ς)
          (τ i.succ) x' (x i.succ) ω).toReal) * φ x =
      (multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ).toReal *
        ∫ X, ψ (fun i => X (τ i)) ∂pathMeasure η d v ξ (multiActive τ ς k) (τ 0)
          (τ (Fin.last (k + 1)))
          (Kernel.const Ω ((multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ)⁻¹ •
            multiEnds A B (τ (Fin.last (k + 1)) - τ 0))) ω := by
  set β := multiEnds A B (τ (Fin.last (k + 1)) - τ 0) univ with hβ
  set ω₀ := β⁻¹ • multiEnds A B (τ (Fin.last (k + 1)) - τ 0) with hω₀
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hI := multiActive_measurableSet τ ς k
  have hprob : IsProbabilityMeasure ω₀ := by
    constructor
    rw [hω₀, Measure.smul_apply, smul_eq_mul, ← hβ, ENNReal.inv_mul_cancel hβ0 hβt]
  filter_upwards [multi_bochner η hξ hd hv hdl hI τ hτ hA hB hβ0 hβt hψ hM,
    multi_lintegral_mass η hξ hd hv hl hI τ hτ hA hB hβ0 hβt,
    junction_mass_const_ne_top hξ η hd hv hdl hI (τ 0) (τ (Fin.last (k + 1))) ω₀]
    with ω hω h₃ h₄
  rw [← hω]
  have hQ : Measurable fun x : Fin (k + 2) → Plane => A (x 0) * B (x (Fin.last (k + 1))) *
      ∏ j : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς k) (τ j.castSucc) (τ j.succ)
        (x j.castSucc) (x j.succ) ω :=
    ((multi_measurable_ends (k := k) hA hB).mul
      (multi_measurable_prodKernel η hd hv hl hm hI τ ω) : _)
  have hQf : (∫⁻ x : Fin (k + 2) → Plane, A (x 0) * B (x (Fin.last (k + 1))) *
      ∏ j : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς k) (τ j.castSucc) (τ j.succ)
        (x j.castSucc) (x j.succ) ω) ≠ ⊤ := by
    rw [h₃]
    exact ENNReal.mul_ne_top hβt h₄
  refine integral_congr_ae ?_
  filter_upwards [ae_lt_top hQ hQf] with x hx
  by_cases h0 : A (x 0) * B (x (Fin.last (k + 1))) = 0
  · simp only [hφ, h0, ENNReal.toReal_zero, zero_mul, mul_zero]
  have hK : ∀ i : Fin (k + 1), transitionKernel η d v ξ (multiActive τ ς k) (τ i.castSucc)
      (τ i.succ) (x i.castSucc) (x i.succ) ω ≠ ⊤ := by
    refine multi_ne_top_of_prod (fun i => multi_kernel_ne_zero η hd hv hl hm hI
      (hτ (Fin.castSucc_lt_succ (i := i))) _ _ ω) ?_
    intro ht
    rw [ht, ENNReal.mul_top h0] at hx
    exact lt_irrefl _ hx
  have hG : ∀ i : Fin (k + 1), (if i.val = 0 then
      (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
        (x i.castSucc) (x i.succ) ω).toReal
      else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) *
        (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ)) (τ i.castSucc + ς)
          (τ i.succ) x' (x i.succ) ω).toReal) =
      (transitionKernel η d v ξ (multiActive τ ς k) (τ i.castSucc) (τ i.succ)
        (x i.castSucc) (x i.succ) ω).toReal := by
    intro i
    split_ifs with hi
    · rw [multi_kernel_congr_ae η (ξ := ξ) hd hv hl hI measurableSet_Icc
        (multiActive_last_inter_first hτ ς i hi) (x i.castSucc) (x i.succ) ω]
    · have hsu : τ i.castSucc < τ i.castSucc + ς := by linarith
      have hc := multi_kernel_congr_ae η (ξ := ξ) hd hv hl hI measurableSet_Icc
        (multiActive_last_inter_pos hτ hς i hi) (x i.castSucc) (x i.succ) ω
      have h := multi_factor_toReal η hd hv hl hm hsu (hgap i) (x i.castSucc) (x i.succ) ω
        (hc ▸ hK i)
      rw [add_sub_cancel_left] at h
      rw [hc, h]
  rw [Finset.prod_congr rfl fun i _ => hG i]
  simp only [hφ, ENNReal.toReal_mul, ENNReal.toReal_prod]
  ring

end KPZ.SHF
