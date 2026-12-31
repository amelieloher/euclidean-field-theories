module

public import KPZ.Proofs.Sec06.Futures.Conditional
public import KPZ.Proofs.Sec06.Futures.Replacement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Average of the two-factor replacement error under the common initial law
(the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

/-- Average the exact and truncated rows at each common initial height. -/
public theorem futurePair_average_error {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Height} [IsProbabilityMeasure μ]
    {n₀ n₁ n₂ : ℕ} (κ₀ : Kernel Height (Fin n₀ → Plane)) [IsMarkovKernel κ₀]
    (κ₁ : Kernel (Height × Ω) (Fin n₁ → Plane)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel (Height × Ω) (Fin n₂ → Plane)) [IsMarkovKernel κ₂]
    {w₁ w₂ : Height × Ω → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (hi₁ : Integrable w₁ (μ.prod P))
    (hi₂ : Integrable w₂ (μ.prod P))
    (G₁ : ((Fin n₁ → Plane) → ℝ) → Height → ℝ) (G₂ : ((Fin n₂ → Plane) → ℝ) → Height → ℝ)
    (hG₁ : Represented G₁) (hG₂ : Represented G₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂))
    {A E₁ E₂ : Height → ℝ} {B : ℝ} (hB : 0 < B) (hA : AEMeasurable A μ)
    (hE₁ : AEMeasurable E₁ μ) (hE₂ : AEMeasurable E₂ μ)
    {a e₁ e₂ : ℝ≥0∞}
    (ha : (∫⁻ h, ENNReal.ofReal (A h) ^ (2 : ℕ) ∂μ) ≤ a ^ (2 : ℕ))
    (he₁ : (∫⁻ h, ENNReal.ofReal (E₁ h) ^ (2 : ℕ) ∂μ) ≤ e₁ ^ (2 : ℕ))
    (he₂ : (∫⁻ h, ENNReal.ofReal (E₂ h) ^ (2 : ℕ) ∂μ) ≤ e₂ ^ (2 : ℕ))
    (hpos : ∀ᵐ h ∂μ, 0 ≤ A h ∧ 0 < E₂ h ∧ 0 ≤ E₁ h)
    (hmom : ∀ᵐ h ∂μ, (∫ ω, |w₁ (h,ω)| ∂P) ≤ A h ∧ (∫ ω, |w₂ (h,ω)| ∂P) ≤ A h)
    (hgb : ∀ h, ∀ g ∈ unitTests l n₂, |G₂ g h| ≤ B)
    (hd₁ : ∀ᵐ h ∂μ, ∀ g ∈ unitTests l n₁, |conditionalReadout P κ₁ w₁ g h - G₁ g h| ≤ E₁ h)
    (hd₂ : ∀ᵐ h ∂μ, ∀ g ∈ unitTests l n₂, |conditionalReadout P κ₂ w₂ g h - G₂ g h| ≤ E₂ h) :
    let F (h : Height) := ∫ Y₀, conditionalReadout P κ₁ w₁ (fun Y₁ =>
      conditionalReadout P κ₂ w₂ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ₀ h
    let G (h : Height) := ∫ Y₀, G₁ (fun Y₁ => G₂ (fun Y₂ => f (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ₀ h
    Integrable F μ →
    ENNReal.ofReal |(∫ h, F h ∂μ) - ∫ h, G h ∂μ| ≤ a * e₂ + ENNReal.ofReal B * e₁ := by
  intro F G hi
  let R (Y₀ : Fin n₀ → Plane) (Y₁ : Fin n₁ → Plane) (Y₂ : Fin n₂ → Plane) :=
    f (joinBlocks (Y₀,Y₁,Y₂))
  let J (h : Height) (Y₀ : Fin n₀ → Plane) :=
    conditionalReadout P κ₁ w₁ (fun Y₁ => conditionalReadout P κ₂ w₂ (R Y₀ Y₁) h) h
  let K (h : Height) (Y₀ : Fin n₀ → Plane) := G₁ (fun Y₁ => G₂ (R Y₀ Y₁) h) h
  have hR (Y₀ : Fin n₀ → Plane) : Measurable (Function.uncurry (R Y₀)) :=
    hf.1.comp ((measurable_joinBlocks _ _ _).comp (measurable_const.prodMk measurable_id))
  have hRb (Y₀ : Fin n₀ → Plane) (z : (Fin n₁ → Plane) × (Fin n₂ → Plane)) :
      |R Y₀ z.1 z.2| ≤ 1 := hf.2.2 _
  have hGrep : Represented (fun g h => ∫ Y₀,
      G₁ (fun Y₁ => G₂ (fun Y₂ => g (joinBlocks (Y₀,Y₁,Y₂))) h) h ∂κ₀ h) := by
    exact represented_map (represented_prod (Represented.ofKernel κ₀) (represented_prod hG₁ hG₂))
      (measurable_joinBlocks _ _ _)
  obtain ⟨M,hM⟩ := represented_bounded hGrep hf.1 ⟨1,hf.2.2⟩
  have hiG : Integrable G μ :=
    Trial.integrable_bounded (represented_measurable hGrep hf.1 ⟨1,hf.2.2⟩) hM
  rw [← integral_sub hi hiG]
  apply integral_future_replacement_bound μ (hi.sub hiG) hA.ennreal_ofReal
    ((measurable_const (a := ENNReal.ofReal B)).aemeasurable) hE₁.ennreal_ofReal hE₂.ennreal_ofReal
    ha (by simp) he₁ he₂
  filter_upwards [hpos,hmom,hd₁,hd₂,hi₁.prod_right_ae,hi₂.prod_right_ae] with
    h ⟨hAh,hE₂h,hE₁h⟩ ⟨ha₁,ha₂⟩ hd₁h hd₂h hi₁h hi₂h
  have hJ (Y₀ : Fin n₀ → Plane) : |J h Y₀ - K h Y₀| ≤ A h * E₂ h + B * E₁ h := by
    let F₁ (g : (Fin n₁ → Plane) → ℝ) := conditionalReadout P κ₁ w₁ g h
    let F₂ (g : (Fin n₂ → Plane) → ℝ) := conditionalReadout P κ₂ w₂ g h
    change |F₁ (fun Y₁ => F₂ (R Y₀ Y₁)) - G₁ (fun Y₁ => G₂ (R Y₀ Y₁) h) h| ≤ _
    have hu₂ (Y₁ : Fin n₁ → Plane) : R Y₀ Y₁ ∈ unitTests l n₂ :=
      ⟨Measurable.of_uncurry_left (hR Y₀), periodic_joinBlocks_second hf.2.1 _ _,
        fun Y₂ => hRb Y₀ (Y₁,Y₂)⟩
    have hu₁ (Y₁ δ : Fin n₁ → Plane) (hδ : ∀ i, δ i ∈ lattice l) :
        R Y₀ (Y₁+δ) = R Y₀ Y₁ :=
      funext (fun Y₂ => periodic_joinBlocks_first hf.2.1 Y₀ Y₂ δ hδ Y₁)
    have hF₁ (g : (Fin n₁ → Plane) → ℝ) (hg : g ∈ unitTests l n₁) : |F₁ g| ≤ A h :=
      (conditionalReadout_abs P κ₁ hi₁h hg.1 hg.2.2).trans (by simpa only [one_mul] using ha₁)
    have hF₂ (g : (Fin n₂ → Plane) → ℝ) (hg : g ∈ unitTests l n₂) : |F₂ g| ≤ A h :=
      (conditionalReadout_abs P κ₂ hi₂h hg.1 hg.2.2).trans (by simpa only [one_mul] using ha₂)
    refine future_replace_pair F₁ (fun g => G₁ g h) F₂ (fun g => G₂ g h) hB hE₂h
      (fun p q hp hq hpb hqb => conditionalReadout_sub P κ₁ hi₁h hp hq hpb hqb)
      (fun g _ => conditionalReadout_smul P κ₁ w₁ g h _)
      (fun g hg => ?_) hF₁ (hgb h) hd₁h hd₂h (R Y₀) hu₂ hF₂
      (conditionalReadout_slice_measurable P κ₂ hw₂ (hR Y₀) h)
      (represented_slice_measurable hG₂ (hR Y₀) (hRb Y₀) h)
      (fun δ hδ Y₁ => congrArg F₂ (hu₁ Y₁ δ hδ))
      (fun δ hδ Y₁ => congrArg (fun g => G₂ g h) (hu₁ Y₁ δ hδ))
    change conditionalReadout P κ₁ w₁ _ h - _ = _
    rw [conditionalReadout_smul, represented_smul_test hG₁ _ hg.1 hg.2.2, mul_sub]
  have hKrep : Represented (fun g (p : Height × (Fin n₀ → Plane)) =>
      G₁ (fun Y₁ => G₂ (fun Y₂ => g (joinBlocks (p.2,Y₁,Y₂))) p.1) p.1) :=
    represented_map (represented_prod (represented_eval measurable_snd)
      (represented_prod (hG₁.comap measurable_fst) (hG₂.comap measurable_fst)))
      (measurable_joinBlocks _ _ _)
  have hKm : Measurable (K h) :=
    (represented_measurable hKrep hf.1 ⟨1,hf.2.2⟩).comp (measurable_const.prodMk measurable_id)
  have hKi : Integrable (K h) (κ₀ h) := by
    obtain ⟨C,hC⟩ := represented_bounded hKrep hf.1 ⟨1,hf.2.2⟩
    exact Trial.integrable_bounded hKm (fun Y₀ => hC (h,Y₀))
  have hmJ : Measurable (J h) := by
    let H (z : ((Fin n₀ → Plane) × (Fin n₁ → Plane))) :=
      conditionalReadout P κ₂ w₂ (R z.1 z.2) h
    have hm : Measurable H := conditionalReadout_slice_measurable P κ₂ hw₂
      (f := fun z : ((Fin n₀ → Plane) × (Fin n₁ → Plane)) × (Fin n₂ → Plane) => R z.1.1 z.1.2 z.2)
      (hf.1.comp ((measurable_joinBlocks _ _ _).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))) h
    exact conditionalReadout_slice_measurable P κ₁ hw₁ hm h
  have hdiff : Integrable (fun Y₀ => J h Y₀ - K h Y₀) (κ₀ h) :=
    Trial.integrable_bounded (hmJ.sub hKm) hJ
  have hJi : Integrable (J h) (κ₀ h) := by
    have hh := hdiff.add hKi
    have he : (fun Y₀ => J h Y₀ - K h Y₀) + K h = J h :=
      funext fun _ => sub_add_cancel _ _
    rwa [he] at hh
  have hF : |F h - G h| ≤ A h * E₂ h + B * E₁ h := by
    change |(∫ Y₀, J h Y₀ ∂κ₀ h) - ∫ Y₀, K h Y₀ ∂κ₀ h| ≤ _
    rw [← integral_sub hJi hKi, ← Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ := κ₀ h)
      (ae_of_all _ fun Y₀ => (Real.norm_eq_abs _).trans_le (hJ Y₀))
    rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh
  refine (ENNReal.ofReal_le_ofReal hF).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg hAh hE₂h.le) (mul_nonneg hB.le hE₁h),
    ENNReal.ofReal_mul hAh, ENNReal.ofReal_mul hB.le]

end KPZ.Futures
