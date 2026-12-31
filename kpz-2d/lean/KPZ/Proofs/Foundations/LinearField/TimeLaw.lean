module

public import KPZ.Proofs.Foundations.LinearField.Covariance
import KPZ.Proofs.Foundations.LinearField.GramLaw
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2

/-! The Fourier process laws under preservation of absolute time lags. -/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ} [IsProbabilityMeasure P]

private theorem mode_inner_products (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (m n : Fin 2 → ℤ) (t r : ℝ) :
    let T (b c : Bool) := ⟪modeTest η d hl hlt hN m t b, modeTest η d hl hlt hN n r c⟫_ℝ
    let Z := modeNoise η d hl hlt hN ξ m t
    let W := modeNoise η d hl hlt hN ξ n r
    ((∫ ω, Z ω * W ω ∂P).re = T true true - T false false) ∧
    ((∫ ω, Z ω * W ω ∂P).im = T true false + T false true) ∧
    ((∫ ω, Z ω * star (W ω) ∂P).re = T true true + T false false) ∧
    ((∫ ω, Z ω * star (W ω) ∂P).im = -T true false + T false true) := by
  dsimp only
  let Z := modeNoise η d hl hlt hN ξ m t
  let W := modeNoise η d hl hlt hN ξ n r
  let X (b : Bool) := ξ (modeTest η d hl hlt hN m t b)
  let Y (b : Bool) := ξ (modeTest η d hl hlt hN n r b)
  have hI (b c : Bool) : Integrable (fun ω => X b ω * Y c ω) P :=
    (Noise.memLp_eval hξ _).integrable_mul (Noise.memLp_eval hξ _)
  have hE (b c : Bool) := hξ.integral_mul (modeTest η d hl hlt hN m t b) (modeTest η d hl hlt hN n r c)
  have hZ := memLp_modeNoise hξ η d hl hlt hN (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) m t
  have hW := memLp_modeNoise hξ η d hl hlt hN (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) n r
  have hWs : MemLp (fun ω => star (W ω)) 2 P := by
    refine hW.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => le_of_eq (norm_star _)
  have hZW : Integrable (fun ω => Z ω * W ω) P := hZ.integrable_mul hW
  have hZWs : Integrable (fun ω => Z ω * star (W ω)) P := hZ.integrable_mul hWs
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Complex.reCLM (∫ ω, Z ω * W ω ∂P) = _
    rw [← Complex.reCLM.integral_comp_comm hZW]
    simp only [Complex.reCLM_apply, Complex.mul_re]
    change (∫ ω, X true ω * Y true ω - X false ω * Y false ω ∂P) = _
    rw [integral_sub (hI true true) (hI false false), hE, hE]
  · change Complex.imCLM (∫ ω, Z ω * W ω ∂P) = _
    rw [← Complex.imCLM.integral_comp_comm hZW]
    simp only [Complex.imCLM_apply, Complex.mul_im]
    change (∫ ω, X true ω * Y false ω + X false ω * Y true ω ∂P) = _
    rw [integral_add (hI true false) (hI false true), hE, hE]
  · change Complex.reCLM (∫ ω, Z ω * star (W ω) ∂P) = _
    rw [← Complex.reCLM.integral_comp_comm hZWs]
    have he (ω : Ω) : Complex.reCLM (Z ω * star (W ω)) =
        X true ω * Y true ω + X false ω * Y false ω := by
      rw [Complex.reCLM_apply, Complex.mul_re]
      change X true ω * Y true ω - X false ω * (-Y false ω) = _
      ring
    simp_rw [he]
    rw [integral_add (hI true true) (hI false false), hE, hE]
  · change Complex.imCLM (∫ ω, Z ω * star (W ω) ∂P) = _
    rw [← Complex.imCLM.integral_comp_comm hZWs]
    have he (ω : Ω) : Complex.imCLM (Z ω * star (W ω)) =
        -(X true ω * Y false ω) + X false ω * Y true ω := by
      rw [Complex.imCLM_apply, Complex.mul_im]
      change X true ω * (-Y false ω) + X false ω * Y true ω = _
      ring
    simp_rw [he]
    have hi : Integrable (fun ω => -(X true ω * Y false ω)) P := (hI true false).neg
    rw [integral_add hi (hI false true), integral_neg, hE, hE]

private theorem modeTest_inner_time_eq (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (m n : Fin 2 → ℤ)
    {t r t' r' : ℝ} (ht : |t-r| = |t'-r'|) (b c : Bool) :
    ⟪modeTest η d hl hlt hN m t b, modeTest η d hl hlt hN n r c⟫_ℝ =
      ⟪modeTest η d hl hlt hN m t' b, modeTest η d hl hlt hN n r' c⟫_ℝ := by
  let Z (m : Fin 2 → ℤ) (t : ℝ) := modeNoise η d hl hlt hN ξ m t
  have he (n : Fin 2 → ℤ) :
      (∫ ω, Z m t ω * Z n r ω ∂P) = ∫ ω, Z m t' ω * Z n r' ω ∂P := by
    dsimp only [Z]
    rw [modeNoise_covariance hξ, modeNoise_covariance hξ, ht]
  have hc : (∫ ω, Z m t ω * star (Z n r ω) ∂P) =
      ∫ ω, Z m t' ω * star (Z n r' ω) ∂P := by
    have H (t r : ℝ) : (∫ ω, Z m t ω * star (Z n r ω) ∂P) =
        ∫ ω, Z m t ω * Z (-n) r ω ∂P := by
      apply integral_congr_ae
      filter_upwards [modeNoise_neg_ae hξ η d hl hlt hN r n] with ω hω
      exact congrArg (Z m t ω * ·) hω.symm
    rw [H t r, H t' r', he]
  obtain ⟨hrr, hii, hcr, hci⟩ := mode_inner_products hξ η d hl hlt hN m n t r
  obtain ⟨hrr', hii', hcr', hci'⟩ := mode_inner_products hξ η d hl hlt hN m n t' r'
  have e₁ := congrArg Complex.re (he n)
  have e₂ := congrArg Complex.im (he n)
  have e₃ := congrArg Complex.re hc
  have e₄ := congrArg Complex.im hc
  change _ at e₁ e₂ e₃ e₄
  rw [hrr, hrr'] at e₁
  rw [hii, hii'] at e₂
  rw [hcr, hcr'] at e₃
  rw [hci, hci'] at e₄
  cases b <;> cases c <;> linarith only [e₁, e₂, e₃, e₄]

/-- Relabeling time while preserving each lag preserves the joint mode law. -/
public theorem mode_law_time_eq (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) {ι : Type} (m : ι → (Fin 2 → ℤ))
    (b : ι → Bool) (t r : ι → ℝ) (ht : ∀ i j, |t i - t j| = |r i - r j|) :
    P.map (fun ω i => ξ (modeTest η d hl hlt hN (m i) (t i) (b i)) ω) =
      P.map (fun ω i => ξ (modeTest η d hl hlt hN (m i) (r i) (b i)) ω) :=
  map_tests_eq_of_gram hξ _ _ fun i j =>
    modeTest_inner_time_eq hξ η d hl hlt hN (m i) (m j) (ht i j) (b i) (b j)

/-- In particular, the complex mode marginal does not depend on time. -/
public theorem modeNoise_law_eq (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (m : Fin 2 → ℤ) (t r : ℝ) :
    P.map (modeNoise η d hl hlt hN ξ m t) = P.map (modeNoise η d hl hlt hN ξ m r) := by
  let f (z : Bool → ℝ) : ℂ := ⟨z true, z false⟩
  have hf : Measurable f := by
    change Measurable (Complex.equivRealProdCLM.symm ∘ fun z : Bool → ℝ => (z true, z false))
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((measurable_pi_apply true).prodMk (measurable_pi_apply false))
  have hm := mode_law_time_eq hξ η d hl hlt hN (fun _ : Bool => m) id (fun _ => t) (fun _ => r)
    (fun _ _ => by simp)
  have he := congrArg (Measure.map f) hm
  rw [Measure.map_map hf (Measurable.of_eval (fun _ => Noise.measurable_eval hξ _)),
    Measure.map_map hf (Measurable.of_eval (fun _ => Noise.measurable_eval hξ _))] at he
  exact he

private noncomputable def evaluate (h : Height) (n : ℕ) : ℝ := h (denseSeq Plane n)

private theorem measurableEmbedding_evaluate : MeasurableEmbedding evaluate :=
  (Measurable.of_eval fun n => ContinuousMap.measurable_eval (denseSeq Plane n)).measurableEmbedding
    (fun h g hEq => ContinuousMap.ext fun y => congrFun
      (h.continuous.ext_on (denseRange_denseSeq Plane) g.continuous
        (by rintro _ ⟨i, rfl⟩; exact congrFun hEq i)) y)

/-- The pair of heights is reversible, by the law of the two arrays of mode tests. -/
public theorem height_pair_swap (hξ : IsWhiteNoise l ξ P) (η : Mollifier)
    {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t r : ℝ) :
    P.map (fun ω => (stationaryHeatHeight η d N ξ t ω, stationaryHeatHeight η d N ξ r ω)) =
      P.map (fun ω => (stationaryHeatHeight η d N ξ r ω, stationaryHeatHeight η d N ξ t ω)) := by
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let L : ℝ → Ω → Height := stationaryHeatHeight η d N ξ
  let TT (s u : ℝ) (i : Bool × (Fin 2 → ℤ) × Bool) := if i.1 then s else u
  let Q (s u : ℝ) (ω : Ω) (i : Bool × (Fin 2 → ℤ) × Bool) :=
    ξ (modeTest η d hl₀ hlt hN i.2.1 (TT s u i) i.2.2) ω
  have hQ : P.map (Q t r) = P.map (Q r t) := by
    refine mode_law_time_eq hξ η d hl₀ hlt hN
      (fun i : Bool × (Fin 2 → ℤ) × Bool => i.2.1) (fun i => i.2.2) (TT t r) (TT r t) ?_
    intro i j
    cases hi : i.1 <;> cases hj : j.1 <;> simp [TT, hi, hj, abs_sub_comm]
  let project (z : Bool × (Fin 2 → ℤ) × Bool → ℝ) (b : Bool) (x : Plane) :=
    ∑' m, (Complex.mk (z (b,m,true)) (z (b,m,false)) * character (angularFrequency l m) x).re
  let read (z : Bool × (Fin 2 → ℤ) × Bool → ℝ) :=
    (fun n => project z true (denseSeq Plane n), fun n => project z false (denseSeq Plane n))
  have hproject (b : Bool) (x : Plane) : Measurable (fun z => project z b x) := by
    apply Measurable.tsum
    intro m
    have hz : Measurable (fun z : Bool × (Fin 2 → ℤ) × Bool → ℝ =>
        Complex.mk (z (b,m,true)) (z (b,m,false))) := by
      change Measurable (Complex.equivRealProdCLM.symm ∘ fun z : (Bool × (Fin 2 → ℤ) × Bool) → ℝ =>
        (z (b,m,true), z (b,m,false)))
      exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    exact Complex.continuous_re.measurable.comp (hz.mul_const _)
  have hread : Measurable read :=
    (Measurable.of_eval fun n => hproject true (denseSeq Plane n)).prodMk
      (Measurable.of_eval fun n => hproject false (denseSeq Plane n))
  have hm : Measurable (Function.uncurry L) := measurable_stationaryHeatHeight hξ η hd hd₁ hl hlt hN
  have hL (s : ℝ) : Measurable (L s) := by
    change Measurable (Function.uncurry L ∘ fun ω => (s, ω))
    exact hm.comp (measurable_const.prodMk measurable_id)
  have hmem (s u : ℝ) : read ∘ Q s u =ᵐ[P] (Prod.map evaluate evaluate) ∘
      (fun ω => (L s ω, L u ω)) := by
    filter_upwards [height_series_ae hξ η hd hd₁ hl hlt hN s,
      height_series_ae hξ η hd hd₁ hl hlt hN u] with ω hs hu
    exact Prod.ext (funext fun n => (hs (denseSeq Plane n)).symm)
      (funext fun n => (hu (denseSeq Plane n)).symm)
  have hmeas (s u : ℝ) : Measurable (Q s u) :=
    Measurable.of_eval fun i => Noise.measurable_eval hξ _
  have he := congrArg (Measure.map read) hQ
  rw [Measure.map_map hread (hmeas t r), Measure.map_map hread (hmeas r t),
    Measure.map_congr (hmem t r), Measure.map_congr (hmem r t)] at he
  let hEmb := measurableEmbedding_evaluate.prodMap measurableEmbedding_evaluate
  apply hEmb.map_injective
  rw [Measure.map_map hEmb.measurable ((hL t).prodMk (hL r)),
    Measure.map_map hEmb.measurable ((hL r).prodMk (hL t))]
  exact he

end KPZ.Foundations.LinearField
