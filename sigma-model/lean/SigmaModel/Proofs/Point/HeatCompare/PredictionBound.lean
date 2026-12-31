module

public import SigmaModel.Proofs.Point.HeatCompare.LocalTensor
public import SigmaModel.Proofs.Point.HeatCompare.Geometry
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower

/-! PointHeatComparisons, L7690–L7694 and L7706–L7709: the point-to-mean filter. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.PointHeatCompare

noncomputable section

variable {n l R ell side : ℕ} [NeZero R]
variable {β B r C D : ℝ} {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]

omit [NeZero R] [IsProbabilityMeasure μ] in
private theorem single_prediction {o : Site R R}
    {Pred : pointMiddle (0 : Site 0 0) side →
      Config (square (0 : Site 0 0) side) n → Tensor n l}
    (hp : PointPredictionBound β B 2 (1 / 2) C ell side o μ Pred)
    (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C) (x : pointMiddle (0 : Site 0 0) side) :
    let V := fun q : Config (Site R R) n =>
      complexTensor ((spinAmplitude n l β B)⁻¹ • harmonic l (q (o + toTorus R x) : Amb n) -
        Pred x (fun y => q (o + toTorus R y)))
    eLpNorm (pointDual β r (square o side) V) 2 μ ≤
      ENNReal.ofReal (C * ((ell : ℝ) / r + 1) / B.sqrt) := by
  classical
  let c : pointMiddle (0 : Site 0 0) side → ℝ := fun v => if v = x then 1 else 0
  have h := hp r hr c
  simp only [c, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul,
    apply_ite, abs_one, abs_zero, ite_pow, one_pow, mul_one] at h
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [he] at h
  dsimp only
  simp only [complexTensor, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow]
  have hden : 0 < r * B.sqrt := by positivity
  calc
    _ ≤ C * ((ell : ℝ) / (r * B.sqrt) * 1 + B.sqrt⁻¹ * 1) := by gcongr <;> simp
    _ = _ := by field_simp

omit [NeZero R] in
private theorem harmonic_meas (v : Site R R) :
    Measurable (fun q : Config (Site R R) n => harmonic l (q v : Amb n)) :=
  (measurable_harmonic l).comp (by fun_prop)

omit [NeZero R] in
private theorem mean_rep (A : Finset (Site R R)) (S : ℝ) (i : Fin l → Fin n) :
    (↑(((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) •
      ∑ v ∈ A, harmonicL2 μ l v i) : Config (Site R R) n → ℂ) =ᵐ[μ]
      fun q => ((((A.card : ℝ) * S)⁻¹ * (∑ v ∈ A, harmonic l (q v : Amb n) i) : ℝ) : ℂ) := by
  have h := (A.eventually_all).mpr (fun v _ => (memLp_harmonic μ l v i).coeFn_toLp)
  filter_upwards [h, Lp.coeFn_smul ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ)
      (∑ v ∈ A, harmonicL2 μ l v i), Lp.coeFn_finsetSum A
      (fun v => harmonicL2 μ l v i)] with q hq hs hsum
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at *
  rw [hsum]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun v hv => hq v hv

omit [NeZero R] in
private theorem point_rep (v : Site R R) (S : ℝ) (i : Fin l → Fin n) :
    (↑(((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l v i) : Config (Site R R) n → ℂ) =ᵐ[μ]
      fun q => ((S⁻¹ * harmonic l (q v : Amb n) i : ℝ) : ℂ) := by
  filter_upwards [(memLp_harmonic μ l v i).coeFn_toLp,
    Lp.coeFn_smul ((S⁻¹ : ℝ) : ℂ) (harmonicL2 μ l v i)] with q hq hs
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 1

omit [NeZero R] in
theorem prediction_filter (hn : 0 < n) (hβ : 0 < β) (hr : 0 < r) (hB : 0 < B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hμ : Bg.IsGibbsLaw β μ)
    (o : Site R R) (cell : Finset (Site 0 0))
    (hcell : cell ⊆ pointMiddle (0 : Site 0 0) side)
    (he : Set.InjOn (fun v : Site 0 0 => o + toTorus R v) (cell : Set (Site 0 0)))
    (Pred : pointMiddle (0 : Site 0 0) side →
      Config (square (0 : Site 0 0) side) n → Tensor n l)
    (hPred : ∀ x, Measurable (Pred x) ∧ ∃ K : ℝ, ∀ q, ‖Pred x q‖ ≤ K)
    (hp : PointPredictionBound β B 2 (1 / 2) C ell side o μ Pred)
    (hm : ∀ x : pointMiddle (0 : Site 0 0) side, (x : Site 0 0) ∈ cell →
      eLpNorm (fun q : Config (Site R R) n =>
        (((cell.card : ℝ) * spinAmplitude n l β B)⁻¹ •
          ∑ v ∈ cell, harmonic l (q (o + toTorus R v) : Amb n)) -
          Pred x (fun y => q (o + toTorus R y))) 2 μ ≤ ENNReal.ofReal (D / B.sqrt))
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (hP : Bg.Spectrum.IsFormCalculus (gradGraph μ) P) :
    let A := cell.image (fun v => o + toTorus R v)
    let S := spinAmplitude n l β B
    ∀ v ∈ A, (∑ i, ‖P (fun u => ((1 + pointTime β r * (u : ℝ)).sqrt⁻¹ : ℝ))
      (((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l v i -
        ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, harmonicL2 μ l w i)‖ ^ 2) ≤
      2 * (C * ((ell : ℝ) / r + 1) / B.sqrt) ^ 2 + 2 * (D / B.sqrt) ^ 2 := by
  classical
  dsimp only
  intro v hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  let x : pointMiddle (0 : Site 0 0) side := ⟨z, hcell hz⟩
  let f := fun v : Site 0 0 => o + toTorus R v
  let A := cell.image f
  let S := spinAmplitude n l β B
  let p := fun q : Config (Site R R) n => Pred x (fun y => q (f y))
  let F := fun q : Config (Site R R) n => S⁻¹ • harmonic l (q (f z) : Amb n)
  let H := fun q : Config (Site R R) n => ((cell.card : ℝ) * S)⁻¹ •
    ∑ w ∈ cell, harmonic l (q (f w) : Amb n)
  let V := fun q => complexTensor (F q - p q)
  let W := fun q => complexTensor (H q - p q)
  obtain ⟨hpmeas, K, hK⟩ := hPred x
  have hp' : Measurable p := hpmeas.comp (by fun_prop)
  have hF : Measurable F := by
    exact (harmonic_meas (l := l) (n := n) (f z)).const_smul S⁻¹
  have hH : Measurable H := by
    exact (Finset.measurable_sum _ fun w _ =>
      harmonic_meas (l := l) (n := n) (f w)).const_smul ((cell.card : ℝ) * S)⁻¹
  have hV : Measurable V := complexTensor_measurable.comp (hF.sub hp')
  have hW : Measurable W := complexTensor_measurable.comp (hH.sub hp')
  have hVL : MemLp V 2 μ := MemLp.of_bound hV.aestronglyMeasurable (‖S⁻¹‖ + K) (by
    filter_upwards with q
    rw [complexTensor_norm]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (hK _)
    exact (norm_smul _ _).le.trans (by
      simpa using mul_le_mul_of_nonneg_left (norm_harmonic_le l _) (norm_nonneg S⁻¹)))
  have hWL : MemLp W 2 μ := MemLp.of_bound hW.aestronglyMeasurable
      (‖((cell.card : ℝ) * S)⁻¹‖ * cell.card + K) (by
    filter_upwards with q
    rw [complexTensor_norm]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (hK _)
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum fun w (_ : w ∈ cell) => norm_harmonic_le l (q (f w) : Amb n)))
  have hVa := single_prediction hp hr hB hC x
  have hWb : eLpNorm W 2 μ ≤ ENNReal.ofReal (D / B.sqrt) := by
    rw [eLpNorm_congr_norm_ae hW.aestronglyMeasurable
      (hH.sub hp').aestronglyMeasurable (ae_of_all _ fun q => complexTensor_norm (H q - p q))]
    exact hm x hz
  have ha : 0 ≤ C * ((ell : ℝ) / r + 1) / B.sqrt := by positivity
  have hb : 0 ≤ D / B.sqrt := by positivity
  apply filtered_difference hn hβ hr hμ (square o side) V W hV hW hVL hWL ha hb
    hVa hWb P hP
  intro i
  let a := ((S⁻¹ : ℝ) : ℂ) • harmonicL2 μ l (f z) i
  let b := ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, harmonicL2 μ l w i
  change (↑(a - b) : Config (Site R R) n → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub a b, point_rep (μ := μ) (f z) S i,
    mean_rep (μ := μ) A S i] with q hab haq hbq
  rw [hab]
  simp only [Pi.sub_apply] at *
  change a q = _ at haq
  change b q = _ at hbq
  rw [haq, hbq]
  have hcard : A.card = cell.card := Finset.card_image_of_injOn he
  have hsum : (∑ w ∈ A, harmonic l (q w : Amb n) i) =
      ∑ w ∈ cell, harmonic l (q (f w) : Amb n) i := Finset.sum_image he
  rw [hcard, hsum]
  simp [V, W, F, H, complexTensor, PiLp.smul_apply, Complex.ofReal_sub,
    Complex.ofReal_mul]

end

end SigmaModel.PointHeatCompare

