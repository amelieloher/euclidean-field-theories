module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages in several variables, one variable after the other

Paper `paper/phi44eps.tex`, lines 4186–4193: "We replace the six sums by the values at zero, one after the other." The sums over `ℤ` and the integrals over `ℝ` are integrals for a measure `μ` on `ι`; the weight `W` has
`∫|W| ≤ A` and vanishes outside `K`. If in every single variable the average with the weight `W` gives the value at `o` up to `η`, then the average over `m` variables gives the value at `(o,…,o)` up to `m η A^m`.
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.PointRate

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [SigmaFinite μ] {W : ι → ℝ} {K : Set ι}

omit [MeasurableSpace ι] in
private theorem prod_eq_zero {m : ℕ} (hK : ∀ t ∉ K, W t = 0) {s : Fin m → ι} (hs : ¬ ∀ i, s i ∈ K) : ∏ i, W (s i) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hK _ hi)

theorem integrable_average {m : ℕ} (hW : Integrable W μ) (hK : ∀ t ∉ K, W t = 0) {H : (Fin m → ι) → ℝ} (hH : Measurable H) {M : ℝ}
    (hM : ∀ s, (∀ i, s i ∈ K) → |H s| ≤ M) : Integrable (fun s => (∏ i, W (s i)) * H s) (Measure.pi fun _ : Fin m => μ) := by
  have h1 : Integrable (fun s : Fin m → ι => ∏ i, W (s i)) (Measure.pi fun _ : Fin m => μ) := Integrable.fintype_prod fun _ => hW
  refine (h1.norm.mul_const M).mono' (h1.aestronglyMeasurable.mul hH.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
  rw [norm_mul]
  by_cases hs : ∀ i, s i ∈ K
  · exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)
  · rw [prod_eq_zero hK hs]
    simp

theorem abs_average_sub_le (hW : Integrable W μ) (hK : ∀ t ∉ K, W t = 0) {A : ℝ} (hA1 : 1 ≤ A) (hA : ∫ t, |W t| ∂μ ≤ A) {o : ι} (ho : o ∈ K) {M η : ℝ} (hη : 0 ≤ η) :
    ∀ (m : ℕ) (H : (Fin m → ι) → ℝ), Measurable H → (∀ s, (∀ i, s i ∈ K) → |H s| ≤ M) →
      (∀ s, (∀ i, s i ∈ K) → ∀ i, |∫ t, W t * H (Function.update s i t) ∂μ - H (Function.update s i o)| ≤ η) →
      |∫ s, (∏ i, W (s i)) * H s ∂(Measure.pi fun _ : Fin m => μ) - H fun _ => o| ≤ m * η * A ^ m := by
  intro m
  induction m with
  | zero =>
    intro H _ _ _
    have h : (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac fun _ => o := by
      rw [Measure.pi_of_empty]
      congr 1
      exact Subsingleton.elim _ _
    rw [h, integral_dirac]
    simp
  | succ m ih =>
    intro H hH hM hone
    have hA0 : 0 ≤ A := zero_le_one.trans hA1
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
    have hint := integrable_average hW hK hH hM
    have hcons (p : ι × (Fin m → ι)) : (MeasurableEquiv.piFinSuccAbove (fun _ => ι) 0).symm p = Fin.cons p.1 p.2 := by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.consEquiv]
    have hint' := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint
    have h1 : ∫ s, (∏ i, W (s i)) * H s ∂(Measure.pi fun _ : Fin (m + 1) => μ) = ∫ a, W a * ∫ s, (∏ i, W (s i)) * H (Fin.cons a s) ∂(Measure.pi fun _ : Fin m => μ) ∂μ := by
      rw [← e.integral_comp (MeasurableEquiv.measurableEmbedding _)]
      refine (integral_prod _ hint').trans ?_
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [Function.comp, hcons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hmem {a : ι} (ha : a ∈ K) {s : Fin m → ι} (hs : ∀ i, s i ∈ K) : ∀ i, (Fin.cons a s : Fin (m + 1) → ι) i ∈ K := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hs j
    have hmeas (a : ι) : Measurable fun s : Fin m → ι => H (Fin.cons a s) := by
      refine hH.comp (Measurable.of_eval fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using measurable_pi_apply j
    have h2 (a : ι) (ha : a ∈ K) : |∫ s, (∏ i, W (s i)) * H (Fin.cons a s) ∂(Measure.pi fun _ : Fin m => μ) - H (Fin.cons a fun _ => o)| ≤ m * η * A ^ m := by
      refine ih (fun s => H (Fin.cons a s)) (hmeas a) (fun s hs => hM _ (hmem ha hs)) fun s hs i => ?_
      have := hone (Fin.cons a s) (hmem ha hs) i.succ
      simpa only [← Fin.cons_update] using this
    have hcst (a : ι) : (Fin.cons a fun _ => o : Fin (m + 1) → ι) = Function.update (fun _ => o) 0 a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.update]
    have h3 : |∫ a, W a * H (Fin.cons a fun _ => o) ∂μ - H fun _ => o| ≤ η := by
      have := hone (fun _ => o) (fun _ => ho) 0
      simpa only [hcst, Function.update_eq_self] using this
    have hmc : Measurable fun a : ι => H (Fin.cons a fun _ => o) := by
      refine hH.comp (Measurable.of_eval fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (measurable_id' (α := ι))
      · simp
    have hi1 : Integrable (fun a => W a * ∫ s, (∏ i, W (s i)) * H (Fin.cons a s) ∂(Measure.pi fun _ : Fin m => μ)) μ := by
      refine hint'.integral_prod_left.congr (ae_of_all _ fun a => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [Function.comp, hcons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hi2 : Integrable (fun a => W a * H (Fin.cons a fun _ => o)) μ := by
      refine (hW.norm.mul_const M).mono' (hW.aestronglyMeasurable.mul hmc.aestronglyMeasurable) (ae_of_all _ fun a => ?_)
      rw [norm_mul]
      by_cases ha : a ∈ K
      · exact mul_le_mul_of_nonneg_left (hM _ (hmem ha fun _ => ho)) (norm_nonneg _)
      · simp [hK a ha]
    have h4 : |∫ a, W a * ∫ s, (∏ i, W (s i)) * H (Fin.cons a s) ∂(Measure.pi fun _ : Fin m => μ) ∂μ - ∫ a, W a * H (Fin.cons a fun _ => o) ∂μ| ≤ A * (m * η * A ^ m) := by
      rw [← integral_sub hi1 hi2]
      refine (abs_integral_le_integral_abs).trans ?_
      calc _ ≤ ∫ a, |W a| * (m * η * A ^ m) ∂μ := by
            refine integral_mono (hi1.sub hi2).abs (hW.abs.mul_const _) fun a => ?_
            simp only
            rw [← mul_sub, abs_mul]
            by_cases ha : a ∈ K
            · exact mul_le_mul_of_nonneg_left (h2 a ha) (abs_nonneg _)
            · simp [hK a ha]
        _ = (∫ a, |W a| ∂μ) * (m * η * A ^ m) := integral_mul_const _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
    rw [h1]
    have h5 : η ≤ η * A ^ (m + 1) := le_mul_of_one_le_right hη (one_le_pow₀ hA1)
    calc _ ≤ A * (m * η * A ^ m) + η := (abs_sub_le _ _ _).trans (add_le_add h4 h3)
      _ ≤ A * (m * η * A ^ m) + η * A ^ (m + 1) := by gcongr
      _ = _ := by push_cast; ring

/-- Averages of close functions are close (line 4193, "The weights … add up to at most `C(1+n)`"). -/
private theorem abs_average_sub_average_le (hW : Integrable W μ) (hK : ∀ t ∉ K, W t = 0) {A : ℝ} (hA : ∫ t, |W t| ∂μ ≤ A) {m : ℕ} {H H' : (Fin m → ι) → ℝ}
    (hH : Measurable H) (hH' : Measurable H') {M M' δ : ℝ} (hM : ∀ s, (∀ i, s i ∈ K) → |H s| ≤ M) (hM' : ∀ s, (∀ i, s i ∈ K) → |H' s| ≤ M') (hδ0 : 0 ≤ δ)
    (hδ : ∀ s, (∀ i, s i ∈ K) → |H s - H' s| ≤ δ) :
    |∫ s, (∏ i, W (s i)) * H s ∂(Measure.pi fun _ : Fin m => μ) - ∫ s, (∏ i, W (s i)) * H' s ∂(Measure.pi fun _ : Fin m => μ)| ≤ A ^ m * δ := by
  have i1 := integrable_average hW hK hH hM
  have i2 := integrable_average hW hK hH' hM'
  have i3 : Integrable (fun s : Fin m → ι => ∏ i, |W (s i)|) (Measure.pi fun _ : Fin m => μ) := Integrable.fintype_prod fun _ => hW.abs
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ s, (∏ i, |W (s i)|) * δ ∂(Measure.pi fun _ : Fin m => μ) := by
        refine integral_mono (i1.sub i2).abs (i3.mul_const _) fun s => ?_
        simp only
        rw [← mul_sub, abs_mul, Finset.abs_prod]
        by_cases hs : ∀ i, s i ∈ K
        · exact mul_le_mul_of_nonneg_left (hδ s hs) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        · rw [← Finset.abs_prod, prod_eq_zero hK hs]
          simp
    _ = (∫ t, |W t| ∂μ) ^ m * δ := by
        rw [integral_mul_const, integral_fintype_prod_eq_pow (ι := Fin m) (fun t => |W t|)]
        simp
    _ ≤ _ := by gcongr

/-- The averages over both arguments (lines 4170–4196). -/
theorem abs_double_average_sub_le (hW : Integrable W μ) (hK : ∀ t ∉ K, W t = 0) {A : ℝ} (hA1 : 1 ≤ A) (hA : ∫ t, |W t| ∂μ ≤ A) {o : ι} (ho : o ∈ K) {M η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    {H : (Fin m → ι) → (Fin m → ι) → ℝ} (hH : Measurable (Function.uncurry H)) (hM : ∀ k l, (∀ i, k i ∈ K) → (∀ i, l i ∈ K) → |H k l| ≤ M)
    (h1 : ∀ k l, (∀ i, k i ∈ K) → (∀ i, l i ∈ K) → ∀ i, |∫ t, W t * H k (Function.update l i t) ∂μ - H k (Function.update l i o)| ≤ η)
    (h2 : ∀ k, (∀ i, k i ∈ K) → ∀ i, |∫ t, W t * H (Function.update k i t) (fun _ => o) ∂μ - H (Function.update k i o) fun _ => o| ≤ η) :
    |∫ k, (∏ i, W (k i)) * ∫ l, (∏ i, W (l i)) * H k l ∂(Measure.pi fun _ : Fin m => μ) ∂(Measure.pi fun _ : Fin m => μ) - H (fun _ => o) fun _ => o| ≤
      2 * m * η * A ^ (2 * m) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hinner (k : Fin m → ι) (hk : ∀ i, k i ∈ K) : |∫ l, (∏ i, W (l i)) * H k l ∂(Measure.pi fun _ : Fin m => μ) - H k fun _ => o| ≤ m * η * A ^ m :=
    abs_average_sub_le hW hK hA1 hA ho hη m (H k) (hH.comp measurable_prodMk_left) (fun l hl => hM k l hk hl) fun l hl i => h1 k l hk hl i
  have hW' : Integrable (fun l : Fin m → ι => ∏ i, W (l i)) (Measure.pi fun _ : Fin m => μ) := Integrable.fintype_prod fun _ => hW
  obtain ⟨V, hV, hVW⟩ := hW'.aestronglyMeasurable
  have hmeas : Measurable fun k => ∫ l, V l * H k l ∂(Measure.pi fun _ : Fin m => μ) :=
    (StronglyMeasurable.integral_prod_right (f := fun k l => V l * H k l) ((hV.measurable.comp measurable_snd).mul hH).stronglyMeasurable).measurable
  have e (k : Fin m → ι) : ∫ l, (∏ i, W (l i)) * H k l ∂(Measure.pi fun _ : Fin m => μ) = ∫ l, V l * H k l ∂(Measure.pi fun _ : Fin m => μ) :=
    integral_congr_ae (hVW.mono fun l hl => by simp only [hl])
  simp only [e] at hinner ⊢
  have hM0 (k : Fin m → ι) (hk : ∀ i, k i ∈ K) : |H k fun _ => o| ≤ M := hM k _ hk fun _ => ho
  have hd := abs_average_sub_average_le hW hK hA hmeas (hH.comp (measurable_id.prodMk measurable_const)) (δ := m * η * A ^ m) (M := M + m * η * A ^ m) (M' := M)
    (fun k hk => by
      have h3 := abs_sub_abs_le_abs_sub (∫ l, V l * H k l ∂(Measure.pi fun _ : Fin m => μ)) (H k fun _ => o)
      linarith [hinner k hk, hM0 k hk]) hM0 (by positivity) hinner
  have ho := abs_average_sub_le hW hK hA1 hA ho hη m (fun k => H k fun _ => o) (hH.comp (measurable_id.prodMk measurable_const)) hM0 h2
  refine (abs_sub_le _ _ _).trans ((add_le_add hd ho).trans ?_)
  have h4 : A ^ m ≤ A ^ (2 * m) := pow_le_pow_right₀ hA1 (by omega)
  calc _ = m * η * A ^ (2 * m) + m * η * A ^ m := by ring
    _ ≤ m * η * A ^ (2 * m) + m * η * A ^ (2 * m) := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.PointRate
