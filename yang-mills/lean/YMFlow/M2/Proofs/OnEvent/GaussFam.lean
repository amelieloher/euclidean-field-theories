module

public import YMFlow.M2.Proofs.OnEvent.GaussCmp
public import YMFlow.M2.Proofs.OnEvent.FamB
public import YMFlow.Lib.Haar.Haar02

/-!
# OnEvent: a family with (e.everyfield) under two Gaussian fields (09:322-334)

Two random fields of `ℤ⁴` whose laws near a link `e` are Gaussian with close means and close covariances: the
expectations of all the derivatives at `e` of the terms of the family are close, in the sum over the terms and the
other links.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 ProbabilityTheory Matrix YMFlow.Lib.Haar
open scoped ENNReal

variable {N : ℕ}

/-- The derivative of a function of finitely many links is continuous in the field. -/
theorem cont_dirDeriv {F : Field ℤ (Lie N) → ℝ} {X : Finset (Link ℤ)} (hX : DependsOn F (X : Set (Link ℤ))) {j : ℕ}
    (hF : SmoothSlices j F) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Continuous fun A => dirDeriv F A es Xs := by
  classical
  set S : Finset (Link ℤ) := X ∪ Finset.univ.image es
  have hes : ∀ i, es i ∈ S := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have e : (fun A => dirDeriv F A es Xs) = fun A : Field ℤ (Lie N) =>
      iteratedFDeriv ℝ j (chart F 0 S) (fun f : S => A f.1) fun i => Pi.single (⟨es i, hes i⟩ : S) (Xs i) := by
    funext A
    rw [← dirDeriv_chart hF 0 S (fun f : S => A f.1) (fun i => ⟨es i, hes i⟩) Xs]
    refine sub_eq_zero.1 (dirDeriv_agree hX (fun f hf => ?_) es Xs)
    rw [zero_add, extL_apply, dif_pos (Finset.mem_union_left _ hf)]
  rw [e]
  have h1 : Continuous fun y => iteratedFDeriv ℝ j (chart F 0 S) y :=
    (contDiff_chart hF 0 S).continuous_iteratedFDeriv le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => (S → Lie N)) ℝ _).continuous.comp
    (h1.comp (continuous_pi fun f => continuous_apply f.1))

theorem foc_eq (S : Finset (Link ℤ)) (x : EuclideanSpace ℝ (S × LieIdx N)) :
    fieldOnCoord S x = extL S fun f => ∑ a, x (f, a) • lieBasis N a := by
  funext e
  rw [extL_apply, fieldOnCoord]

variable {ι : Type} [Countable ι] {r : ι → Field ℤ (Lie N) → ℝ} {c C β : ℝ}

/-- The derivatives at `e` of the terms. -/
abbrev DD (r : ι → Field ℤ (Lie N) → ℝ) (e : Link ℤ) {j : ℕ} (Xs : Fin (j + 1) → Lie N)
    (p : ι × (Fin j → Link ℤ)) (A : Field ℤ (Lie N)) : ℝ := dirDeriv (r p.1) A (Fin.cons e p.2) Xs

omit [Countable ι] in
theorem DD_cont (hr : EveryFieldFam c C β r)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) (e : Link ℤ) {j : ℕ} (hj : j < 6)
    (Xs : Fin (j + 1) → Lie N) (p : ι × (Fin j → Link ℤ)) : Continuous (DD r e Xs p) := by
  obtain ⟨X, hX⟩ := hfin p.1
  exact cont_dirDeriv hX (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))) _ _

omit [Countable ι] in
theorem DD_bound (hr : EveryFieldFam c C β r) (hM : 0 ≤ efb c C β 0) (e : Link ℤ) {j : ℕ} (hj : j < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) (p : ι × (Fin j → Link ℤ)) (A : Field ℤ (Lie N)) :
    |DD r e Xs p A| ≤ efb c C β 0 := by
  have h := (ENNReal.le_tsum (f := fun p => ‖DD r e Xs p A‖ₑ) p).trans (tsum_all_le hr A e hj Xs hX)
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hM).1 h

theorem tsum_int_sub_le {κ Ω : Type} [Countable κ] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : κ → Ω → ℝ} (hf : ∀ p, Integrable (f p) μ) (hg : ∀ p, Integrable (g p) μ) {B : ℝ≥0∞}
    (h : ∀ ω, ∑' p, ‖f p ω - g p ω‖ₑ ≤ B) : ∑' p, ‖∫ ω, f p ω ∂μ - ∫ ω, g p ω ∂μ‖ₑ ≤ B :=
  calc _ ≤ ∑' p, ∫⁻ ω, ‖f p ω - g p ω‖ₑ ∂μ := ENNReal.tsum_le_tsum fun p => by
        rw [← integral_sub (hf p) (hg p)]; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ ω, ∑' p, ‖f p ω - g p ω‖ₑ ∂μ :=
        (lintegral_tsum fun p => ((hf p).sub (hg p)).aestronglyMeasurable.enorm).symm
    _ ≤ ∫⁻ _, B ∂μ := lintegral_mono h
    _ = B := by simp

theorem tsum_tri {κ : Type*} {a b d : κ → ℝ} {B B' : ℝ≥0∞} (h : ∑' p, ‖a p - b p‖ₑ ≤ B)
    (h' : ∑' p, ‖b p - d p‖ₑ ≤ B') : ∑' p, ‖a p - d p‖ₑ ≤ B + B' :=
  calc _ ≤ ∑' p, (‖a p - b p‖ₑ + ‖b p - d p‖ₑ) := ENNReal.tsum_le_tsum fun p => by
        refine le_trans (le_of_eq ?_) (enorm_add_le _ _); congr 1; ring
    _ ≤ _ := by rw [ENNReal.tsum_add]; exact add_le_add h h'

/-- A random field whose law near `e` is Gaussian with the mean `m` and the covariance `S`. -/
structure NearGauss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → Field ℤ (Lie N)) (m : Field ℤ (Lie N))
    (T : Finset (Link ℤ)) (S : Matrix (T × LieIdx N) (T × LieIdx N) ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  meas : Measurable A
  psd : S.PosSemidef
  law : μ.map (fun ω => coordOn T (A ω - m)) = multivariateGaussian 0 S

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Field ℤ (Lie N)} {m : Field ℤ (Lie N)}
  {T : Finset (Link ℤ)} {S : Matrix (T × LieIdx N) (T × LieIdx N) ℝ}

/-- The field of a near Gaussian law may be replaced by its part near `e`. -/
theorem NearGauss.cut (hA : NearGauss μ A m T S) (hr : EveryFieldFam c C β r) (hM : 0 ≤ C * β ^ C)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) {e : Link ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hT : ∀ f, (ldist e f : ℝ) < R → f ∈ T) {j : ℕ} (hj : j < 6) (Xs : Fin (j + 1) → Lie N)
    (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p, ‖∫ ω, DD r e Xs p (A ω) ∂μ -
      ∫ x, DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T x) ∂(multivariateGaussian 0 S)‖ₑ ≤
      ENNReal.ofReal (2 * efb c C β R) := by
  have := hA.prob
  have hM0 : 0 ≤ efb c C β 0 := mul_nonneg hM (Real.exp_pos _).le
  have hφ : Measurable fun ω => coordOn T (A ω - m) :=
    (measurable_coordOn T).comp (hA.meas.sub measurable_const)
  have hcon : ∀ p, Continuous fun x : EuclideanSpace ℝ (T × LieIdx N) =>
      DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T x) := fun p =>
    (DD_cont hr hfin e hj Xs p).comp (continuous_const.add (continuous_fieldOnCoord T))
  have hb := DD_bound hr hM0 e hj Xs hX
  have e1 : ∀ p, ∫ x, DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T x) ∂(multivariateGaussian 0 S) =
      ∫ ω, DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T (coordOn T (A ω - m))) ∂μ := fun p => by
    rw [← hA.law, integral_map hφ.aemeasurable (hcon p).aestronglyMeasurable]
  simp only [e1]
  refine tsum_int_sub_le (fun p => Integrable.of_bound
      ((DD_cont hr hfin e hj Xs p).measurable.comp hA.meas).aestronglyMeasurable (efb c C β 0)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb p _))
    (fun p => Integrable.of_bound ((hcon p).measurable.comp hφ).aestronglyMeasurable (efb c C β 0)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb p _)) fun ω => ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine tsum_agree_le hr hfin e hR (fun f hf => ?_) hj Xs hX
  rw [Pi.add_apply, fieldOnCoord_coordOn _ _ (hT f hf), extL_apply, dif_pos (hT f hf), Pi.sub_apply]
  abel

/-- The part near `e` with another covariance. -/
theorem cov_cmp (hr : EveryFieldFam c C β r) (hM : 0 ≤ efb c C β 0)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) (e : Link ℤ) {j : ℕ} (hj : j + 1 < 6)
    (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) (B : Field ℤ (Lie N))
    {S' : Matrix (T × LieIdx N) (T × LieIdx N) ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i k, |S i k - S' i k| ≤ δ) :
    ∑' p, ‖∫ x, DD r e Xs p (B + fieldOnCoord T x) ∂(multivariateGaussian 0 S) -
      ∫ x, DD r e Xs p (B + fieldOnCoord T x) ∂(multivariateGaussian 0 S')‖ₑ ≤
      ENNReal.ofReal (2 * (efb c C β 0 * (Fintype.card (T × LieIdx N) *
        (Real.sqrt ((Fintype.card (T × LieIdx N) + 1) * δ) * gm)))) := by
  refine gauss_cmp (h := fun p x => DD r e Xs p (B + fieldOnCoord T x)) hM
    (fun p => (DD_cont hr hfin e (by omega) Xs p).comp (continuous_const.add (continuous_fieldOnCoord T)))
    (fun p => ⟨_, fun x => DD_bound hr hM e (by omega) Xs hX p _⟩) (fun x y => ?_) hS hS' hδ hd
  have e1 : B + fieldOnCoord T (x + y) = (B + fieldOnCoord T x) + extL T fun f => ∑ a, y (f, a) • lieBasis N a := by
    rw [foc_eq, foc_eq, add_assoc, ← extL_add]
    congr 2
    funext f
    simp [add_smul, Finset.sum_add_distrib]
  rw [e1]
  have h0 : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine (tsum_lip_le hr hM _ T _ h0 (fun f => ?_) e hj Xs hX).trans (le_of_eq ?_)
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, (lieBasis N).norm_eq_one, mul_one]
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun f' => ∑ a, ‖y (f', a)‖)
      (fun f' _ => Finset.sum_nonneg fun a _ => norm_nonneg _) (Finset.mem_univ f)
  · rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    simp only [ofReal_norm]

/-- **Two fields which are Gaussian near `e` with close means and covariances.** -/
theorem near_cmp (hr : EveryFieldFam c C β r) (hM : 0 ≤ C * β ^ C)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) {e : Link ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hT : ∀ f, (ldist e f : ℝ) < R → f ∈ T) {j : ℕ} (hj : j + 1 < 6) (Xs : Fin (j + 1) → Lie N)
    (hX : ∀ i, ‖Xs i‖ ≤ 1) (hA : NearGauss μ A m T S)
    {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} {A' : Ω' → Field ℤ (Lie N)} {m' : Field ℤ (Lie N)}
    {S' : Matrix (T × LieIdx N) (T × LieIdx N) ℝ} (hA' : NearGauss μ' A' m' T S') {δ η : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i k, |S i k - S' i k| ≤ δ) (hη : 0 ≤ η) (hm : ∀ f ∈ T, ‖m f - m' f‖ ≤ η) :
    ∑' p, ‖∫ ω, DD r e Xs p (A ω) ∂μ - ∫ ω, DD r e Xs p (A' ω) ∂μ'‖ₑ ≤
      ENNReal.ofReal (4 * efb c C β R + efb c C β 0 * η + 2 * (efb c C β 0 * (Fintype.card (T × LieIdx N) *
        (Real.sqrt ((Fintype.card (T × LieIdx N) + 1) * δ) * gm)))) := by
  have hM0 : ∀ R, 0 ≤ efb c C β R := fun R => mul_nonneg hM (Real.exp_pos _).le
  have hP : 0 ≤ 2 * (efb c C β 0 * (Fintype.card (T × LieIdx N) *
      (Real.sqrt ((Fintype.card (T × LieIdx N) + 1) * δ) * gm))) := by
    have := gm_nonneg; have := hM0 0; positivity
  have h1 := hA.cut hr hM hfin hR hT (by omega) Xs hX
  have h2 := cov_cmp hr (hM0 0) hfin e hj Xs hX (extL T fun f => m f.1) hA.psd hA'.psd hδ hd
  have h4 := hA'.cut hr hM hfin hR hT (by omega) Xs hX
  simp only [enorm_sub_rev (∫ ω, DD r e Xs _ (A' ω) ∂μ')] at h4
  have h3 : ∑' p, ‖∫ x, DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T x) ∂(multivariateGaussian 0 S') -
      ∫ x, DD r e Xs p (extL T (fun f => m' f.1) + fieldOnCoord T x) ∂(multivariateGaussian 0 S')‖ₑ ≤
      ENNReal.ofReal (efb c C β 0 * η) := by
    have hi : ∀ (m : Field ℤ (Lie N)) (p : ι × (Fin j → Link ℤ)),
        Integrable (fun x => DD r e Xs p (extL T (fun f => m f.1) + fieldOnCoord T x))
        (multivariateGaussian 0 S') := fun m p => Integrable.of_bound
      ((DD_cont hr hfin e (by omega) Xs p).comp
        (continuous_const.add (continuous_fieldOnCoord T))).aestronglyMeasurable (efb c C β 0)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact DD_bound hr (hM0 0) e (by omega) Xs hX p _)
    refine tsum_int_sub_le (hi m) (hi m') fun x => ?_
    have e1 : extL T (fun f => m f.1) + fieldOnCoord T x =
        (extL T (fun f => m' f.1) + fieldOnCoord T x) + extL T fun f => m f.1 - m' f.1 := by
      rw [add_right_comm, ← extL_add]
      congr 2
      funext f
      simp
    rw [e1]
    exact tsum_lip_le hr (hM0 0) _ T _ hη (fun f => hm f.1 f.2) e hj Xs hX
  have h := tsum_tri h1 (tsum_tri h2 (tsum_tri h3 h4))
  refine h.trans (le_of_eq ?_)
  have a1 := hM0 0
  have a2 := hM0 R
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add hP (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end YMFlow.M2.Proofs.OnEvent
