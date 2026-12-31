module

public import YMFlow.M2.Proofs.OnEvent.GaussFam
public import YMFlow.M2.Proofs.OnEvent.PerCmp
public import YMFlow.M2.Proofs.OnEvent.KerT
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the Gaussian expectation near a fine link (09:322-334)

The periodic field `J^Λ B + Z^Λ` and the field `J B' + Z` of `ℤ⁴` are Gaussian near a link with close means and
covariances (`NearGauss`), and the sums of the expectations of the derivatives with the coefficients `Π J^Λ`, `Π J`
over the links but the first are close.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 ProbabilityTheory Matrix YMFlow.Lib.Haar
open scoped ENNReal

/-- The law of chosen coordinates of a Gaussian vector, repetitions allowed. -/
theorem mvG_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (σ : κ → ι) :
    (multivariateGaussian 0 S).map (fun x => WithLp.toLp 2 fun k => x (σ k) : _ → EuclideanSpace ℝ κ) =
      multivariateGaussian 0 (S.submatrix σ σ) := by
  have hm : Measurable (fun x => WithLp.toLp 2 fun k => x (σ k) : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) := by
    fun_prop
  apply Measure.ext_of_charFun
  funext t
  set u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ∑ k, if σ k = i then t k else 0
  have hin : ∀ x : EuclideanSpace ℝ ι, inner ℝ (WithLp.toLp 2 (fun k => x (σ k)) : EuclideanSpace ℝ κ) t =
      inner ℝ x u := fun x => by
    simp only [PiLp.inner_apply, u, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_multivariateGaussian (hS.submatrix σ)]
  simp_rw [hin]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  have hq : u.ofLp ⬝ᵥ S *ᵥ u.ofLp = t.ofLp ⬝ᵥ S.submatrix σ σ *ᵥ t.ofLp := by
    have hl : ∀ f : ι → ℝ, u.ofLp ⬝ᵥ f = ∑ k, t k * f (σ k) := fun f => by
      simp only [dotProduct, u, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by simp
    rw [hl]
    simp only [dotProduct, mulVec, Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := hl fun i => S (σ k) i
    rw [dotProduct_comm] at h2
    simp only [dotProduct] at h2
    rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun k' _ => mul_comm _ _
  rw [hq]
  simp

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The covariance of `Z^Λ` read on links of `ℤ⁴`. -/
def covTor (N : ℕ) (GT : Link (Torus Lf) → Link (Torus Lf) → ℝ) (T : Finset (Link ℤ)) :
    Matrix (T × LieIdx N) (T × LieIdx N) ℝ :=
  (covMatT (N := N) GT).submatrix (fun p => (projLink Lf p.1.1, p.2)) fun p => (projLink Lf p.1.1, p.2)

/-- The periodic field of the torus. -/
theorem near_torus {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hG : (covMatT (N := N) GT).PosSemidef)
    (A : Field (Torus Lf) (Lie N)) (T : Finset (Link ℤ)) :
    NearGauss (multivariateGaussian 0 (covMatT (N := N) GT)) (fun x => periodic Lf (A + fieldOfCoord x))
      (periodic Lf A) T (covTor N GT T) where
  prob := inferInstance
  meas := by
    refine (continuous_pi fun e => ?_).measurable
    exact (continuous_apply (projLink Lf e)).comp (continuous_const.add Lib.Gaussian.continuous_fieldOfCoord)
  psd := hG.submatrix _
  law := by
    rw [covTor, ← mvG_comp hG]
    congr 1
    funext x
    ext ⟨f, a⟩
    simp only [coordOn, Pi.sub_apply, periodic, Pi.add_apply, add_sub_cancel_left, fieldOfCoord]
    rw [inner_sum]
    simp [inner_smul_right, (lieBasis N).inner_eq_ite]

/-- The field of `ℤ⁴`. -/
theorem near_cover {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {G : Kern}
    (hP : IsProbabilityMeasure P) (hZ : IsCentredGaussianField P Z (scalarCov G)) (A : Field ℤ (Lie N))
    (T : Finset (Link ℤ)) : NearGauss P (fun ω => A + Z ω) A T (covMatOn G T) where
  prob := hP
  meas := measurable_const.add hZ.1
  psd := (map_coordOn hZ T).1
  law := by
    simp only [add_sub_cancel_left]
    exact (map_coordOn hZ T).2

theorem prod_sub_le {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ) : ∀ {j : ℕ} (a b : Fin j → ℝ), (∀ i, |a i| ≤ M) →
    (∀ i, |b i| ≤ M) → (∀ i, |a i - b i| ≤ δ) → |∏ i, a i - ∏ i, b i| ≤ j * M ^ j * δ
  | 0, a, b, _, _, _ => by simp
  | j + 1, a, b, ha, hb, hd => by
    have ih := prod_sub_le hM hδ (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) fun i => hd _
    have hp : |∏ i : Fin j, b i.succ| ≤ M ^ j := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hb i.succ).trans (le_of_eq ?_)
      simp
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e : a 0 * ∏ i : Fin j, a i.succ - b 0 * ∏ i : Fin j, b i.succ =
        a 0 * (∏ i : Fin j, a i.succ - ∏ i : Fin j, b i.succ) + (a 0 - b 0) * ∏ i : Fin j, b i.succ := by ring
    rw [e]
    have h1 : M ^ j ≤ M ^ (j + 1) := pow_le_pow_right₀ hM (Nat.le_succ j)
    calc _ ≤ M * (j * M ^ j * δ) + δ * M ^ j := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul (ha 0) ih (abs_nonneg _) (by linarith)
          · rw [abs_mul]; exact mul_le_mul (hd 0) hp (abs_nonneg _) hδ
      _ ≤ _ := by
          push_cast
          have h2 : δ * M ^ j ≤ δ * M ^ (j + 1) := mul_le_mul_of_nonneg_left h1 hδ
          have h3 : M * (j * M ^ j * δ) = j * M ^ (j + 1) * δ := by ring
          rw [h3]; nlinarith

/-- Two sums with close coefficients and close terms. -/
theorem coef_cmp {κ : Type*} {ca cb G₁ G₂ : κ → ℝ} {near : κ → Prop} [DecidablePred near] {M Δ η E₀ E₁ : ℝ}
    (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (ha : ∀ p, |ca p| ≤ M)
    (hb : ∀ p, |cb p| ≤ M) (hab : ∀ p, near p → |ca p - cb p| ≤ Δ)
    (h1 : ∑' p, ‖G₁ p - G₂ p‖ₑ ≤ ENNReal.ofReal η) (h2 : ∑' p, ‖G₂ p‖ₑ ≤ ENNReal.ofReal E₀)
    (h3 : ∑' p, (if near p then 0 else ‖G₂ p‖ₑ) ≤ ENNReal.ofReal E₁) :
    (Summable fun p => ca p * G₁ p) ∧ (Summable fun p => cb p * G₂ p) ∧
      |∑' p, ca p * G₁ p - ∑' p, cb p * G₂ p| ≤ M * η + Δ * E₀ + 2 * M * E₁ := by
  have en : ∀ {x y : ℝ}, |x| ≤ y → ‖x‖ₑ ≤ ENNReal.ofReal y := fun h => by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal h
  have s2 : Summable fun p => cb p * G₂ p := by
    refine (tsum_bound (B := M * E₀) (by positivity) ?_).1
    rw [ENNReal.ofReal_mul hM]
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_mul_left).le.trans (mul_le_mul_right h2 _))
    rw [enorm_mul]
    exact mul_le_mul_left (en (hb p)) _
  have hd : ∑' p, ‖ca p * G₁ p - cb p * G₂ p‖ₑ ≤ ENNReal.ofReal (M * η + Δ * E₀ + 2 * M * E₁) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hΔ, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M)]
    refine le_trans (ENNReal.tsum_le_tsum (g := fun p => ENNReal.ofReal M * ‖G₁ p - G₂ p‖ₑ +
      ENNReal.ofReal Δ * ‖G₂ p‖ₑ + ENNReal.ofReal (2 * M) * (if near p then 0 else ‖G₂ p‖ₑ)) fun p => ?_)
      (le_trans (le_of_eq ?_) (add_le_add (add_le_add (mul_le_mul_right h1 (ENNReal.ofReal M)) (mul_le_mul_right h2 (ENNReal.ofReal Δ)))
        (mul_le_mul_right h3 (ENNReal.ofReal (2 * M)))))
    · rw [show ca p * G₁ p - cb p * G₂ p = ca p * (G₁ p - G₂ p) + (ca p - cb p) * G₂ p by ring, add_assoc]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [enorm_mul]; exact mul_le_mul_left (en (ha p)) _
      · rw [enorm_mul]
        split_ifs with h
        · rw [mul_zero, add_zero]; exact mul_le_mul_left (en (hab p h)) _
        · refine le_trans (mul_le_mul_left (en ?_) _) le_add_self
          have := abs_sub (ca p) (cb p)
          linarith [ha p, hb p]
    · rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  have hh := tsum_bound (by positivity) hd
  have s1 : Summable fun p => ca p * G₁ p := (hh.1.add s2).congr fun p => by ring
  exact ⟨s1, s2, by rw [← s1.tsum_sub s2]; exact hh.2⟩

section

variable {ι : Type} [Countable ι] {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {A : Ω → Field ℤ (Lie N)}

omit [Countable ι] in
theorem int_DD (hr : EveryFieldFam c₀ C₀ β r) (hM : 0 ≤ efb c₀ C₀ β 0)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) [IsProbabilityMeasure μ]
    (hA : Measurable A) (e : Link ℤ) {j : ℕ} (hj : j < 6) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1)
    (p : ι × (Fin j → Link ℤ)) : Integrable (fun ω => DD r e Xs p (A ω)) μ :=
  Integrable.of_bound ((DD_cont hr hfin e hj Xs p).measurable.comp hA).aestronglyMeasurable (efb c₀ C₀ β 0)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact DD_bound hr hM e hj Xs hX p _)

theorem tsum_enorm_int {κ : Type} [Countable κ] {f : κ → Ω → ℝ} [IsProbabilityMeasure μ]
    (hf : ∀ p, AEStronglyMeasurable (f p) μ) {B : ℝ≥0∞} (h : ∀ ω, ∑' p, ‖f p ω‖ₑ ≤ B) :
    ∑' p, ∫⁻ ω, ‖f p ω‖ₑ ∂μ ≤ B := by
  rw [← lintegral_tsum fun p => (hf p).enorm]
  exact (lintegral_mono h).trans (by simp)

/-- The total of the expectations. -/
theorem tsum_int_all (hr : EveryFieldFam c₀ C₀ β r) (hM : 0 ≤ efb c₀ C₀ β 0)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) [IsProbabilityMeasure μ]
    (hA : Measurable A) (e : Link ℤ) {j : ℕ} (hj : j < 6) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p, ∫⁻ ω, ‖DD r e Xs p (A ω)‖ₑ ∂μ ≤ ENNReal.ofReal (efb c₀ C₀ β 0) :=
  tsum_enorm_int (fun p => (int_DD hr hM hfin hA e hj Xs hX p).aestronglyMeasurable)
    fun ω => tsum_all_le hr (A ω) e hj Xs hX

open Classical in
/-- The expectations with a link at distance `R` from the first one. -/
theorem tsum_int_far (hr : EveryFieldFam c₀ C₀ β r) (hM : 0 ≤ efb c₀ C₀ β 0)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) [IsProbabilityMeasure μ]
    (hA : Measurable A) (e : Link ℤ) {R : ℝ} (hR : 0 ≤ R) {j : ℕ} (hj : j < 6) (Xs : Fin (j + 1) → Lie N)
    (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' p : ι × (Fin j → Link ℤ), (if ∀ i, (ldist e (p.2 i) : ℝ) < R then 0 else ‖∫ ω, DD r e Xs p (A ω) ∂μ‖ₑ) ≤
      ENNReal.ofReal (efb c₀ C₀ β R) := by
  have hint := int_DD hr hM hfin hA (μ := μ) e hj Xs hX
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (tsum_enorm_int (μ := μ)
    (f := fun p ω => if Far r e R p.1 then DD r e Xs p (A ω) else 0) (fun p => ?_) fun ω => ?_)
  · by_cases h : ∀ i, (ldist e (p.2 i) : ℝ) < R
    · rw [if_pos h]; exact zero_le
    · rw [if_neg h]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
      push Not at h
      obtain ⟨i, hi⟩ := h
      by_cases hd : DependsOnLink (r p.1) (p.2 i)
      · have hF : Far r e R p.1 := ⟨_, hd, hi⟩
        simp only [if_pos hF]
        exact le_rfl
      · rw [show DD r e Xs p (A ω) = 0 from dirDeriv_indep hd _
          (fun k A es Xs => (hr.1 p.1 k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))) _ Xs
          (i := i.succ) (by simp), enorm_zero]
        exact zero_le
  · split_ifs
    · exact (hint p).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  · refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (tsum_far_le hr (A ω) e hR hj Xs hX)
    split_ifs
    · exact le_rfl
    · simp

end

end YMFlow.M2.Proofs.OnEvent
