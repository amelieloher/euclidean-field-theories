module

public import SigmaModel.Statements.Mob.Projection
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Finite counting averages and quadratic moment comparisons, L5343–L5347. -/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobDirectionGram

private theorem average_le {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ≥0∞)
    {p : ℝ} (hp : 1 ≤ p) :
    (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, f x ≤
      ((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, f x ^ p) ^ p⁻¹ := by
  classical
  let N : ℝ≥0∞ := Fintype.card I
  have hN : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hNt : N ≠ ∞ := by simp [N]
  have hp0 : 0 < p := by linarith
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.rpow_inv_rpow hp0.ne',
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hs := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ f hp
  simp only [Finset.card_univ] at hs
  apply (mul_le_mul_of_nonneg_left hs bot_le).trans_eq
  change N⁻¹ ^ p * (N ^ (p - 1) * ∑ x, f x ^ p) = _
  have he : N⁻¹ ^ p = N ^ (-p) := by
    rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
  rw [← mul_assoc, he, ← ENNReal.rpow_add _ _ hN hNt,
    show -p + (p - 1) = -1 by ring, ENNReal.rpow_neg, ENNReal.rpow_one]

private theorem average_product_le {I : Type*} [Fintype I] [Nonempty I]
    (f g : I → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, f x * g x ≤
      ((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, f x ^ (2*p)) ^ (2*p)⁻¹ *
      ((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ x, g x ^ (2*p)) ^ (2*p)⁻¹ := by
  classical
  let N : ℝ≥0∞ := Fintype.card I
  have hp0 : 0 < p := by linarith
  have hconj : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.inner_le_Lp_mul_Lq Finset.univ
    (fun x => f x ^ p) (fun x => g x ^ p) hconj
  simp only [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul] at h
  rw [show p*2 = 2*p by ring] at h
  calc
    _ ≤ (N⁻¹ * ∑ x, (f x * g x) ^ p) ^ p⁻¹ := average_le _ hp
    _ ≤ (N⁻¹ * ((∑ x, f x ^ (2*p)) ^ (1/2 : ℝ) *
      (∑ x, g x ^ (2*p)) ^ (1/2 : ℝ))) ^ p⁻¹ := by gcongr
    _ = _ := by
      have hN : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
      have hNt : N ≠ ∞ := by simp [N]
      have hhalf : N⁻¹ ^ (1/2 : ℝ) * N⁻¹ ^ (1/2 : ℝ) = N⁻¹ := by
        rw [← ENNReal.rpow_add _ _ (by simp [hNt]) (by simp [hN])]
        norm_num
      conv_lhs =>
        rw [← hhalf, show N⁻¹ ^ (1/2 : ℝ) * N⁻¹ ^ (1/2 : ℝ) *
          ((∑ x, f x ^ (2*p)) ^ (1/2 : ℝ) * (∑ x, g x ^ (2*p)) ^ (1/2 : ℝ)) =
          (N⁻¹ ^ (1/2 : ℝ) * (∑ x, f x ^ (2*p)) ^ (1/2 : ℝ)) *
          (N⁻¹ ^ (1/2 : ℝ) * (∑ x, g x ^ (2*p)) ^ (1/2 : ℝ)) by ac_rfl]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)),
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2 : ℝ)),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show (1/2 : ℝ)*p⁻¹ = (2*p)⁻¹ by ring]

private theorem finite_components {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I]
    [Nonempty I] [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ} (hp : 0 < p)
    (f : I → Ω → E)
    (h : ((Fintype.card I : ℝ≥0∞)⁻¹ *
      ∑ x, eLpNorm (f x) (ENNReal.ofReal p) μ ^ p) ^ p⁻¹ < ∞) :
    ∀ x, AEStronglyMeasurable (f x) μ := by
  classical
  intro x
  apply aestronglyMeasurable_of_eLpNorm_ne_top (p := ENNReal.ofReal p)
  intro hx
  have hs : ∑ y, eLpNorm (f y) (ENNReal.ofReal p) μ ^ p = ∞ := by
    apply top_unique
    calc
      ∞ = eLpNorm (f x) (ENNReal.ofReal p) μ ^ p := by
        rw [hx, ENNReal.top_rpow_of_pos hp]
      _ ≤ _ := Finset.single_le_sum (f := fun y => eLpNorm (f y) (ENNReal.ofReal p) μ ^ p)
        (fun _ _ => bot_le) (Finset.mem_univ x)
  rw [hs, ENNReal.mul_top (by simp), ENNReal.top_rpow_of_pos (inv_pos.mpr hp)] at h
  exact (lt_irrefl _ h)

private theorem holder_two (p : ℝ) (hp : 0 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2*p)) (ENNReal.ofReal (2*p))
      (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*p),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ (2*p)⁻¹) (by positivity),
    ← ENNReal.ofReal_inv_of_pos hp]
  congr 1
  field_simp
  norm_num

private theorem norm_transpose_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.transpose‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose A

private theorem product_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (p : ℝ) (hp : 0 < p) (f g : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun q => (f q).transpose * g q) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal (2*p)) μ * eLpNorm g (ENNReal.ofReal (2*p)) μ := by
  let := holder_two p hp
  simpa only [NNReal.coe_one, ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := ENNReal.ofReal (2*p)) (q := ENNReal.ofReal (2*p)) (r := ENNReal.ofReal p)
    (fun A B : Matrix (Fin n) (Fin n) ℝ => A.transpose * B) 1
    (by fun_prop) hf hg (Filter.Eventually.of_forall fun q => by
      simpa [norm_transpose_real] using norm_mul_le (f q).transpose (g q))

/-- The averaged difference of two matrix Grams is bounded by the product
of their mixed moments. The hypotheses themselves imply measurability. -/
theorem averaged_gram_error {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    [Nonempty I] {μ : Measure Ω} {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A P : I → Ω → Matrix (Fin n) (Fin n) ℝ) (K E : ℝ≥0∞)
    (hK : K < ∞) (hE : E < ∞)
    (hP : ((Fintype.card I : ℝ≥0∞)⁻¹ *
      ∑ x, eLpNorm (P x) (ENNReal.ofReal (2*p)) μ ^ (2*p)) ^ (2*p)⁻¹ ≤ K)
    (hD : ((Fintype.card I : ℝ≥0∞)⁻¹ *
      ∑ x, eLpNorm (fun q => A x q - P x q) (ENNReal.ofReal (2*p)) μ ^ (2*p)) ^
      (2*p)⁻¹ ≤ E) :
    eLpNorm (fun q => (Fintype.card I : ℝ)⁻¹ •
      ∑ x, ((A x q).transpose * A x q - (P x q).transpose * P x q))
      (ENNReal.ofReal p) μ ≤ E*E + E*K + K*E := by
  classical
  let D := fun x q => A x q - P x q
  have hp0 : 0 < p := by linarith
  have hpm := finite_components (by positivity : 0 < 2*p) P (hP.trans_lt hK)
  have hdm := finite_components (by positivity : 0 < 2*p) D (hD.trans_lt hE)
  have hprod (f g : I → Ω → Matrix (Fin n) (Fin n) ℝ)
      (hf : ∀ x, AEStronglyMeasurable (f x) μ) (hg : ∀ x, AEStronglyMeasurable (g x) μ) :
      eLpNorm (fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, (f x q).transpose * g x q)
        (ENNReal.ofReal p) μ ≤
        ((Fintype.card I : ℝ≥0∞)⁻¹ *
          ∑ x, eLpNorm (f x) (ENNReal.ofReal (2*p)) μ ^ (2*p)) ^ (2*p)⁻¹ *
        ((Fintype.card I : ℝ≥0∞)⁻¹ *
          ∑ x, eLpNorm (g x) (ENNReal.ofReal (2*p)) μ ^ (2*p)) ^ (2*p)⁻¹ := by
    rw [show (fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, (f x q).transpose * g x q) =
      (Fintype.card I : ℝ)⁻¹ • ∑ x, (fun q => (f x q).transpose * g x q) by
        funext q; simp [Finset.sum_apply],
      eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
    refine (mul_le_mul_of_nonneg_left (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp))
      bot_le).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      product_moment p hp0 _ _ (hf x) (hg x)) bot_le).trans ?_
    exact average_product_le _ _ hp
  let T := fun f g : I → Ω → Matrix (Fin n) (Fin n) ℝ =>
    fun q => (Fintype.card I : ℝ)⁻¹ • ∑ x, (f x q).transpose * g x q
  have heq : (fun q => (Fintype.card I : ℝ)⁻¹ •
      ∑ x, ((A x q).transpose * A x q - (P x q).transpose * P x q)) =
      T D D + T D P + T P D := by
    funext q
    simp only [T, Pi.add_apply, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [D, Matrix.transpose_sub, sub_mul, mul_sub]
    abel
  rw [heq]
  refine (eLpNorm_add_le (f := T D D + T D P) (g := T P D)
    (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  refine (add_le_add (eLpNorm_add_le (f := T D D) (g := T D P)
    (ENNReal.one_le_ofReal.mpr hp)) le_rfl).trans ?_
  exact add_le_add (add_le_add ((hprod D D hdm hdm).trans (mul_le_mul' hD hD))
    ((hprod D P hdm hpm).trans (mul_le_mul' hD hP)))
      ((hprod P D hpm hdm).trans (mul_le_mul' hP hD))

end SigmaModel.MobDirectionGram

