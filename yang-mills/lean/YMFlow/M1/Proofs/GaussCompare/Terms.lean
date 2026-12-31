module

public import YMFlow.M1.Proofs.GaussCompare.Diff
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import YMFlow.Lib.Misc.Misc09

/-!
# One term of the Gaussian expectation (helper of GaussCompare, note:1053)

The term `F(μ + x)` of `E[P(X)]` at the links `e_1, …, e_l`, expanded in the orthonormal basis:
`∑_a ∏_i (μ_i^{a_i} + x_{i a_i}) F(t_{a_1}, …, t_{a_l})`; its integrability, the bound of its absolute
integral and the comparison of two such terms.
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory YMFlow

variable {N l : ℕ}

/-- The expansion of a term in the orthonormal basis (note:1053, "expand the coefficients in the basis"). -/
theorem expand_term (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ0 : Fin l → Lie N) (x : EuclideanSpace ℝ (Fin l × LieIdx N)) :
    F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a) =
      ∑ a : Fin l → LieIdx N, (∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))) *
        F (fun i => lieBasis N (a i)) := by
  have h : ∀ i, μ0 i + ∑ a, x (i, a) • lieBasis N a =
      ∑ a, (inner ℝ (lieBasis N a) (μ0 i) + x (i, a)) • lieBasis N a := by
    intro i
    conv_lhs => rw [← (lieBasis N).sum_repr' (μ0 i)]
    simp [add_smul, Finset.sum_add_distrib]
  simp_rw [h]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

theorem abs_apply_basis_le (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (a : Fin l → LieIdx N) : |F (fun i => lieBasis N (a i))| ≤ ‖F‖ := by
  have := F.le_opNorm (fun i => lieBasis N (a i))
  simpa using this

/-- The term is integrable. -/
theorem integrable_term (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ}
    (hS : S.PosSemidef) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ0 : Fin l → Lie N) :
    Integrable (fun x : EuclideanSpace ℝ (Fin l × LieIdx N) =>
      F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a)) (multivariateGaussian 0 S) := by
  simp_rw [expand_term]
  exact integrable_finsetSum _ fun a _ =>
    (integrable_prod_shift hM hS (fun i => inner ℝ (lieBasis N (a i)) (μ0 i)) (fun i => (i, a i))).mul_const _

/-- The integral of the term is the sum of the expansion. -/
theorem integral_term (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ}
    (hS : S.PosSemidef) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ0 : Fin l → Lie N) :
    ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a)
        ∂(multivariateGaussian 0 S) =
      ∑ a : Fin l → LieIdx N, (∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        ∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i)) ∂(multivariateGaussian 0 S)) *
          F (fun i => lieBasis N (a i)) := by
  simp_rw [expand_term]
  rw [integral_finsetSum _ fun a _ =>
    (integrable_prod_shift hM hS (fun i => inner ℝ (lieBasis N (a i)) (μ0 i)) (fun i => (i, a i))).mul_const _]
  exact Finset.sum_congr rfl fun a _ => integral_mul_const _ _

/-- The constant of the absolute bound, for orders at most four. -/
noncomputable def bigK : ℝ := ∑ l ∈ Finset.range 5, (1 + crudeK l)

theorem one_le_bigK : 1 ≤ bigK := by
  unfold bigK
  have h0 : ∀ l ∈ Finset.range 5, 0 ≤ 1 + crudeK l := fun l _ => by linarith [crudeK_nonneg l]
  have := Finset.single_le_sum h0 (Finset.mem_range.2 (by norm_num : 0 < 5))
  have h1 : 1 ≤ 1 + crudeK 0 := by linarith [crudeK_nonneg 0]
  linarith

theorem crudeK_le_bigK {l : ℕ} (hl : l ≤ 4) : crudeK l ≤ bigK := by
  unfold bigK
  have h0 : ∀ l ∈ Finset.range 5, 0 ≤ 1 + crudeK l := fun l _ => by linarith [crudeK_nonneg l]
  have := Finset.single_le_sum h0 (Finset.mem_range.2 (by omega : l < 5))
  linarith

theorem card_le_nn (N l : ℕ) : ((Fintype.card (Fin l → LieIdx N) : ℕ) : ℝ) ≤ Lib.Misc.nn N ^ l := by
  unfold Lib.Misc.nn
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) l

theorem one_le_nn (N : ℕ) : 1 ≤ Lib.Misc.nn N := by
  unfold Lib.Misc.nn
  linarith [(Nat.cast_nonneg (Fintype.card (LieIdx N)) : (0 : ℝ) ≤ _)]

theorem integral_abs_prod_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ}
    (hS : S.PosSemidef) (hl : l ≤ 4) (a : Fin l → LieIdx N) (μ0 : Fin l → Lie N) {r C0 : ℝ}
    (hr : 1 ≤ r) (hC0 : 1 ≤ C0) (hμ : ∀ i, ‖μ0 i‖ ≤ r) (hSC : ∀ q, S q q ≤ C0) :
    ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
      |∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))| ∂(multivariateGaussian 0 S) ≤
        bigK * (r + C0) ^ l := by
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    haveI : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0 × LieIdx N)) S) :=
      inferInstance
    simpa using one_le_bigK
  · refine (integral_abs_prod_shift_le hM hS hpos _ (fun i => (i, a i)) hr hC0
      (fun i => (Lib.Misc.abs_inner_basis_le _ _).trans (hμ i)) (fun i => hSC _)).trans ?_
    exact mul_le_mul_of_nonneg_right (crudeK_le_bigK hl) (pow_nonneg (by linarith) l)

/-- The absolute integral of a term (note:1053). -/
theorem integral_abs_term_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt)
    {S : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ}
    (hS : S.PosSemidef) (hl : l ≤ 4) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ0 : Fin l → Lie N) {r C0 : ℝ} (hr : 1 ≤ r) (hC0 : 1 ≤ C0) (hμ : ∀ i, ‖μ0 i‖ ≤ r)
    (hSC : ∀ q, S q q ≤ C0) :
    ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), |F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a)|
        ∂(multivariateGaussian 0 S) ≤ Lib.Misc.nn N ^ l * bigK * ‖F‖ * (r + C0) ^ l := by
  have hint : ∀ a : Fin l → LieIdx N, Integrable (fun x : EuclideanSpace ℝ (Fin l × LieIdx N) =>
      |∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))|) (multivariateGaussian 0 S) :=
    fun a => (integrable_prod_shift hM hS (fun i => inner ℝ (lieBasis N (a i)) (μ0 i))
      (fun i => (i, a i))).abs
  have hpt : ∀ x : EuclideanSpace ℝ (Fin l × LieIdx N),
      |F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a)| ≤
        ∑ a : Fin l → LieIdx N, ‖F‖ * |∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))| := by
    intro x
    rw [expand_term]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_apply_basis_le F a) (abs_nonneg _)
  calc _ ≤ ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N), ∑ a : Fin l → LieIdx N,
        ‖F‖ * |∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))| ∂(multivariateGaussian 0 S) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          (integrable_finsetSum _ fun a _ => (hint a).const_mul _) (Filter.Eventually.of_forall hpt)
    _ = ∑ a : Fin l → LieIdx N, ‖F‖ * ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        |∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i))| ∂(multivariateGaussian 0 S) := by
        rw [integral_finsetSum _ fun a _ => (hint a).const_mul _]
        exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
    _ ≤ ∑ _a : Fin l → LieIdx N, ‖F‖ * (bigK * (r + C0) ^ l) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact integral_abs_prod_le hM hS hl a μ0 hr hC0 hμ hSC
    _ = (Fintype.card (Fin l → LieIdx N) : ℝ) * (‖F‖ * (bigK * (r + C0) ^ l)) := by
        simp
    _ ≤ Lib.Misc.nn N ^ l * (‖F‖ * (bigK * (r + C0) ^ l)) := by
        gcongr
        · have := one_le_bigK
          positivity
        · exact card_le_nn N l
    _ = _ := by ring

/-- The difference of two terms (note:1053, "changing the factors one at a time"). -/
theorem term_diff_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt)
    {S S' : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ}
    (hS : S.PosSemidef) (hS' : S'.PosSemidef) (hl : l ≤ 4)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (μ0 μ0' : Fin l → Lie N) {r C0 η : ℝ} (hr : 1 ≤ r) (hC0 : 1 ≤ C0) (hη : 0 ≤ η)
    (hμ : ∀ i, ‖μ0 i‖ ≤ r) (hμ' : ∀ i, ‖μ0' i‖ ≤ r) (hSB : ∀ p q, |S p q| ≤ C0 ∧ |S' p q| ≤ C0)
    (hμη : ∀ i, ‖μ0 i - μ0' i‖ ≤ η) (hSη : ∀ p q, |S p q - S' p q| ≤ η) :
    (r + C0) * |(∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        F (fun i => μ0 i + ∑ a, x (i, a) • lieBasis N a) ∂(multivariateGaussian 0 S)) -
      ∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        F (fun i => μ0' i + ∑ a, x (i, a) • lieBasis N a) ∂(multivariateGaussian 0 S')| ≤
      Lib.Misc.nn N ^ l * 288 * ‖F‖ * (r + C0) ^ l * η := by
  have hB : 1 ≤ r + C0 := by linarith
  have hB0 : 0 ≤ r + C0 := by linarith
  rw [integral_term hM hS, integral_term hM hS', ← Finset.sum_sub_distrib]
  have hΔ : ∀ a : Fin l → LieIdx N, (r + C0) * |(∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        ∏ i, (inner ℝ (lieBasis N (a i)) (μ0 i) + x (i, a i)) ∂(multivariateGaussian 0 S)) *
          F (fun i => lieBasis N (a i)) - (∫ x : EuclideanSpace ℝ (Fin l × LieIdx N),
        ∏ i, (inner ℝ (lieBasis N (a i)) (μ0' i) + x (i, a i)) ∂(multivariateGaussian 0 S')) *
          F (fun i => lieBasis N (a i))| ≤ 288 * (r + C0) ^ l * η * ‖F‖ := by
    intro a
    have h := prod_shift_near hM hS hS' hl (fun i => (i, a i)) (B := r + C0) (η := η) hB hη
      (fun p q => ⟨(hSB p q).1.trans (by linarith), (hSB p q).2.trans (by linarith)⟩) hSη
      (fun i => inner ℝ (lieBasis N (a i)) (μ0 i)) (fun i => inner ℝ (lieBasis N (a i)) (μ0' i))
      (fun i => ⟨(Lib.Misc.abs_inner_basis_le _ _).trans ((hμ i).trans (by linarith)),
        (Lib.Misc.abs_inner_basis_le _ _).trans ((hμ' i).trans (by linarith))⟩)
      (fun i => by rw [← inner_sub_right]; exact (Lib.Misc.abs_inner_basis_le _ _).trans (hμη i))
    obtain ⟨_, _, _, _, h5⟩ := h
    have key := mul_le_mul (abs_apply_basis_le F a) h5 (mul_nonneg hB0 (abs_nonneg _)) (norm_nonneg F)
    rw [← sub_mul, abs_mul]
    nlinarith [key]
  calc (r + C0) * |∑ a, _| ≤ (r + C0) * ∑ a : Fin l → LieIdx N, |_| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin l → LieIdx N, (r + C0) * |_| := by rw [Finset.mul_sum]
    _ ≤ ∑ _a : Fin l → LieIdx N, 288 * (r + C0) ^ l * η * ‖F‖ := Finset.sum_le_sum fun a _ => hΔ a
    _ = (Fintype.card (Fin l → LieIdx N) : ℝ) * (288 * (r + C0) ^ l * η * ‖F‖) := by simp
    _ ≤ Lib.Misc.nn N ^ l * (288 * (r + C0) ^ l * η * ‖F‖) := by
        gcongr
        exact card_le_nn N l
    _ = _ := by ring

end YMFlow.M1.GaussCompare
