module

public import SigmaModel.Proofs.Point.HeatCells.Moments
public import SigmaModel.Statements.Point.Heat

/-! Convert the cell moments into the graph-valued conclusions at L7695–L7704. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem finish_cell {n l R ell : ℕ} [NeZero R] (hn : 3 ≤ n)
    (o : Site R R) (hell : ell ≤ R) {β B r S : ℝ}
    (hβ : 0 < β) (hB : 1 ≤ B) (hr : 1 ≤ r) (hs : 4 * r ≤ ell)
    (y : (MobOffset ell → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (hyn : ∀ q : Config (MobOffset ell) n, ‖y (ambient q)‖ ≤ 1)
    (H : Amb n → Tensor n l) (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    {K Cl Cd Cg : ℝ} (_hK : 0 ≤ K) (hCl : 0 ≤ Cl) (hCd : 0 ≤ Cd) (hCg : 0 ≤ Cg)
    (hder : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ H z‖ ≤ K)
    (hLen : eLpNorm (fun q => ‖cellAverage l S (mobCellSpins (s := ell) o q)‖ - 1)
      2 (torusLaw β R R n) ≤ ENNReal.ofReal (Cl / B))
    (hDiff : eLpNorm (fun q => cellAverage l S (mobCellSpins (s := ell) o q) -
      H (y (ambient (mobCellSpins o q)))) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal (Cd / Real.sqrt B))
    (hGrad : eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q)) 2
      (torusLaw β R R n) ≤ ENNReal.ofReal (Cg / (ell * Real.sqrt (B / β)))) :
    let μ := torusLaw β R R n
    ∃ (Y : (Fin l → Fin n) → LocalFun (Site R R) n)
      (g : (Fin l → Fin n) → FunL2 μ) (dg : (Fin l → Fin n) → FormL2 μ),
      (∀ i, (Y i).sites ⊆ square o ell ∧ g i =ᵐ[μ] (Y i).val ∧
        WithLp.toLp 2 (g i, dg i) ∈ gradGraph μ) ∧
      let U := fun i => ((((square o ell).card : ℝ) * S)⁻¹ : ℝ) •
        ∑ v ∈ square o ell, harmonicL2 μ l v i
      |(∑ i, ‖U i‖ ^ 2) - 1| ≤ (2 * Cl + Cl ^ 2) / B ∧
      (∑ i, ‖U i - g i‖ ^ 2) ≤ Cd ^ 2 / B ∧
      pointTime β r * (∑ i, ‖dg i‖ ^ 2) ≤ K ^ 2 * Cg ^ 2 / B := by
  classical
  dsimp only
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let f := H ∘ y
  let Y := cellScalar o hell f (hH.comp hy)
  choose g dg hg hd hgraph using fun i => local_pair μ (Y i)
  refine ⟨Y, g, dg, fun i => ⟨Finset.Subset.refl _, hg i, hgraph i⟩, ?_⟩
  let U : (Fin l → Fin n) → FunL2 μ :=
    fun i => ((((square o ell).card : ℝ) * S)⁻¹ : ℝ) •
      ∑ v ∈ square o ell, harmonicL2 μ l v i
  let V (q : Config (Site R R) n) := cellAverage l S (mobCellSpins (s := ell) o q)
  let W (q : Config (Site R R) n) := f (ambient (mobCellSpins o q))
  have hV : Continuous V := (continuous_cellAverage (by omega : 2 ≤ n) l S).comp
    (MassLocalDirection.continuous_cell o)
  have hw0 : Continuous (fun q : Config (MobOffset ell) n => f (ambient q)) :=
    (hH.comp hy).continuous.comp (continuous_pi fun d =>
      continuous_subtype_val.comp (continuous_apply d))
  have hW : Continuous W := hw0.comp (MassLocalDirection.continuous_cell o)
  have hU (i : Fin l → Fin n) : U i =ᵐ[μ] fun q => (V q i : ℂ) :=
    cellAverage_l2_rep o hell β l S i
  have hG (i : Fin l → Fin n) : g i =ᵐ[μ] fun q => (W q i : ℂ) := by
    filter_upwards [hg i] with q hq
    exact hq.trans (cellScalar_val o hell f (hH.comp hy) i q)
  have hb : 0 < B := by linarith
  change |(∑ i, ‖U i‖ ^ 2) - 1| ≤ _ ∧ (∑ i, ‖U i - g i‖ ^ 2) ≤ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [tensor_l2 V U hU]
    refine (integral_length_le (div_nonneg hCl hb.le) hV.aestronglyMeasurable hLen).trans ?_
    rw [add_div, div_pow, ← mul_div_assoc]
    gcongr
    exact le_self_pow₀ hB (by norm_num)
  · have hs (i : Fin l → Fin n) :
        U i - g i =ᵐ[μ] fun q => ((V q - W q) i : ℂ) := by
      filter_upwards [Lp.coeFn_sub (U i) (g i), hU i, hG i] with q hq hv hw
      simpa only [Pi.sub_apply, PiLp.sub_apply, Complex.ofReal_sub, hv, hw] using hq
    rw [tensor_l2 (fun q => V q - W q) (fun i => U i - g i) hs]
    refine (integral_sq_le (by positivity) (hV.sub hW).aestronglyMeasurable hDiff).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hb.le]
  · rw [sum_pair_energy Y dg hd]
    have hgi : Continuous (fun q : Config (Site R R) n =>
        MassLocalDirection.jacobianSize y (mobCellSpins o q)) :=
      (MassLocalDirection.continuous_jacobianSize hy).comp (MassLocalDirection.continuous_cell o)
    have hgi' := (integral_sq_le (by positivity) hgi.aestronglyMeasurable hGrad)
    simp only [Real.norm_eq_abs, sq_abs] at hgi'
    have hi : (∫ q, ∑ i, ∑ x, ‖(Y i).grad q x‖ ^ 2 ∂μ) ≤
        K ^ 2 * (Cg / (ell * Real.sqrt (B / β))) ^ 2 := by
      refine (integral_mono (g := fun q =>
        K ^ 2 * MassLocalDirection.jacobianSize y (mobCellSpins o q) ^ 2)
        ?_ ?_ (fun q => cell_gradient_bound o hell y hy H hH hder q (hyn _))).trans ?_
      · exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
          (ModelClosable.continuous_grad (Y i) x).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      · exact ((hgi.pow 2).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hgi' (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left hi (by unfold pointTime; positivity)).trans ?_
    have hell' : 0 < (ell : ℝ) := by linarith
    have hratio : 0 < B / β := div_pos hb hβ
    unfold pointTime
    rw [div_pow, mul_pow, Real.sq_sqrt hratio.le]
    have heq : r ^ 2 / β * (K ^ 2 * (Cg ^ 2 / ((ell : ℝ) ^ 2 * (B / β)))) =
        r ^ 2 / (ell : ℝ) ^ 2 * (K ^ 2 * Cg ^ 2 / B) := by
      field_simp
    rw [heq]
    apply mul_le_of_le_one_left (by positivity)
    exact (div_le_one₀ (by positivity)).2 (pow_le_pow_left₀ (by positivity) (by linarith) 2)

end

end SigmaModel.PointHeatCells
