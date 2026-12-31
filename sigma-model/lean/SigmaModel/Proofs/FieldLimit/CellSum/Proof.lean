module

public import SigmaModel.Statements.FieldLimit.Lift
public import SigmaModel.Proofs.FieldLimit.CellSum.Energy
public import SigmaModel.Proofs.FieldLimit.CellSum.Conditional
public import SigmaModel.Proofs.FieldLimit.CellSum.Projection

/-! Proof of FieldLiftCellSum.Stmt, paper L8019–L8033. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.FieldCellSum

open FormCalc Bg

noncomputable section

variable {n R : ℕ} [NeZero R]

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

private theorem eLpNorm_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal (p / 2)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ 2 := by
  have h := eLpNorm_norm_rpow f hf (by norm_num : 0 < (2 : ℝ))
    (p := ENNReal.ofReal (p / 2))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2),
    div_mul_cancel₀ _ (by norm_num)] at h
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.rpow_two] using h

/-- The squared local class estimate survives averaging on a containing box. -/
private theorem cell_average_bound (hn : 0 < n) (β p : ℝ) (hp : 2 ≤ p)
    {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q) (U : Field) (hU : Measurable U)
    (hm : MemLp (fun q => arr (restrictField Z U q)) 2 (torusLaw β R R n))
    (A : ℝ) (hA : 0 ≤ A)
    (ha : eLpNorm (fun η => ‖boxCls β Z U η‖) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal A) :
    eLpNorm (average β Q (energy Z U)) (ENNReal.ofReal (p / 2))
      (torusLaw β R R n) ≤ ENNReal.ofReal (A ^ 2) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  have hG := TorusDisintegration.proof n hn β R R
  let f := energy Z U
  let g := average β Z f
  have hf : Measurable f := energy_measurable Z U hU
  have hg : Measurable g := average_measurable hn β Z f hf
  have hfint : Integrable f μ := energy_integrable Z U hU hm
  have he : (fun η => ‖boxCls β Z U η‖ ^ 2) =ᵐ[μ] g :=
    boxCls_energy_ae hn β Z (hG.2 Z) U hU hm
  have hnorm : (fun η => ‖boxCls β Z U η‖) =ᵐ[μ] (fun η => Real.sqrt (g η)) := by
    filter_upwards [he] with η hη
    rw [← hη, Real.sqrt_sq (norm_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun η => ‖boxCls β Z U η‖) μ :=
    (Real.continuous_sqrt.measurable.comp hg).aestronglyMeasurable.congr hnorm.symm
  have hb : eLpNorm g (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal (A ^ 2) := by
    rw [← eLpNorm_congr_ae he, eLpNorm_square _ hmeas (by linarith),
      ENNReal.ofReal_pow hA]
    exact ENNReal.pow_le_pow_left ha
  have hgm : MemLp g (ENNReal.ofReal (p / 2)) μ :=
    hb.trans_lt ENNReal.ofReal_lt_top
  have hJ := (MobMatrix.conditional_moment_memLp hn β Q (p / 2) (by linarith)
    g hg hgm).2
  have ht := average_tower_ae hn β hZ (hG.2 Q) f hf hfint
  rw [← eLpNorm_congr_ae ht]
  exact hJ.trans hb

omit [NeZero R] in
private theorem projection_norm_le (β : ℝ) (Q : Finset (Site R R))
    (U : Field) (η : Ω) : pointProjectionNorm β Q U η ≤ ‖boxCls β Q U η‖ := by
  let S := pointGradientSpan (condLaw β Q η)
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact S.norm_starProjection_apply_le (boxCls β Q U η)

/-- The conditional energy identity for a finite supported sum, after averaging. -/
private theorem average_energy_sum {ι : Type} [Fintype ι]
    (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R)) (Z : ι → Finset (Site R R))
    (hZ : ∀ i, Z i ⊆ Q) (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : ι → ℝ) (U : ι → Field)
    (hs : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x, j)) = 0)
    (hU : ∀ i, Measurable (U i))
    (hm : ∀ i, MemLp (fun q => arr (restrictField (Z i) (U i) q)) 2
      (torusLaw β R R n)) :
    average β Q (energy Q (fun q I => ∑ i, w i * U i q I)) =ᵐ[torusLaw β R R n]
      (fun η => ∑ i, w i ^ 2 * average β Q (energy (Z i) (U i)) η) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  have hG := TorusDisintegration.proof n hn β R R
  have hi (i : ι) := (CondLawFubini.proof n R R hn β μ Q (hG.2 Q) ℝ
    (energy (Z i) (U i)) (energy_integrable (Z i) (U i) (hU i) (hm i))).1
  filter_upwards [ae_all_iff.mpr hi] with η hη
  simp only [average, energy_sum_disjoint Q Z hZ hd w U hs]
  rw [integral_finsetSum _ (fun i _ => (hη i).const_mul (w i ^ 2))]
  simp_rw [integral_const_mul]

omit [NeZero R] in
private theorem weighted_average_bound {ι : Type} [Fintype ι] {μ : Measure Ω}
    (p : ℝ) (hp : 2 ≤ p) (w A : ι → ℝ) (g : ι → Ω → ℝ)
    (hg : ∀ i, eLpNorm (g i) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal (A i ^ 2)) :
    eLpNorm (fun η => ∑ i, w i ^ 2 * g i η) (ENNReal.ofReal (p / 2)) μ ≤
      ENNReal.ofReal (∑ i, w i ^ 2 * A i ^ 2) := by
  have he : (fun η => ∑ i, w i ^ 2 * g i η) = ∑ i, w i ^ 2 • g i := by
    funext η
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine (eLpNorm_sum_le (by
    exact ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ p / 2))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' le_rfl (hg i)

private theorem positive_case (hn : 0 < n) (β p : ℝ) (hp : 2 ≤ p)
    {ι : Type} [Fintype ι] (Q : Finset (Site R R)) (Z : ι → Finset (Site R R))
    (hZ : ∀ i, Z i ⊆ Q) (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : ι → ℝ) (U : ι → Field)
    (hU : ∀ i, Measurable (U i))
    (hs : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x, j)) = 0)
    (hm : ∀ i, MemLp (fun q => arr (restrictField Q (U i) q)) 2 (torusLaw β R R n))
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i ∧ eLpNorm (fun η => ‖boxCls β (Z i) (U i) η‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (A i)) :
    eLpNorm (pointProjectionNorm β Q (fun q I => ∑ i, w i * U i q I))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (Real.sqrt (∑ i, w i ^ 2 * A i ^ 2)) := by
  let μ := torusLaw β R R n
  let V : Field := fun q I => ∑ i, w i * U i q I
  let f := pointProjectionNorm β Q V
  let g (i : ι) := average β Q (energy (Z i) (U i))
  let S := ∑ i, w i ^ 2 * A i ^ 2
  have hV : Measurable V := Measurable.of_eval fun I =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply I).comp (hU i))
  have hf : Measurable f := measurable_projection hn β Q V hV
  have hmZ (i : ι) := memLp_restrict_subset (hZ i) (U i) (hU i) (hm i)
  have hg (i : ι) : eLpNorm (g i) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal (A i ^ 2) :=
    cell_average_bound hn β p hp (hZ i) (U i) (hU i) (hmZ i) (A i) (hA i).1 (hA i).2
  have hsum := weighted_average_bound p hp w A g hg
  have hcls := boxCls_energy_ae hn β Q ((TorusDisintegration.proof n hn β R R).2 Q)
    V hV (memLp_restrict_sum Q w U hm)
  have hav := average_energy_sum hn β Q Z hZ hd w U hs hU hmZ
  have hpoint : ∀ᵐ η ∂μ, f η ^ 2 ≤ ∑ i, w i ^ 2 * g i η := by
    filter_upwards [hcls, hav] with η hη hη'
    have hη'' : ‖boxCls β Q V η‖ ^ 2 = average β Q (energy Q V) η := hη
    calc
      f η ^ 2 ≤ ‖boxCls β Q V η‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (projection_norm_le β Q V η) 2
      _ = ∑ i, w i ^ 2 * g i η := hη''.trans hη'
  have hsq : eLpNorm (fun η => f η ^ 2) (ENNReal.ofReal (p / 2)) μ ≤
      ENNReal.ofReal S := by
    refine (eLpNorm_mono_ae_real (hf.pow_const 2).aestronglyMeasurable ?_).trans hsum
    filter_upwards [hpoint] with η hη
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hη
  rw [eLpNorm_square f hf.aestronglyMeasurable (by linarith)] at hsq
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.sqrt S)
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hS]
  exact hsq

end

end SigmaModel.FieldCellSum

namespace SigmaModel

open FieldCellSum FormCalc

theorem FieldLiftCellSum.proof : FieldLiftCellSum.Stmt := by
  intro n R _ β p _hβ hp
  dsimp only
  intro ι _ Q Z hZ hd w U hU A hA
  by_cases hn : 0 < n
  · apply positive_case hn β p hp Q Z hZ hd w U
      (fun i => (hU i).1) (fun i => (hU i).2.1) ?_ A hA
    intro i
    simpa only [restrictField_boxArr] using (hU i).2.2
  · have hzero : n = 0 := by omega
    subst n
    have : IsEmpty (Config (Site R R) 0) := ⟨fun q => by
      let v := q (0, 0)
      have hv : (v : Amb 0) = 0 := Subsingleton.elim _ _
      have h : ‖(v : Amb 0)‖ = 1 := by simp
      rw [hv, norm_zero] at h
      norm_num at h⟩
    rw [Measure.eq_zero_of_isEmpty (torusLaw β R R 0)]
    simp

end SigmaModel
