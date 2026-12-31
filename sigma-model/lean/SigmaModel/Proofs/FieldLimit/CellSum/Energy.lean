module

public import SigmaModel.Proofs.FieldLimit.CellSum.Tangent
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Mob.Matrix.Conditional

/-! Conditional energy of a supported one-form, FieldLiftCellSum, L8029–L8033. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.FieldCellSum

open FormCalc Bg

noncomputable section

variable {n R : ℕ}

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

/-- Restrict the site labels of a full array, keeping its spin argument. -/
@[expose] def restrictField (Q : Finset (Site R R)) (U : Field) (q : Ω) :
    Idx Q n 1 → ℝ :=
  fun I => U q (fun k => ((I k).1.val, (I k).2))

theorem restrictField_measurable (Q : Finset (Site R R)) (U : Field)
    (hU : Measurable U) : Measurable (restrictField Q U) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp hU

theorem glue_restrict (Q : Finset (Site R R)) (q : Ω) :
    glue Q (Q.restrict q) q = q := by
  funext x
  by_cases hx : x ∈ Q <;> simp [glue, hx]

theorem restrictField_boxArr (Q : Finset (Site R R)) (U : Field) (q : Ω) :
    boxArr Q U q (Q.restrict q) = restrictField Q U q := by
  unfold boxArr restrictField
  rw [glue_restrict]

/-- Squared energy of the tangential part on the specified site labels. -/
@[expose] def energy (Q : Finset (Site R R)) (U : Field) (q : Ω) : ℝ :=
  ∑ x ∈ Q, ∑ j : Fin n, tangentComponents q (U q) (fun _ => (x, j)) ^ 2

theorem norm_restrict_sq (Q : Finset (Site R R)) (U : Field) (q : Ω) :
    ‖arr (restrictField Q U q)‖ ^ 2 =
      ∑ x ∈ Q, ∑ j : Fin n, U q (fun _ => (x, j)) ^ 2 := by
  rw [CostTraceLow.arr_one_norm_sq, sum_one_index]
  exact (Finset.sum_subtype Q (fun _ => Iff.rfl)
    (fun x => ∑ j : Fin n, U q (fun _ => (x, j)) ^ 2)).symm

theorem energy_eq (Q : Finset (Site R R)) (U : Field) (q : Ω) :
    energy Q U q =
      ‖arr (tangentComponents (Q.restrict q) (restrictField Q U q))‖ ^ 2 := by
  rw [CostTraceLow.arr_one_norm_sq, sum_one_index, energy,
    Finset.sum_subtype Q (fun _ => Iff.rfl)]
  rfl

theorem energy_measurable (Q : Finset (Site R R)) (U : Field) (hU : Measurable U) :
    Measurable (energy Q U) := by
  rw [show energy Q U = _ from funext (energy_eq Q U)]
  exact (measurable_tangentComponents (fun q : Ω => Q.restrict q) (restrictField Q U)
    (Measurable.of_eval fun x => measurable_pi_apply x.val)
    (restrictField_measurable Q U hU)).norm.pow_const 2

theorem energy_integrable (Q : Finset (Site R R)) (U : Field) (hU : Measurable U)
    {μ : Measure Ω} (hmem : MemLp (fun q => arr (restrictField Q U q)) 2 μ) :
    Integrable (energy Q U) μ := by
  have h := measurable_tangentComponents (fun q : Ω => Q.restrict q) (restrictField Q U)
    (Measurable.of_eval fun x => measurable_pi_apply x.val)
    (restrictField_measurable Q U hU)
  have hm := hmem.of_le h.aestronglyMeasurable
    (.of_forall fun q => tangentComponents_norm_le (Q.restrict q) (restrictField Q U q))
  rw [show energy Q U = fun q => ‖arr
    (tangentComponents (Q.restrict q) (restrictField Q U q))‖ ^ 2 from funext (energy_eq Q U)]
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

/-- Restriction to a smaller set of sites preserves square integrability. -/
theorem memLp_restrict_subset {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q)
    (U : Field) (hU : Measurable U) {μ : Measure Ω}
    (hmem : MemLp (fun q => arr (restrictField Q U q)) 2 μ) :
    MemLp (fun q => arr (restrictField Z U q)) 2 μ := by
  refine hmem.of_le (FibreFields.continuous_arr.measurable.comp
    (restrictField_measurable Z U hU)).aestronglyMeasurable (.of_forall fun q => ?_)
  have hs : ‖arr (restrictField Z U q)‖ ^ 2 ≤ ‖arr (restrictField Q U q)‖ ^ 2 := by
    rw [norm_restrict_sq, norm_restrict_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hZ (fun _ _ _ => by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp hs

/-- The conditional squared class norm is the averaged tangential energy. -/
theorem boxCls_energy_ae (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    {μ : Measure Ω} (hμ : μ.bind (condUpdate β Q) = μ)
    (U : Field) (hU : Measurable U)
    (hm : MemLp (fun q => arr (restrictField Q U q)) 2 μ) :
    ∀ᵐ η ∂μ, ‖boxCls β Q U η‖ ^ 2 =
      ∫ q, energy Q U (glue Q q η) ∂condLaw β Q η := by
  have hmeas : Measurable (fun q => arr (restrictField Q U q)) :=
    FibreFields.continuous_arr.measurable.comp (restrictField_measurable Q U hU)
  filter_upwards [ConditionalWave.ae_memLp_glue hn Q hμ _ hmeas hm] with η hη
  let ν := condLaw β Q η
  let W : Config Q n → Idx Q n 1 → ℝ := boxArr Q U η
  have hW : Measurable W :=
    (restrictField_measurable Q U hU).comp (continuous_glue Q η).measurable
  have hT := measurable_tangentComponents (id : Config Q n → Config Q n) W measurable_id hW
  have hraw : MemLp (fun q => arr (W q)) 2 ν := hη
  have htm := hraw.of_le hT.aestronglyMeasurable
    (.of_forall fun q => tangentComponents_norm_le q (W q))
  have hi : Integrable (fun q => ‖arr (tangentComponents q (W q))‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm htm.aestronglyMeasurable).mp htm
  have hcls := tangentComponents_class W hraw hT.aestronglyMeasurable
  have he (q : Config Q n) : energy Q U (glue Q q η) =
      ‖arr (tangentComponents q (W q))‖ ^ 2 := by
    rw [energy_eq]
    have hq : Q.restrict (glue Q q η) = q := by
      funext x
      exact glue_of_mem q η x.property
    rw [hq]
    rfl
  simp_rw [he]
  change ‖cls ν W‖ ^ 2 = ∫ q, ‖arr (tangentComponents q (W q))‖ ^ 2 ∂ν
  have hh := CostAdjoint.class_lintegral_sq hcls
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)] at hh
  have heq := congrArg ENNReal.toReal hh
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using heq

private theorem tangent_zero_of_support (U : Field) (q : Ω) (x : Site R R)
    (h : ∀ j, U q (fun _ => (x, j)) = 0) (j : Fin n) :
    tangentComponents q (U q) (fun _ => (x, j)) = 0 := by
  simp [tangentComponents, h]

private theorem tangent_sum_site {ι : Type} [Fintype ι]
    (w : ι → ℝ) (U : ι → Field) (q : Ω) (x : Site R R) (j : Fin n) :
    tangentComponents q (fun I => ∑ i, w i * U i q I) (fun _ => (x, j)) =
      ∑ i, w i * tangentComponents q (U i q) (fun _ => (x, j)) := by
  simp only [tangentComponents, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem square_sum_disjoint {ι : Type} [Fintype ι] (a : ι → ℝ)
    (h : ∀ i j, i ≠ j → a i * a j = 0) :
    (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 := by
  classical
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i (fun j _ hj => h i j hj.symm), pow_two]
  simp

/-- Disjoint site labels give exact additivity of tangential squared energies. -/
theorem energy_sum_disjoint {ι : Type} [Fintype ι]
    (Q : Finset (Site R R)) (Z : ι → Finset (Site R R)) (hZ : ∀ i, Z i ⊆ Q)
    (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : ι → ℝ) (U : ι → Field)
    (hs : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x, j)) = 0) (q : Ω) :
    energy Q (fun q I => ∑ i, w i * U i q I) q = ∑ i, w i ^ 2 * energy (Z i) (U i) q := by
  classical
  unfold energy
  simp_rw [tangent_sum_site]
  have hcross (x : Site R R) (k : Fin n) (i j : ι) (hij : i ≠ j) :
      (w i * tangentComponents q (U i q) (fun _ => (x, k))) *
        (w j * tangentComponents q (U j q) (fun _ => (x, k))) = 0 := by
    by_cases hx : x ∈ Z i
    · have hy : x ∉ Z j := fun hy => Finset.disjoint_left.mp (hd hij) hx hy
      rw [tangent_zero_of_support _ _ _ (hs j q x hy), mul_zero, mul_zero]
    · rw [tangent_zero_of_support _ _ _ (hs i q x hx), mul_zero, zero_mul]
  simp_rw [square_sum_disjoint _ (hcross _ _), mul_pow]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum]
  congr 1
  symm
  apply Finset.sum_subset (hZ i)
  intro x _ hx
  apply Finset.sum_eq_zero
  intro k _
  rw [tangent_zero_of_support _ _ _ (hs i q x hx), zero_pow (by decide)]

/-- Finite weighted sums preserve square integrability of restricted arrays. -/
theorem memLp_restrict_sum {ι : Type} [Fintype ι]
    (Q : Finset (Site R R)) (w : ι → ℝ) (U : ι → Field) {μ : Measure Ω}
    (h : ∀ i, MemLp (fun q => arr (restrictField Q (U i) q)) 2 μ) :
    MemLp (fun q => arr (restrictField Q (fun q I => ∑ i, w i * U i q I) q)) 2 μ := by
  have he : (fun q => arr (restrictField Q (fun q I => ∑ i, w i * U i q I) q)) =
      ∑ i, w i • (fun q => arr (restrictField Q (U i) q)) := by
    funext q
    apply PiLp.ext
    intro I
    simp only [Finset.sum_apply, Pi.smul_apply]
    change _ = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx Q n 1 => ℝ) I
      (∑ i, w i • arr (restrictField Q (U i) q))
    simp [arr, restrictField, map_sum]
  rw [he]
  convert memLp_finsetSum Finset.univ (fun i _ => (h i).const_smul (w i)) using 1
  funext q
  exact Finset.sum_apply q Finset.univ _

end

end SigmaModel.FieldCellSum
