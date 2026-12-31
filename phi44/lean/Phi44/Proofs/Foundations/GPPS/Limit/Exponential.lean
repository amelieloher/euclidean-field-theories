module

public import Phi44.Statements.S9.GibbsMoments

/-! # Local exponential moments at arbitrary quadratic coefficients

Iterate the mass change in the proof of Lemma 9.1 (phi44.tex, line 2739)
to control the exponential tests for removed bonds.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

private def lowerMass (D : SiteData Site) (V : Finset Site) (j : ℕ) : SiteData Site :=
  { D with mass := fun x => D.mass x - if x ∈ V then 2 * (j : ℝ) else 0 }

private noncomputable def squareWeight (V : Finset Site) (j : ℕ) (φ : Field) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((j : ℝ) * ∑ x ∈ V, φ x ^ 2))

private theorem measurable_squareWeight (V : Finset Site) (j : ℕ) :
    Measurable (squareWeight V j) := by
  unfold squareWeight
  fun_prop

private theorem measurable_weight (g : ℝ) (D : SiteData Site) (U : Finset Site) (η : Field) :
    Measurable (dataWeight g D U η) := by
  have he (x : Site) : Measurable (fun z : U → ℝ => glue U z η x) :=
    (measurable_pi_apply x).comp (measurable_glue U η)
  have hb (x : Site) (k : Fin 4) :
      Measurable (fun z : U → ℝ => bondEnergy D (glue U z η) x k) := by
    unfold bondEnergy
    fun_prop
  unfold dataWeight dataLocalEnergy
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun x _ => ?_
  have hsum : Measurable (fun z : U → ℝ => ∑ k,
      (bondEnergy D (glue U z η) x k +
        if x - unitVec k ∈ U then 0 else bondEnergy D (glue U z η) (x - unitVec k) k)) := by
    refine Finset.measurable_sum _ fun k _ => (hb x k).add ?_
    by_cases h : x - unitVec k ∈ U
    · simp only [h, ite_true]
      exact measurable_const
    · simpa only [h, ite_false] using hb (x - unitVec k) k
  exact ((hsum.add (((he x).pow_const 2).const_mul (D.mass x / 2))).add
    (((he x).pow_const 4).const_mul (g / 4))).sub ((he x).const_mul (D.field x))

private theorem lowerMass_energy (g : ℝ) (D : SiteData Site) (U V : Finset Site)
    (hVU : V ⊆ U) (j : ℕ) (φ : Field) :
    dataLocalEnergy g (lowerMass D V j) U φ =
      dataLocalEnergy g D U φ - (j : ℝ) * ∑ x ∈ V, φ x ^ 2 := by
  have hfilter : U.filter (· ∈ V) = V := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hVU hx, hx⟩⟩
  have hsum : (∑ x ∈ V, (j : ℝ) * φ x ^ 2) =
      ∑ x ∈ U, if x ∈ V then (j : ℝ) * φ x ^ 2 else 0 := by
    conv_lhs => rw [← hfilter, Finset.sum_filter]
  have hb (x : Site) (k : Fin 4) :
      bondEnergy (lowerMass D V j) φ x k = bondEnergy D φ x k := rfl
  rw [Finset.mul_sum, hsum]
  unfold dataLocalEnergy
  simp only [hb]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ V <;> simp only [lowerMass, hx, ite_true, ite_false] <;> ring

private theorem weight_lowerMass_mul (g : ℝ) (D : SiteData Site) (U V : Finset Site)
    (hVU : V ⊆ U) (η : Field) (j k : ℕ) (z : U → ℝ) :
    dataWeight g (lowerMass D V j) U η z * squareWeight V k (glue U z η) =
      dataWeight g (lowerMass D V (j + k)) U η z := by
  unfold dataWeight squareWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    lowerMass_energy _ _ _ _ hVU, lowerMass_energy _ _ _ _ hVU, Nat.cast_add]
  congr 2
  ring

private theorem lintegral_squareWeight (g : ℝ) (D : SiteData Site) (U V : Finset Site)
    (hVU : V ⊆ U) (η : Field) (j k : ℕ) :
    let Z := fun n => ∫⁻ z, dataWeight g (lowerMass D V n) U η z
    (∫⁻ φ, squareWeight V k φ ∂dataSpecification g (lowerMass D V j) U η) =
      (Z j)⁻¹ * Z (j + k) := by
  dsimp only
  unfold dataSpecification
  have htest : Measurable (fun z : U → ℝ => squareWeight V k (glue U z η)) :=
    (measurable_squareWeight V k).comp (measurable_glue U η)
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map (measurable_squareWeight V k) (measurable_glue U η),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weight g _ U η) htest]
  simp only [Pi.mul_apply, weight_lowerMass_mul _ _ _ _ hVU]

private theorem lowerMass_zero (D : SiteData Site) (V : Finset Site) :
    lowerMass D V 0 = D := by
  unfold lowerMass
  simp only [Nat.cast_zero, mul_zero, ite_self, sub_zero]

/-- At every nonnegative integer coefficient, the quadratic exponential is
controlled by repeated applications of the unit-coefficient bound at lowered masses. -/
public theorem local_exponential_moment (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g)
    (lam h : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ (U V : Finset Site), V ⊆ U → ∀ (ρ : ℝ) (η : Field),
      ExteriorBoundedBy U η ρ →
      (∫⁻ φ, ENNReal.ofReal (Real.exp ((N : ℝ) * ∑ x ∈ V, φ x ^ 2))
          ∂specification g lam h U η) ≤
        ENNReal.ofReal (Real.exp ((N : ℝ) *
          (C * V.card + ρ ^ 2 * ∑ x ∈ V, (2⁻¹ : ℝ) ^ distToExterior U x))) := by
  let Ω := Set.Icc (lam - 2 * (N : ℝ), h) (lam, h)
  obtain ⟨C, hfinite, -⟩ := hm g hg Ω isCompact_Icc
  refine ⟨C, ?_⟩
  intro U V hVU ρ η hη
  let D : SiteData Site := SiteData.uniform lam h
  let Z := fun j => ∫⁻ z, dataWeight g (lowerMass D V j) U η z
  let A := C * V.card + ρ ^ 2 * ∑ x ∈ V, (2⁻¹ : ℝ) ^ distToExterior U x
  let B := ENNReal.ofReal (Real.exp A)
  have hD (j : ℕ) (hj : j ≤ N) : (lowerMass D V j).IsIn Ω := by
    refine ⟨fun x => ?_, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    change (lam - (if x ∈ V then 2 * (j : ℝ) else 0), h) ∈ Ω
    change ((lam - 2 * (N : ℝ) ≤ _ ∧ h ≤ h) ∧ (_ ≤ lam ∧ h ≤ h))
    split <;> exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
  have hdata (j : ℕ) (hj : j ≤ N) := hfinite _ (hD j hj) U V hVU ρ η hη
  have hZ (j : ℕ) (hj : j ≤ N) : Z j ≠ 0 ∧ Z j ≠ ⊤ := by
    have hp := (hdata j hj).1.measure_univ
    unfold dataSpecification at hp
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η)
      MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hp
    change (Z j)⁻¹ * Z j = 1 at hp
    constructor <;> intro he <;> simp [he] at hp
  have hstep (j : ℕ) (hj : j < N) : Z (j + 1) ≤ Z j * B := by
    have hb : (∫⁻ φ, squareWeight V 1 φ ∂dataSpecification g (lowerMass D V j) U η) ≤ B := by
      simpa only [squareWeight, Nat.cast_one, one_mul] using (hdata j hj.le).2
    rw [lintegral_squareWeight _ _ _ _ hVU] at hb
    change (Z j)⁻¹ * Z (j + 1) ≤ B at hb
    have h : Z j * ((Z j)⁻¹ * Z (j + 1)) ≤ Z j * B := by gcongr
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (hZ j hj.le).1 (hZ j hj.le).2, one_mul] at h
  have hzle (j : ℕ) (hj : j ≤ N) : Z j ≤ Z 0 * B ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, ← mul_assoc]
        exact (hstep j (by omega)).trans (by gcongr; exact ih (by omega))
  rw [← dataSpecification_uniform]
  change (∫⁻ φ, squareWeight V N φ ∂dataSpecification g D U η) ≤ _
  rw [← lowerMass_zero D V, lintegral_squareWeight _ _ _ _ hVU, zero_add]
  change (Z 0)⁻¹ * Z N ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * A))
  rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  change (Z 0)⁻¹ * Z N ≤ B ^ N
  calc
    (Z 0)⁻¹ * Z N ≤ (Z 0)⁻¹ * (Z 0 * B ^ N) := by gcongr; exact hzle N le_rfl
    _ ≤ B ^ N := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (hZ 0 (Nat.zero_le N)).1
        (hZ 0 (Nat.zero_le N)).2, one_mul]

end Phi44.Proofs.GPPSLimit
