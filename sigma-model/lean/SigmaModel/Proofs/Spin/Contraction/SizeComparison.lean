module

public import SigmaModel.Proofs.Spin.Contraction.WeightedNoise
public import SigmaModel.Proofs.Spin.Contraction.TiltMoments
public import SigmaModel.Proofs.Spin.Contraction.PeriodWeights

/-!
# Input size comparison for SpinCentredContraction

L3445–L3448. A quadratic chord bound on the deterministic means,
together with a weighted fluctuation maximum, gives the input size
moment with the factor two.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory
open scoped ENNReal

private theorem size_read {S : Finset Lattice} {n : ℕ} (o : S) (q : Config S n)
    {b J A η : ℝ} (hg : 0 < spinNoise b) (hJ : 0 < J) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hq : ∀ y : S, y ≠ o → ‖(q y : Amb n) - q o‖ ≤
      (A + η) * (J * spinNoise b * euclNorm (y.1 - o.1) ^ 2)) :
    (spinSize o b J q).toReal ≤ 1 + A + η := by
  have h : spinSize o b J q ≤ ENNReal.ofReal (1 + (A + η)) := by
    rw [spinSize, ENNReal.ofReal_add zero_le_one (add_nonneg hA hη), ENNReal.ofReal_one]
    refine add_le_add le_rfl ?_
    refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
    have hD : 0 < euclNorm (y.1.1 - o.1) := by
      have he : y.1.1 - o.1 ≠ 0 := fun h => y.2 (Subtype.ext (sub_eq_zero.mp h))
      have hh : ‖y.1.1 - o.1‖ ≤ euclNorm (y.1.1 - o.1) :=
        (pi_norm_le_iff_of_nonneg (ObsTorus.euclNorm_nonneg _)).2 fun i => by
          rw [Int.norm_eq_abs]
          exact ObsTorus.coord_abs_le _ _
      exact (norm_pos_iff.mpr he).trans_le hh
    exact (div_le_iff₀ (by positivity)).2 (hq y.1 y.2)
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + (A + η))] at H
  linarith only [H]

/-- The weighted maximum is measurable on configurations. -/
theorem spinSize_measurable {S : Finset Lattice} {n : ℕ} (o : S) (b J : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (q : Ω → Config S n)
    (hq : ∀ y, Measurable (fun z => (q z y : Amb n))) :
    Measurable (fun z => (spinSize o b J (q z)).toReal) := by
  unfold spinSize
  apply Measurable.ennreal_toReal
  have h : Measurable (fun z : Ω => ⨆ y : {y : S // y ≠ o}, ENNReal.ofReal
      (‖(q z y.1 : Amb n) - q z o‖ / (J * spinNoise b * euclNorm (y.1.1 - o.1) ^ 2))) :=
    Measurable.iSup fun y => (((hq y.1).sub (hq o)).norm.div_const _).ennreal_ofReal
  exact measurable_const.add h

/-- Input size moments follow from a deterministic size plus the weighted noise. -/
theorem conditional_size_moment (p : ℕ) (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {S : Finset Lattice} {n : ℕ}
      (o : S) (b J A : ℝ)
      (_hg : 0 < spinNoise b) (_hJ : J₀ ≤ J) (_hA : 1 ≤ A)
      (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → Config S n) (f : S → Ω → ℝ),
      (∀ y, Measurable (fun z => (q z y : Amb n))) →
      (∀ y, Measurable (f y)) → (∀ y z, 0 ≤ f y z) →
      (∀ y, Integrable (fun z => f y z ^ p) μ ∧ ∫ z, f y z ^ p ∂μ ≤ C) →
      (∀ y : S, y ≠ o → ∀ z, ‖(q z y : Amb n) - q z o‖ ≤
        (A - 1) * (J * spinNoise b * euclNorm (y.1 - o.1) ^ 2) + spinNoise b * f y z) →
      let a := fun z => (spinSize o b J (q z)).toReal
      Integrable (fun z => a z ^ p) μ ∧ (∫ z, a z ^ p ∂μ) ≤ (2 * A) ^ p := by
  obtain ⟨B, hB, hnoise⟩ := weighted_noise_moment p hp hC
  let J₀ := B + 1
  have hJ₀ : 1 ≤ J₀ := by dsimp only [J₀]; linarith
  refine ⟨J₀, hJ₀, ?_⟩
  intro Ω _ S n o b J A hg hJ hA μ _ q f hq hf hf₀ hfm hch a
  have hJ' : 1 ≤ J := hJ₀.trans hJ
  have hJp : 0 < J := zero_lt_one.trans_le hJ'
  obtain ⟨hη, hηi, hηB⟩ := hnoise o μ f hf hf₀ hfm
  let η := fun z => (⨆ y : {y : S // y ≠ o},
    ENNReal.ofReal (f y.1 z / euclNorm (y.1.1 - o.1) ^ 2)).toReal
  let δ := fun z => η z / J
  have hδi : Integrable (fun z => δ z ^ p) μ := by
    change Integrable (fun z => (η z / J) ^ p) μ
    simp_rw [div_pow, div_eq_mul_inv]
    exact hηi.mul_const _
  have hδB : (∫ z, δ z ^ p ∂μ) ≤ A ^ p := by
    dsimp only [δ]
    simp_rw [div_pow, div_eq_mul_inv]
    rw [integral_mul_const, ← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos hJp _)).2
    have hBJ : B ≤ J := by dsimp only [J₀] at hJ; linarith
    exact hηB.trans (hBJ.trans ((le_self_pow₀ hJ' (by omega : p ≠ 0)).trans
      (le_mul_of_one_le_left (pow_nonneg hJp.le _) (one_le_pow₀ hA))))
  have hsize (z : Ω) : a z ≤ A + δ z := by
    have h := size_read o (q z) (η := δ z) hg hJp (sub_nonneg.mpr hA)
      (div_nonneg ENNReal.toReal_nonneg hJp.le) ?_
    · linarith only [h]
    · intro y hy
      let I := {y : S // y ≠ o}
      let d := euclNorm (y.1 - o.1) ^ 2
      have hfin : (⨆ y : I, ENNReal.ofReal
        (f y.1 z / euclNorm (y.1.1 - o.1) ^ 2)) ≠ ⊤ :=
        iSup_ne_top fun _ => ENNReal.ofReal_ne_top
      have hpos : 0 < d := by
        have hn : ‖y.1 - o.1‖ ≤ euclNorm (y.1 - o.1) :=
          (pi_norm_le_iff_of_nonneg (ObsTorus.euclNorm_nonneg _)).2 fun i => by
            rw [Int.norm_eq_abs]
            exact ObsTorus.coord_abs_le _ _
        exact pow_pos ((norm_pos_iff.mpr (fun h =>
          hy (Subtype.ext (sub_eq_zero.mp h)))).trans_le hn) _
      have hle : f y z / d ≤ η z := by
        have H := ENNReal.toReal_mono hfin
          (le_iSup (fun y : I => ENNReal.ofReal
            (f y.1 z / euclNorm (y.1.1 - o.1) ^ 2)) ⟨y, hy⟩)
        change (ENNReal.ofReal (f y z / d)).toReal ≤ η z at H
        rw [ENNReal.toReal_ofReal (div_nonneg (hf₀ y z) hpos.le)] at H
        exact H
      have hfd := (div_le_iff₀ hpos).1 hle
      refine (hch y hy z).trans ?_
      dsimp only [δ, d]
      calc
        _ ≤ (A - 1) * (J * spinNoise b * euclNorm (y.1 - o.1) ^ 2) +
            spinNoise b * (η z * euclNorm (y.1 - o.1) ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hfd hg.le)
        _ = _ := by field_simp
  exact additive_deviation_moment μ (by omega : p ≠ 0) (zero_le_one.trans hA) a δ
    (spinSize_measurable o b J q hq).aestronglyMeasurable hδi
    (ae_of_all μ fun z => ⟨ENNReal.toReal_nonneg,
      div_nonneg ENNReal.toReal_nonneg hJp.le, hsize z⟩) hδB

end SigmaModel.SpinContraction
