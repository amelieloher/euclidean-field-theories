module

public import Phi44.Statements.S9.GibbsMoments
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Tilted

/-! # Changing finitely many bonds of a zero-exterior Gibbs law -/

open MeasureTheory
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit

/-- The zero-field site data with a constant mass and a specified table of
nearest-neighbour couplings. -/
@[expose] public def freeBondData (lam : ℝ) (b : Site → Fin 4 → ℝ) : SiteData Site :=
  ⟨fun _ => lam, fun _ => 0, b⟩

/-- The logarithm of the density factor for changing the indicated bonds.
Only the terms anchored in the volume matter at zero exterior spins. -/
@[expose] public noncomputable def bondLogTilt (U : Finset Site) (b b' : Site → Fin 4 → ℝ)
    (φ : Field) : ℝ :=
  ∑ x ∈ U, ∑ k : Fin 4, (b' x k - b x k) * φ x * φ (x + unitVec k)

public theorem continuous_bondLogTilt (U : Finset Site) (b b' : Site → Fin 4 → ℝ) :
    Continuous (bondLogTilt U b b') := by
  unfold bondLogTilt
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_apply x)).mul (continuous_apply (x + unitVec k))

private theorem zero_exterior_energy_tilt (g lam : ℝ) (U : Finset Site)
    (b b' : Site → Fin 4 → ℝ) (φ : Field) (hφ : ∀ x ∉ U, φ x = 0) :
    -dataLocalEnergy g (freeBondData lam b') U φ =
      -dataLocalEnergy g (freeBondData lam b) U φ + bondLogTilt U b b' φ := by
  have hh (x : Site) (k : Fin 4) :
      (if x - unitVec k ∈ U then 0 else bondEnergy (freeBondData lam b') φ (x - unitVec k) k) =
        if x - unitVec k ∈ U then 0 else bondEnergy (freeBondData lam b) φ (x - unitVec k) k := by
    by_cases hx : x - unitVec k ∈ U
    · simp [hx]
    · simp [hx, bondEnergy, hφ _ hx]
  have hb (x : Site) (k : Fin 4) :
      bondEnergy (freeBondData lam b') φ x k =
        bondEnergy (freeBondData lam b) φ x k - (b' x k - b x k) * φ x * φ (x + unitVec k) := by
    simp only [bondEnergy, freeBondData]
    ring
  have H (x : Site) :
      (∑ k, (bondEnergy (freeBondData lam b') φ x k +
        if x - unitVec k ∈ U then 0 else bondEnergy (freeBondData lam b') φ (x - unitVec k) k)) =
      (∑ k, (bondEnergy (freeBondData lam b) φ x k +
        if x - unitVec k ∈ U then 0 else bondEnergy (freeBondData lam b) φ (x - unitVec k) k)) -
        ∑ k, (b' x k - b x k) * φ x * φ (x + unitVec k) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hb, hh]
    ring
  have H' : dataLocalEnergy g (freeBondData lam b') U φ =
      dataLocalEnergy g (freeBondData lam b) U φ - bondLogTilt U b b' φ := by
    unfold dataLocalEnergy bondLogTilt
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [H]
    simp only [freeBondData]
    ring
  linarith only [H']

private theorem data_weight_bond_tilt (g lam : ℝ) (U : Finset Site)
    (b b' : Site → Fin 4 → ℝ) (z : U → ℝ) :
    dataWeight g (freeBondData lam b') U 0 z =
      dataWeight g (freeBondData lam b) U 0 z *
        ENNReal.ofReal (Real.exp (bondLogTilt U b b' (glue U z 0))) := by
  unfold dataWeight
  rw [zero_exterior_energy_tilt g lam U b b' (glue U z 0)
    (fun x hx => by simp only [glue, dite_eq_right hx, Pi.zero_apply]),
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

public theorem measurable_dataWeight_zero (g lam : ℝ) (U : Finset Site) (b : Site → Fin 4 → ℝ) :
    Measurable (dataWeight g (freeBondData lam b) U 0) := by
  have h (x : Site) : Continuous (fun z : U → ℝ => glue U z 0 x) := by
    by_cases hx : x ∈ U
    · simpa only [glue, dite_eq_left hx] using (continuous_apply (⟨x, hx⟩ : U))
    · simp only [glue, dite_eq_right hx, Pi.zero_apply]
      exact continuous_const
  have hm (x : Site) (k : Fin 4) :
      Continuous (fun z : U → ℝ => bondEnergy (freeBondData lam b) (glue U z 0) x k) := by
    unfold bondEnergy
    exact ((((h _).pow 2).add ((h x).pow 2)).div_const _).sub
      ((continuous_const.mul (h x)).mul (h _))
  have hs : Continuous (fun z : U → ℝ => dataLocalEnergy g (freeBondData lam b) U (glue U z 0)) := by
    unfold dataLocalEnergy
    apply continuous_finsetSum
    intro x _
    apply Continuous.sub
    · apply Continuous.add
      · apply Continuous.add
        · apply continuous_finsetSum
          intro k _
          apply (hm x k).add
          by_cases hx : x - unitVec k ∈ U
          · simp only [ite_eq_left hx]
            exact continuous_const
          · simp only [ite_eq_right hx]
            exact hm _ _
        · exact continuous_const.mul ((h x).pow 2)
      · exact continuous_const.mul ((h x).pow 4)
    · exact continuous_const.mul (h x)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hs.neg.measurable)

public theorem data_zero_lintegral (g lam : ℝ) (U : Finset Site)
    (b : Site → Fin 4 → ℝ) {f : Field → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ φ, f φ ∂dataSpecification g (freeBondData lam b) U 0) =
      (∫⁻ z, dataWeight g (freeBondData lam b) U 0 z)⁻¹ *
        ∫⁻ z, dataWeight g (freeBondData lam b) U 0 z * f (glue U z 0) := by
  unfold dataSpecification
  have hh := lintegral_withDensity_eq_lintegral_mul volume (measurable_dataWeight_zero g lam U b)
    (hf.comp (measurable_glue U 0))
  simp only [Function.comp_apply, Pi.mul_apply] at hh
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (measurable_glue U 0), hh]

/-- The normalization in the finite Gibbs law with changed bond couplings
is the mean of the exponential of the energy difference under the
original law. This identity includes zero and positive observables. -/
public theorem free_bond_tilt_lintegral (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (U : Finset Site)
    (b b' : Site → Fin 4 → ℝ) (hb : ∀ x k, b x k ∈ Set.Icc (0 : ℝ) 1)
    (f : Field → ℝ≥0∞) (hf : Measurable f) :
    let P := dataSpecification g (freeBondData lam b) U 0
    let P' := dataSpecification g (freeBondData lam b') U 0
    let w (φ : Field) := ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ))
    (∫⁻ φ, f φ ∂P') = (∫⁻ φ, w φ ∂P)⁻¹ * (∫⁻ φ, w φ * f φ ∂P) := by
  intro P P' w
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (continuous_bondLogTilt U b b').measurable)
  obtain ⟨_, hm', _, _, _⟩ := hm g hg {(lam, (0 : ℝ))} isCompact_singleton
  have hb' : (freeBondData lam b).IsIn {(lam, (0 : ℝ))} :=
    ⟨fun _ => Set.mem_singleton _, hb⟩
  have hprob := (hm' (freeBondData lam b) hb' U ∅ (Finset.empty_subset _) 0 0
    (fun _ _ => by simp)).1
  let Z := ∫⁻ z, dataWeight g (freeBondData lam b) U 0 z
  let Z' := ∫⁻ z, dataWeight g (freeBondData lam b') U 0 z
  have hZ : Z⁻¹ * Z = 1 := by
    have hh := data_zero_lintegral g lam U b (measurable_const (a := (1 : ℝ≥0∞)))
    simpa only [lintegral_const, hprob.measure_univ, mul_one, Z] using hh.symm
  have h0 : Z ≠ 0 := by intro h; simp [h] at hZ
  have htop : Z ≠ ⊤ := by intro h; simp [h] at hZ
  have h1 : Z * Z⁻¹ = 1 := (mul_comm Z Z⁻¹).trans hZ
  have hmass : (∫⁻ φ, w φ ∂P) = Z⁻¹ * Z' := by
    change (∫⁻ φ, w φ ∂dataSpecification g (freeBondData lam b) U 0) = _
    rw [data_zero_lintegral g lam U b hw]
    simp only [w, ← data_weight_bond_tilt g lam U b b', Z, Z']
  change (∫⁻ φ, f φ ∂dataSpecification g (freeBondData lam b') U 0) = _
  rw [data_zero_lintegral g lam U b' hf, hmass]
  have ht := data_zero_lintegral g lam U b (hw.mul hf)
  change (∫⁻ φ, w φ * f φ ∂P) =
    Z⁻¹ * (∫⁻ z, dataWeight g (freeBondData lam b) U 0 z * (w (glue U z 0) * f (glue U z 0))) at ht
  simp_rw [← mul_assoc, w, ← data_weight_bond_tilt g lam U b b'] at ht
  rw [ht, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr htop))
    (Or.inl (ENNReal.inv_ne_top.mpr h0)), inv_inv]
  let I := ∫⁻ z, dataWeight g (freeBondData lam b') U 0 z * f (glue U z 0)
  change Z'⁻¹ * I = (Z * Z'⁻¹) * (Z⁻¹ * I)
  calc
    _ = (Z * Z⁻¹) * (Z'⁻¹ * I) := by rw [h1, one_mul]
    _ = _ := by ac_rfl

/-- The normalized real exponential tilt agrees with the Gibbs law
after changing the bond couplings. The exponential integrability
premise is used to identify its real and nonnegative normalizers. -/
public theorem free_bond_tilt_eq (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (U : Finset Site)
    (b b' : Site → Fin 4 → ℝ) (hb : ∀ x k, b x k ∈ Set.Icc (0 : ℝ) 1)
    (hi : Integrable (fun φ => Real.exp (bondLogTilt U b b' φ))
      (dataSpecification g (freeBondData lam b) U 0))
    (hpos : 0 < ∫ φ, Real.exp (bondLogTilt U b b' φ) ∂dataSpecification g (freeBondData lam b) U 0) :
    dataSpecification g (freeBondData lam b') U 0 =
      (dataSpecification g (freeBondData lam b) U 0).tilted (bondLogTilt U b b') := by
  let P := dataSpecification g (freeBondData lam b) U 0
  let Z := ∫ φ, Real.exp (bondLogTilt U b b' φ) ∂P
  apply Measure.ext_of_lintegral
  intro f hf
  rw [free_bond_tilt_lintegral hm hg lam U b b' hb f hf, lintegral_tilted]
  have hZ : (∫⁻ φ, ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ)) ∂P) = ENNReal.ofReal Z :=
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)).symm
  change (∫⁻ φ, ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ)) ∂P)⁻¹ *
    (∫⁻ φ, ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ)) * f φ ∂P) =
    ∫⁻ φ, ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ) / Z) * f φ ∂P
  have hwf : Measurable (fun φ => ENNReal.ofReal (Real.exp (bondLogTilt U b b' φ)) * f φ) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (continuous_bondLogTilt U b b').measurable)).mul hf
  rw [hZ, ← lintegral_const_mul _ hwf]
  apply lintegral_congr fun φ => ?_
  rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
  ac_rfl

end Phi44.Proofs.GPPSLimit
