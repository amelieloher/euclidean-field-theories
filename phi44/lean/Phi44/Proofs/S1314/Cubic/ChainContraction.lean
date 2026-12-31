module

public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Integrating the reverse-chain estimates

The reverse kernel preserves the marginal at each step by chain
consistency. Conditional averaging contracts the squared (L^2) norm.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

private theorem cubic_measurable_castField {n m : ℕ} (h : n = m) :
    Measurable (castField h : TorusField n → TorusField m) := by
  subst m
  exact measurable_id

private theorem cubic_measurable_tilt {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) :
    Measurable (fun y => μ.tilted fun x => V (x, y)) := by
  let Z (y : Y) := ∫ x, Real.exp (V (x, y)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_left'.measurable
  let w (p : X × Y) := ENNReal.ofReal (Real.exp (V p) / Z p.2)
  have hw : Measurable w := (hV.exp.div (hZ.comp measurable_snd)).ennreal_ofReal
  rw [Measure.measurable_measure]
  intro s hs
  convert (hw.indicator (measurable_fst hs)).lintegral_prod_left' (μ := μ) using 1
  funext y
  rw [Measure.tilted, withDensity_apply _ hs, ← lintegral_indicator hs]
  rfl

private theorem cubic_measurable_stepLaw (C : ObservationChain) (e : ℕ) (h : e ≤ C.M)
    (hH : ∀ j ≤ C.M, Measurable (C.H j)) :
    Measurable (C.stepLaw e h) := by
  cases e with
  | zero =>
    change Measurable (fun ψ : TorusField (C.side 0) =>
      (volume : Measure (TorusField (C.side 0))).tilted (fun φ => -spinPotential (C.side 0) C.mass C.g ψ φ))
    refine cubic_measurable_tilt _ (fun p => -spinPotential (C.side 0) C.mass C.g p.2 p.1) ?_
    unfold spinPotential
    fun_prop
  | succ j =>
    have hj : j < C.M := Nat.lt_of_succ_le h
    let V := C.stepEnergy j hj
    have hV : Measurable V := (hH j hj.le).comp (cubic_measurable_castField _)
    change Measurable (fun ψ : TorusField (C.side (j + 1)) =>
      ((volume : Measure (TorusField (C.b * C.side (j + 1)))).tilted
        (fun φ => -conditionalPotential C.b V ψ φ)).map (castField (C.side_step j hj).symm))
    apply (Measure.measurable_map _ (cubic_measurable_castField _)).comp
    refine cubic_measurable_tilt _ (fun p => -conditionalPotential C.b V p.2 p.1) ?_
    unfold conditionalPotential Matrix.mulVec dotProduct
    fun_prop

private theorem cubic_stepLaw_mass_le (C : ObservationChain) (e : ℕ) (h : e ≤ C.M)
    (ψ : TorusField (C.extSide (e + 1))) :
    C.stepLaw e h ψ Set.univ ≤ 1 := by
  cases e with
  | zero =>
    change ((volume : Measure (TorusField (C.side 0))).tilted
      (fun φ => -spinPotential (C.side 0) C.mass C.g ψ φ)) Set.univ ≤ 1
    exact prob_le_one
  | succ j =>
    change ((conditionalLaw C.b (C.stepEnergy j (Nat.lt_of_succ_le h)) ψ).map
      (castField (C.side_step j (Nat.lt_of_succ_le h)).symm)) Set.univ ≤ 1
    rw [Measure.map_apply (cubic_measurable_castField _) MeasurableSet.univ, Set.preimage_univ]
    unfold conditionalLaw gibbsLaw
    exact prob_le_one

private theorem cubic_measurable_pair_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Y → Measure X) (hκ : Measurable κ) (hmass : ∀ y, κ y Set.univ ≤ 1) :
    Measurable (fun y => (κ y).map fun x => (x, y)) := by
  rw [Measure.measurable_measure]
  intro s hs
  have hf : Measurable (fun p : X × Y => s.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hs
  let K : Kernel Y X := ⟨κ, hκ⟩
  let : IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, hmass⟩
  convert hf.lintegral_kernel_prod_left' (κ := K) using 1
  funext y
  rw [Measure.map_apply measurable_prodMk_right hs, ← setLIntegral_one, ← lintegral_indicator (measurable_prodMk_right hs)]
  rfl

private theorem cubic_measurable_stepForward_pair (C : ObservationChain) (e : ℕ) (h : e ≤ C.M) :
    Measurable (fun φ => (C.stepForward e h φ).map fun ψ => (φ, ψ)) := by
  let ν := multivariateGaussian 0 (C.noiseCov e)
  let f : TorusField (C.extSide e) × EuclideanSpace ℝ (TorusSite (C.extSide (e + 1))) →
      TorusField (C.extSide e) × TorusField (C.extSide (e + 1)) :=
    fun p => (p.1, C.stepMean e h *ᵥ p.1 + WithLp.ofLp p.2)
  have hf : Measurable f := by
    refine measurable_fst.prodMk ?_
    refine Measurable.add ?_ ((WithLp.measurable_ofLp _ _).comp measurable_snd)
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hm : Measurable (fun φ => ν.map fun z => f (φ, z)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
    funext φ
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  convert hm using 1
  funext φ
  change (ν.map fun z => C.stepMean e h *ᵥ φ + WithLp.ofLp z).map (fun ψ => (φ, ψ)) = _
  rw [Measure.map_map measurable_prodMk_left]
  · rfl
  · exact measurable_const.add (WithLp.measurable_ofLp _ _)

private theorem cubic_bind_stepLaw (C : ObservationChain)
    (hH : ∀ j ≤ C.M, Measurable (C.H j)) (e : ℕ) (h : e ≤ C.M)
    (hcons : (C.extLaw e).bind (fun φ => (C.stepForward e h φ).map fun ψ => (φ, ψ)) =
      (C.extLaw (e + 1)).bind (fun ψ => (C.stepLaw e h ψ).map fun φ => (φ, ψ))) :
    (C.extLaw (e + 1)).bind (C.stepLaw e h) = C.extLaw e := by
  ext s hs
  have hs' : MeasurableSet (Prod.fst ⁻¹' s :
      Set (TorusField (C.extSide e) × TorusField (C.extSide (e + 1)))) := measurable_fst hs
  rw [Measure.bind_apply hs (cubic_measurable_stepLaw C e h hH).aemeasurable]
  have hrev ψ : C.stepLaw e h ψ s =
      ((C.stepLaw e h ψ).map fun φ => (φ, ψ)) (Prod.fst ⁻¹' s) := by
    rw [Measure.map_apply measurable_prodMk_right hs']
    rfl
  simp_rw [hrev]
  rw [← Measure.bind_apply hs' (cubic_measurable_pair_right _ (cubic_measurable_stepLaw C e h hH)
      (cubic_stepLaw_mass_le C e h)).aemeasurable,
    ← hcons, Measure.bind_apply hs' (cubic_measurable_stepForward_pair C e h).aemeasurable]
  have hfwd φ : ((C.stepForward e h φ).map fun ψ => (φ, ψ)) (Prod.fst ⁻¹' s) =
      s.indicator 1 φ := by
    have : IsProbabilityMeasure (C.stepForward e h φ) := by unfold ObservationChain.stepForward; infer_instance
    rw [Measure.map_apply measurable_prodMk_left hs']
    by_cases hφ : φ ∈ s
    · simp [Set.preimage, hφ]
    · simp [Set.preimage, hφ]
  simp_rw [hfwd]
  rw [lintegral_indicator hs, Pi.one_def, setLIntegral_const, one_mul]

private theorem cubic_enorm_integral_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hmass : μ Set.univ ≤ 1) (F : X → ℂ) (hF : AEMeasurable F μ) :
    ‖∫ x, F x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh hF.enorm
    ((measurable_const : Measurable (fun _ : X => (1 : ℝ≥0∞))).aemeasurable)
  simp only [Pi.mul_def, mul_one, lintegral_const, ENNReal.rpow_ofNat, one_pow, one_mul] at he
  have hpow : (μ Set.univ) ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hmass (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hnorm := (enorm_integral_le_lintegral_enorm F).trans (he.trans (mul_le_of_le_one_right' hpow))
  calc
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' hnorm 2
    _ = _ := by
      rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
      norm_num

private theorem cubic_kernel_contraction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (κ : Y → Measure X) (hκ : Measurable κ) (hmass : ∀ y, κ y Set.univ ≤ 1)
    (F : X → ℂ) (hF : MemLp F 2 (ν.bind κ)) :
    MemLp (fun y => ∫ x, F x ∂κ y) 2 ν ∧
      (∫⁻ y, ‖∫ x, F x ∂κ y‖ₑ ^ 2 ∂ν) ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ := by
  let K : Kernel Y X := ⟨κ, hκ⟩
  have hFs := hF.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y => ∫ x, F x ∂κ y) ν := by
    refine ⟨(fun y => ∫ x, hFs.mk F x ∂K y), hFs.stronglyMeasurable_mk.integral_kernel, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_bind hκ.aemeasurable hFs.ae_eq_mk] with y hy
    exact integral_congr_ae hy
  have hfinite : (∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hF.eLpNorm_lt_top
  have hbind := Measure.lintegral_bind hκ.aemeasurable (hFs.aemeasurable.enorm.pow_const (2 : ℕ))
  have hinner : ∀ᵐ y ∂ν, MemLp F 2 (κ y) := by
    have H := ae_lt_top' (μ := ν)
      ((Measure.aemeasurable_lintegral (hFs.aemeasurable.enorm.pow_const (2 : ℕ))).comp_aemeasurable
        hκ.aemeasurable) (hbind ▸ hfinite).ne
    filter_upwards [hκ.aemeasurable.ae_of_bind hFs.aemeasurable, H] with y hy hfin
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hy.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hsq : (∫⁻ y, ‖∫ x, F x ∂κ y‖ₑ ^ 2 ∂ν) ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ := by
    rw [hbind]
    apply lintegral_mono_ae
    filter_upwards [hinner] with y hy
    exact cubic_enorm_integral_sq_le (κ y) (hmass y) F hy.aestronglyMeasurable.aemeasurable
  refine ⟨?_, hsq⟩
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hsq.trans_lt hfinite).ne

/-- Iterated scalar reverse conditional expectation contracts the norm
and stays in `L²`. Each Bochner integral is taken on an almost-everywhere
integrable slice, since its integrand is in `L²` of the mixed law. -/
public theorem cubic_condExpUp_contraction (C : ObservationChain)
    (hH : ∀ j ≤ C.M, Measurable (C.H j))
    (hcons : ∀ (k : ℕ) (hk : k ≤ C.M),
      (C.extLaw k).bind (fun φ => (C.stepForward k hk φ).map fun ψ => (φ, ψ)) =
      (C.extLaw (k + 1)).bind (fun ψ => (C.stepLaw k hk ψ).map fun φ => (φ, ψ)))
    (e d : ℕ) (h : e + d ≤ C.M + 1) (F : TorusField (C.extSide e) → ℂ)
    (hF : MemLp F 2 (C.extLaw e)) :
    MemLp (C.condExpUp e d h F) 2 (C.extLaw (e + d)) ∧
      sqNorm (C.extLaw (e + d)) (C.condExpUp e d h F) ≤ sqNorm (C.extLaw e) F := by
  induction d with
  | zero => exact ⟨hF, le_rfl⟩
  | succ d ih =>
    have h₁ : e + d ≤ C.M + 1 := by omega
    have h₂ : e + d ≤ C.M := by omega
    obtain ⟨hm, hi⟩ := ih h₁
    have hK := cubic_measurable_stepLaw C (e + d) h₂ hH
    have hb := cubic_bind_stepLaw C hH (e + d) h₂ (hcons _ h₂)
    have hstep := cubic_kernel_contraction (C.extLaw (e + d + 1))
      (C.stepLaw (e + d) h₂) hK (cubic_stepLaw_mass_le C _ h₂)
      (C.condExpUp e d h₁ F) (hb.symm ▸ hm)
    refine ⟨hstep.1, ?_⟩
    rw [hb] at hstep
    exact hstep.2.trans hi

private theorem cubic_measurable_flowEnergy (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (j : ℕ) : Measurable (flowEnergy b Q M mass g j) := by
  induction j with
  | zero =>
    change Measurable (firstEnergy (levelSide Q b M 0) mass g)
    have hsite : Measurable (singleSitePotential mass g) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    unfold firstEnergy Matrix.mulVec dotProduct
    fun_prop
  | succ j ih =>
    by_cases hj : j + 1 ≤ M
    · rw [flowEnergy_succ _ _ _ _ _ _ hj, stepEnergy_eq _ _ _ _ _ _ hj]
      have htransport {n m : ℕ} (h : n = m) (H : TorusField n → ℝ) (hH : Measurable H) :
          Measurable (transportEnergy h H) := by
        subst m
        exact hH
      let V := transportEnergy (levelSide_succ Q b M j hj) (flowEnergy b Q M mass g j)
      have hV : Measurable V := htransport _ _ ih
      let n := levelSide Q b M (j + 1)
      have hm : Measurable (fun p : TorusField (b * n) × TorusField n =>
          Real.exp (-V p.1 - 1 / 2 * ∑ y, ((blockAvg b n *ᵥ p.1) y - p.2 y) ^ 2)) := by
        unfold Matrix.mulVec dotProduct
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    · rw [flowEnergy, dite_eq_right hj]
      exact measurable_const

private theorem cubic_castField_embedding {n m : ℕ} (h : n = m) :
    MeasurableEmbedding (castField h : TorusField n → TorusField m) := by
  subst m
  exact MeasurableEmbedding.id

private theorem cubic_extLaw_cast (C : ObservationChain) {e d : ℕ} (h : e = d) :
    (C.extLaw e).map (castField (congrArg C.extSide h)) = C.extLaw d := by
  subst d
  exact Measure.map_id

/-- Scalar prediction from the spins is a contraction at every tuned
level. The marginal identity holds already at any positive coupling. -/
public theorem cubic_spinsTo_contraction (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (F : TorusField (levelSide Q b M 0) → ℂ) (hF : MemLp F 2 (spinLaw b Q M mass g)) :
    MemLp ((depthChain b Q M mass g).spinsTo j hj F) 2 (levelLaw b Q M mass g j) ∧
      sqNorm (levelLaw b Q M mass g j) ((depthChain b Q M mass g).spinsTo j hj F) ≤
        sqNorm (spinLaw b Q M mass g) F := by
  let C := depthChain b Q M mass g
  have hh : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  have h := cubic_condExpUp_contraction C (fun k _ => cubic_measurable_flowEnergy b Q M mass g k)
    (hcons b Q M mass g hg) 0 (j + 1) hh F hF
  let f := C.condExpUp 0 (j + 1) hh F
  let e := castField (C.extSide_spins j).symm
  have he : MeasurableEmbedding e := cubic_castField_embedding _
  have hmap : (levelLaw b Q M mass g j).map e = C.extLaw (0 + (j + 1)) :=
    cubic_extLaw_cast C (Nat.zero_add (j + 1)).symm
  refine ⟨he.memLp_map_measure_iff.mp (hmap.symm ▸ h.1), ?_⟩
  have heq := he.lintegral_map (μ := levelLaw b Q M mass g j) (fun ψ => ‖f ψ‖ₑ ^ 2)
  exact heq.symm.le.trans (hmap.symm ▸ h.2)

private theorem cubic_kernel_integrable_slices {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (κ : Y → Measure X) (hκ : Measurable κ) (hmass : ∀ y, κ y Set.univ ≤ 1)
    (F : X → ℂ) (hF : MemLp F 2 (ν.bind κ)) : ∀ᵐ y ∂ν, Integrable F (κ y) := by
  have hFs := hF.aestronglyMeasurable.aemeasurable
  have hfinite : (∫⁻ x, ‖F x‖ₑ ^ 2 ∂ν.bind κ) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hF.eLpNorm_lt_top
  have hbind := Measure.lintegral_bind hκ.aemeasurable (hFs.enorm.pow_const (2 : ℕ))
  have hi := ae_lt_top' (μ := ν)
    ((Measure.aemeasurable_lintegral (hFs.enorm.pow_const (2 : ℕ))).comp_aemeasurable hκ.aemeasurable)
    (hbind ▸ hfinite).ne
  filter_upwards [hκ.aemeasurable.ae_of_bind hFs, hi] with y hy hfin
  have : IsFiniteMeasure (κ y) := ⟨(hmass y).trans_lt ENNReal.one_lt_top⟩
  have hp : MemLp F 2 (κ y) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hy.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  exact hp.integrable (by norm_num)

private theorem cubic_condExpUp_sum_ae (C : ObservationChain)
    (hH : ∀ j ≤ C.M, Measurable (C.H j))
    (hcons : ∀ (k : ℕ) (hk : k ≤ C.M),
      (C.extLaw k).bind (fun φ => (C.stepForward k hk φ).map fun ψ => (φ, ψ)) =
      (C.extLaw (k + 1)).bind (fun ψ => (C.stepLaw k hk ψ).map fun φ => (φ, ψ)))
    (e d : ℕ) (h : e + d ≤ C.M + 1) {I : Type} (s : Finset I)
    (F : I → TorusField (C.extSide e) → ℂ) (hF : ∀ i ∈ s, MemLp (F i) 2 (C.extLaw e)) :
    C.condExpUp e d h (fun φ => ∑ i ∈ s, F i φ) =ᵐ[C.extLaw (e + d)]
      fun φ => ∑ i ∈ s, C.condExpUp e d h (F i) φ := by
  classical
  induction d with
  | zero => exact EventuallyEq.rfl
  | succ d ih =>
    have h₁ : e + d ≤ C.M + 1 := by omega
    have h₂ : e + d ≤ C.M := by omega
    have hK := cubic_measurable_stepLaw C (e + d) h₂ hH
    have hb := cubic_bind_stepLaw C hH (e + d) h₂ (hcons _ h₂)
    have hco := Measure.ae_ae_of_ae_bind hK.aemeasurable (hb.symm ▸ ih h₁)
    have hi i (hi : i ∈ s) := cubic_kernel_integrable_slices (C.extLaw (e + d + 1))
      (C.stepLaw (e + d) h₂) hK (cubic_stepLaw_mass_le C _ h₂) (C.condExpUp e d h₁ (F i))
      (hb.symm ▸ (cubic_condExpUp_contraction C hH hcons e d h₁ (F i) (hF i hi)).1)
    filter_upwards [hco, (Filter.eventually_all_finset s).mpr hi] with φ hφ hf
    change (∫ x, C.condExpUp e d h₁ (fun ψ => ∑ i ∈ s, F i ψ) x ∂C.stepLaw (e + d) h₂ φ) =
      ∑ i ∈ s, ∫ x, C.condExpUp e d h₁ (F i) x ∂C.stepLaw (e + d) h₂ φ
    exact (integral_congr_ae hφ).trans (integral_finsetSum s hf)

private theorem cubic_condExpUp_const_mul (C : ObservationChain) (e d : ℕ) (h : e + d ≤ C.M + 1)
    (F : TorusField (C.extSide e) → ℂ) (a : ℂ) :
    C.condExpUp e d h (fun φ => a * F φ) = fun φ => a * C.condExpUp e d h F φ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h₁ : e + d ≤ C.M + 1 := by omega
    have h₂ : e + d ≤ C.M := by omega
    funext φ
    change (∫ x, C.condExpUp e d h₁ (fun ψ => a * F ψ) x ∂C.stepLaw (e + d) h₂ φ) =
      a * ∫ x, C.condExpUp e d h₁ F x ∂C.stepLaw (e + d) h₂ φ
    rw [ih h₁, integral_const_mul]

/-- Pull a scalar factor out of the reverse conditional expectation. -/
public theorem cubic_spinsTo_const_mul (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (a : ℂ) :
    C.spinsTo j hj (fun φ => a * F φ) = fun φ => a * C.spinsTo j hj F φ := by
  funext φ
  exact congrFun (cubic_condExpUp_const_mul C 0 (j + 1) (by omega) F a)
    (castField (C.extSide_spins j).symm φ)

/-- A finite sum commutes with the reverse conditional expectation
almost everywhere under the marginal law. -/
public theorem cubic_spinsTo_sum_ae (hcons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    {I : Type} (s : Finset I) (F : I → TorusField (levelSide Q b M 0) → ℂ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 (spinLaw b Q M mass g)) :
    (depthChain b Q M mass g).spinsTo j hj (fun φ => ∑ i ∈ s, F i φ) =ᵐ[levelLaw b Q M mass g j]
      fun φ => ∑ i ∈ s, (depthChain b Q M mass g).spinsTo j hj (F i) φ := by
  let C := depthChain b Q M mass g
  have hh : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
  have h := cubic_condExpUp_sum_ae C (fun k _ => cubic_measurable_flowEnergy b Q M mass g k)
    (hcons b Q M mass g hg) 0 (j + 1) hh s F hF
  let e := castField (C.extSide_spins j).symm
  have he : MeasurableEmbedding e := cubic_castField_embedding _
  have hmap : (levelLaw b Q M mass g j).map e = C.extLaw (0 + (j + 1)) :=
    cubic_extLaw_cast C (Nat.zero_add (j + 1)).symm
  exact he.ae_map_iff.mp (hmap.symm ▸ h)

end Phi44.Proofs
