module

public import SigmaModel.Statements.Range.SlowWave
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import SigmaModel.Proofs.Model.Closable.ModelClosable
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Range.SlowWave.Swap
public import SigmaModel.Proofs.Range.SlowWave.Fourier

/-!
# Pairings of spin coordinates on the torus (L149–L154)

`coordL2 μ x i` is the `i`-th coordinate of the spin at `x` in `L²(μ)`. The average spin and the spin waves are
linear combinations of these vectors, and `C_1` is the sum of their pairings. The pairings are invariant under
translations and under the exchange of two coordinates.
-/

public section

open MeasureTheory
open scoped InnerProductSpace
open SigmaModel.MobUpperProfile

namespace SigmaModel.SlowWave

/-- The class in `L²(μ)` of a continuous function. -/
noncomputable def toL2 {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    C(Config ι n, ℂ) →L[ℂ] FunL2 μ :=
  ContinuousMap.toLp (E := ℂ) 2 μ ℂ

theorem toL2_ae {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (F : C(Config ι n, ℂ)) : toL2 μ F =ᵐ[μ] F :=
  ContinuousMap.coeFn_toLp μ F

theorem autoCorrelation_eq {ι : Type*} [Fintype ι] [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (F : C(Config ι n, ℂ)) (t : ℝ) :
    autoCorrelation μ F t = (⟪toL2 μ F, heat μ t (toL2 μ F)⟫_ℂ).re := by
  rfl

/-- One coordinate of one spin. -/
noncomputable def coordMap {ι : Type*} {n : ℕ} (x : ι) (i : Fin n) : C(Config ι n, ℂ) where
  toFun q := ((q x : Amb n) i : ℝ)
  continuous_toFun := by fun_prop

/-- One coordinate of one spin in `L²(μ)`. -/
noncomputable def coordL2 {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n))
    [IsFiniteMeasure μ] (x : ι) (i : Fin n) : FunL2 μ := toL2 μ (coordMap x i)

theorem coordL2_ae {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (x : ι) (i : Fin n) : coordL2 μ x i =ᵐ[μ] fun q => (((q x : Amb n) i : ℝ) : ℂ) :=
  toL2_ae μ _

/-- The degree-one harmonic of a unit vector is the vector itself (L458). -/
theorem harmonic_one_apply {n : ℕ} (v : Sph n) (I : Fin 1 → Fin n) :
    harmonic 1 (v : Amb n) I = (v : Amb n) (I 0) := by
  have htop : symTraceless n 1 = ⊤ := by
    refine top_unique fun T _ => ⟨fun σ J => ?_, fun a b hab _ => ?_⟩
    · rw [show J ∘ σ = J from funext fun a => congrArg J (Subsingleton.elim (σ a) a)]
    · exact (hab (Subsingleton.elim _ _)).elim
  have hp : (symTraceless n 1).starProjection (tensorPow 1 (v : Amb n)) = tensorPow 1 (v : Amb n) :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
  have ht (J : Fin 1 → Fin n) : tensorPow 1 (v : Amb n) J = (v : Amb n) (J 0) := by
    change (∏ a : Fin 1, (v : Amb n) (J a)) = _
    exact Fin.prod_univ_one _
  have hn : ‖tensorPow 1 (v : Amb n)‖ = 1 := by
    refine Eq.trans ?_ (norm_eq_of_mem_sphere v)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun J => by rw [ht]; rfl
  unfold harmonic
  rw [hp, hn, inv_one, one_smul, ht]

/-- The degree-one harmonic is the spin itself. -/
theorem harmonicL2_one {ι : Type*} [Fintype ι] {n : ℕ} (μ : Measure (Config ι n))
    [IsFiniteMeasure μ] (x : ι) (I : Fin 1 → Fin n) :
    harmonicL2 μ 1 x I = coordL2 μ x (I 0) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_harmonic μ 1 x I), coordL2_ae μ x (I 0)] with q h₁ h₂
  rw [h₂]
  refine h₁.trans ?_
  rw [harmonic_one_apply]

/-- `C_1(t; x, y)` is the sum over the coordinates. -/
theorem corrHarmonic_one {ι : Type*} [Fintype ι] [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (t : ℝ) (x y : ι) :
    corrHarmonic μ 1 t x y = ∑ i, (⟪coordL2 μ x i, heat μ t (coordL2 μ y i)⟫_ℂ).re := by
  unfold corrHarmonic
  simp only [harmonicL2_one]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun I => rfl

section Torus

variable {R n : ℕ} [NeZero R]

/-- The average spin as a combination of the coordinates. -/
theorem averageSpin_eq (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ] (o : Site R R) (m : ℕ)
    (i : Fin n) : toL2 μ (averageSpinMap o m i) =
      ((square o m).card : ℂ)⁻¹ • ∑ x ∈ square o m, coordL2 μ x i := by
  have h : averageSpinMap o m i =
      ((square o m).card : ℂ)⁻¹ • ∑ x ∈ square o m, coordMap (n := n) x i := by
    ext q
    simp [averageSpinMap, coordMap]
  rw [h, map_smul, map_sum]
  rfl

/-- The scale of the spin wave. -/
noncomputable def waveScale (R n : ℕ) : ℝ := √((n : ℝ) / ((n : ℝ) - 1)) / R

theorem waveScale_pos (hn : 2 ≤ n) : 0 < waveScale R n := by
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))) hR

/-- The spin wave as a Fourier mode of the first coordinates. -/
theorem spinWave_eq (hn : 0 < n) (μ : Measure (Config (Site R R) n)) [IsFiniteMeasure μ]
    (k : Site R R) : toL2 μ (spinWaveMap k) =
      (waveScale R n : ℂ) • mode (fun x => coordL2 μ x ⟨0, hn⟩) k := by
  have h : spinWaveMap k = (waveScale R n : ℂ) •
      ∑ x, wavePhase k x • coordMap (n := n) x ⟨0, hn⟩ := by
    ext q
    simp [spinWaveMap, spinWave, waveScale, wavePhase, coordMap, firstCoord, hn]
  rw [h, map_smul, map_sum]
  simp only [map_smul]
  rfl

/-! ### Symmetries of the torus law -/

theorem torus_closed (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) :
    Bg.Spectrum.IsClosedGraph (gradGraph (torusLaw β R R n)) :=
  (ModelClosable.proof.1 n hn β hβ).1 R R hR hR

theorem torus_rotation (β : ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (hn : 0 < n) :
    MeasurePreserving (rotConfig g) (torusLaw β R R n) (torusLaw β R R n) := by
  refine ⟨measurable_pi_iff.mpr fun x => Measurable.subtype_mk ?_, ?_⟩
  · exact g.continuous.measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply x))
  · let v : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    exact (Bg.CondLawRotation.proof n R R β ∅ (fun _ => v) g).2.2

theorem swap_preserving (β : ℝ) (a b : Fin n) :
    MeasurePreserving (configSwap (ι := Site R R) a b) (torusLaw β R R n) (torusLaw β R R n) := by
  have h : (configSwap (ι := Site R R) a b : Config (Site R R) n → Config (Site R R) n) =
      rotConfig (swapIso a b) := funext (configSwap_apply a b)
  rw [h]
  exact torus_rotation β _ a.pos

/-- All coordinates have the same correlations. -/
theorem average_component (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) (o : Site R R) (m : ℕ)
    (i j : Fin n) (t : ℝ) : autoCorrelation (torusLaw β R R n) (averageSpinMap o m i) t =
      autoCorrelation (torusLaw β R R n) (averageSpinMap o m j) t := by
  let μ := torusLaw β R R n
  have h := swap_preserving (R := R) β i j
  have hs : funSwap i j h (toL2 μ (averageSpinMap o m i)) = toL2 μ (averageSpinMap o m j) := by
    apply Lp.ext
    filter_upwards [funSwap_ae i j h (toL2 μ (averageSpinMap o m i)),
      (toL2_ae μ (averageSpinMap o m i)).comp_tendsto h.quasiMeasurePreserving.tendsto_ae,
      toL2_ae μ (averageSpinMap o m j)] with q h₁ h₂ h₃
    simp only [Function.comp_apply, configSwap_apply] at h₂
    rw [h₁, h₂, h₃]
    simp only [averageSpinMap, ContinuousMap.coe_mk, rotConfig_swap_apply, Equiv.swap_apply_left]
  rw [autoCorrelation_eq, autoCorrelation_eq, ← hs,
    heat_swap i j h (torus_closed hn hβ hR), funSwap_inner]

/-- The pairings of the coordinates are invariant under translations. -/
theorem pairing_translate (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) (i : Fin n) (t : ℝ)
    (z x y : Site R R) :
    ⟪coordL2 (torusLaw β R R n) (z + x) i,
        heat (torusLaw β R R n) t (coordL2 (torusLaw β R R n) (z + y) i)⟫_ℂ =
      ⟪coordL2 (torusLaw β R R n) x i,
        heat (torusLaw β R R n) t (coordL2 (torusLaw β R R n) y i)⟫_ℂ := by
  let μ := torusLaw β R R n
  let e : Equiv.Perm (Site R R) := (Equiv.addLeft z).symm
  have he (q : Config (Site R R) n) (x : Site R R) :
      PointLimit.configEquiv e q x = q (z + x) := by
    rw [PointLimit.configEquiv_apply]
    rfl
  have h : MeasurePreserving (PointLimit.configEquiv e) μ μ := by
    rw [show (PointLimit.configEquiv e : Config (Site R R) n → Config (Site R R) n) =
      fun q => q ∘ Equiv.addLeft z from funext fun q => funext fun x => he q x]
    exact MobRadialBounds.torusLaw_translate (by omega) β z
  have hc (x : Site R R) :
      PointLimit.lpPull (PointLimit.configEquiv e) h (coordL2 μ x i) = coordL2 μ (z + x) i := by
    apply Lp.ext
    filter_upwards [PointLimit.lpPull_ae (PointLimit.configEquiv e) h (coordL2 μ x i),
      (coordL2_ae μ x i).comp_tendsto h.quasiMeasurePreserving.tendsto_ae,
      coordL2_ae μ (z + x) i] with q h₁ h₂ h₃
    refine h₁.trans (Eq.trans h₂ ?_)
    rw [h₃]
    simp only [Function.comp_apply, he]
  change ⟪coordL2 μ (z + x) i, heat μ t (coordL2 μ (z + y) i)⟫_ℂ = _
  rw [← hc, ← hc, ← PointLimit.heat_pull e h (torus_closed hn hβ hR),
    LinearIsometryEquiv.inner_map_map]

/-- `C_1(t; x, y)` depends on `y - x` only. -/
theorem corr_translate (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) (t : ℝ) (z x y : Site R R) :
    corrHarmonic (torusLaw β R R n) 1 t (z + x) (z + y) =
      corrHarmonic (torusLaw β R R n) 1 t x y := by
  rw [corrHarmonic_one, corrHarmonic_one]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (pairing_translate hn hβ hR i t z x y)

/-- The correlation of the vector average is the mean of `C_1` over pairs (L151). -/
theorem average_sum (β : ℝ) (o : Site R R) (m : ℕ) (t : ℝ) :
    ∑ i, autoCorrelation (torusLaw β R R n) (averageSpinMap o m i) t =
      ((square o m).card : ℝ)⁻¹ ^ 2 *
        ∑ x ∈ square o m, ∑ y ∈ square o m, corrHarmonic (torusLaw β R R n) 1 t x y := by
  have h (i : Fin n) : autoCorrelation (torusLaw β R R n) (averageSpinMap o m i) t =
      ((square o m).card : ℝ)⁻¹ ^ 2 * ∑ x ∈ square o m, ∑ y ∈ square o m,
        (⟪coordL2 (torusLaw β R R n) x i,
          heat (torusLaw β R R n) t (coordL2 (torusLaw β R R n) y i)⟫_ℂ).re := by
    rw [autoCorrelation_eq, averageSpin_eq, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    have hc : (starRingEnd ℂ) ((square o m).card : ℂ)⁻¹ * ((square o m).card : ℂ)⁻¹ =
        (((square o m).card : ℝ)⁻¹ ^ 2 : ℝ) := by
      simp [pow_two]
    rw [hc, Complex.re_ofReal_mul, map_sum, sum_inner, Complex.re_sum]
    simp only [inner_sum, Complex.re_sum]
  simp only [h, ← Finset.mul_sum, corrHarmonic_one]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-! ### The variance is the initial correlation -/

/-- An odd function has mean zero. -/
theorem integral_odd (hn : 0 < n) (β : ℝ) (F : Config (Site R R) n → ℂ)
    (hF : ∀ q, F (rotConfig (LinearIsometryEquiv.neg ℝ) q) = -F q) :
    (∫ q, F q ∂torusLaw β R R n) = 0 := by
  let e : Config (Site R R) n ≃ᵐ Config (Site R R) n :=
    { toFun := rotConfig (LinearIsometryEquiv.neg ℝ)
      invFun := rotConfig (LinearIsometryEquiv.neg ℝ)
      left_inv := fun q => by
        funext x
        exact Subtype.ext (neg_neg (q x : Amb n))
      right_inv := fun q => by
        funext x
        exact Subtype.ext (neg_neg (q x : Amb n))
      measurable_toFun := (torus_rotation (R := R) β _ hn).measurable
      measurable_invFun := (torus_rotation (R := R) β _ hn).measurable }
  have he : MeasurePreserving e (torusLaw β R R n) (torusLaw β R R n) :=
    torus_rotation (R := R) β (LinearIsometryEquiv.neg ℝ) hn
  have h := he.integral_comp' F
  have h' : (∫ q, F (e q) ∂torusLaw β R R n) = -∫ q, F q ∂torusLaw β R R n := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall hF)
  rw [h'] at h
  exact self_eq_neg.mp h.symm

theorem averageSpin_mean (hn : 0 < n) (β : ℝ) (o : Site R R) (m : ℕ) (i : Fin n) :
    (∫ q, averageSpinMap o m i q ∂torusLaw β R R n) = 0 := by
  apply integral_odd hn
  intro q
  have h (x : Site R R) : ((rotConfig (LinearIsometryEquiv.neg ℝ) q x : Sph n) : Amb n) i =
      -(q x : Amb n) i := rfl
  simp [averageSpinMap, h]

theorem spinWave_mean (hn : 0 < n) (β : ℝ) (k : Site R R) :
    (∫ q, spinWave k q ∂torusLaw β R R n) = 0 := by
  apply integral_odd hn
  intro q
  have h (x : Site R R) : ((rotConfig (LinearIsometryEquiv.neg ℝ) q x : Sph n) : Amb n) ⟨0, hn⟩ =
      -(q x : Amb n) ⟨0, hn⟩ := rfl
  simp [spinWave, firstCoord, hn, h]

/-- The variance of a centred function is its correlation at time zero. -/
theorem varL2_eq (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R) (F : C(Config (Site R R) n, ℂ))
    (h0 : (∫ q, F q ∂torusLaw β R R n) = 0) :
    varL2 (torusLaw β R R n) F = autoCorrelation (torusLaw β R R n) F 0 := by
  let μ := torusLaw β R R n
  have hh : heat μ 0 = 1 := (ModelHeatSemigroup.proof μ (torus_closed hn hβ hR)).2.1
  rw [autoCorrelation_eq]
  change _ = (⟪toL2 μ F, heat μ 0 (toL2 μ F)⟫_ℂ).re
  rw [hh, one_apply_eq_self, L2.inner_def]
  have hi : (∫ q, ⟪toL2 μ F q, toL2 μ F q⟫_ℂ ∂μ) = ((∫ q, ‖F q‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [toL2_ae μ F] with q hq
    rw [hq, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hi, Complex.ofReal_re]
  unfold varL2
  simp only [h0, sub_zero]
  rfl

theorem autoCorrelation_antitone (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R)
    (F : C(Config (Site R R) n, ℂ)) : Antitone (autoCorrelation (torusLaw β R R n) F) :=
  (ModelHeatSemigroup.proof _ (torus_closed hn hβ hR)).2.2.2.2.1 (toL2 _ F)

theorem autoCorrelation_nonneg (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) (hR : 3 ≤ R)
    (F : C(Config (Site R R) n, ℂ)) (t : ℝ) : 0 ≤ autoCorrelation (torusLaw β R R n) F t :=
  ((ModelHeatSemigroup.proof _ (torus_closed hn hβ hR)).2.2.2.1 t).1.re_inner_nonneg_right _

end Torus

end SigmaModel.SlowWave
