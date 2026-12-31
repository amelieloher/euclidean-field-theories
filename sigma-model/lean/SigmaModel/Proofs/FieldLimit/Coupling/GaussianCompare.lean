module

public import SigmaModel.Proofs.FieldLimit.Coupling.LimitSamples
public import SigmaModel.Proofs.Bg.Paths.Completion.GaussCompletion

/-! # Gaussian completion compared to the prescribed limit law, L8224–L8236. -/

public section

open MeasureTheory
open scoped ENNReal Matrix NNReal

namespace SigmaModel

noncomputable section

/-- The product labels of the profile samples reindexed for the mesh theorem. -/
def fieldSampleReindex (J n : ℕ) :
    EuclideanSpace ℝ (Fin J × Fin n) ≃ₗᵢ[ℝ] Amb (J * n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv

/-- The completed conditional covariance for a finite family of white-noise
tests, in the labels of the mesh theorem. -/
def fieldNoiseCovariance {J n : ℕ} (a : Fin J → ℝ × E2 → ℝ) (e : Amb n) :
    Matrix (Fin (J * n)) (Fin (J * n)) ℝ :=
  Matrix.of fun i j =>
    let ij := finProdFinEquiv.symm i
    let kl := finProdFinEquiv.symm j
    2 * mobProjection e ij.2 kl.2 * ∫ z, a ij.1 z * a kl.1 z

private theorem reindex_coord {J n : ℕ} (v : Amb (J * n)) (i : Fin J × Fin n) :
    (fieldSampleReindex J n).symm v i = v (finProdFinEquiv i) := by
  simp only [fieldSampleReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

private theorem reindex_covariance_quad {J n : ℕ} (a : Fin J → ℝ × E2 → ℝ)
    (e : Amb n) (ξ : Amb (J * n)) :
    (∑ ij : Fin J × Fin n, ∑ kl : Fin J × Fin n,
      (fieldSampleReindex J n).symm ξ ij *
        (2 * mobProjection e ij.2 kl.2 * ∫ z, a ij.1 z * a kl.1 z) *
          (fieldSampleReindex J n).symm ξ kl) =
      ∑ i, ∑ j, ξ i * fieldNoiseCovariance a e i j * ξ j := by
  simp only [reindex_coord]
  calc
    _ = ∑ ij : Fin J × Fin n, ∑ kl : Fin J × Fin n,
        ξ (finProdFinEquiv ij) *
          fieldNoiseCovariance a e (finProdFinEquiv ij) (finProdFinEquiv kl) *
            ξ (finProdFinEquiv kl) := by
      congr 1
      ext ij
      refine Finset.sum_congr rfl fun kl _ => ?_
      simp only [fieldNoiseCovariance, Matrix.of_apply, Equiv.symm_apply_apply]
    _ = _ := by
      let p (i j : Fin (J * n)) := ξ i * fieldNoiseCovariance a e i j * ξ j
      change (∑ ij : Fin J × Fin n, ∑ kl : Fin J × Fin n,
        p (finProdFinEquiv ij) (finProdFinEquiv kl)) = ∑ i, ∑ j, p i j
      simp_rw [Equiv.sum_comp finProdFinEquiv]
      exact Equiv.sum_comp finProdFinEquiv (fun i => ∑ j, p i j)

theorem indexedProjectedNoise_char {n J : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (hd : IsLimitData P E W)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (ξ : Amb (J * n)) (φ : Amb n → ℂ)
    (hφ : Measurable φ) (hφb : ∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) :
    (∫ o, φ (E o) * Complex.exp (Complex.I *
      (inner ℝ ξ (fieldSampleReindex J n (packedProjectedNoise E W a o)) : ℂ)) ∂P) =
      ∫ o, φ (E o) * Complex.exp ((-(∑ i, ∑ j,
        ξ i * fieldNoiseCovariance a (E o) i j * ξ j) / 2 : ℝ) : ℂ) ∂P := by
  have he (o : Ω) : inner ℝ ξ (fieldSampleReindex J n (packedProjectedNoise E W a o)) =
      inner ℝ ((fieldSampleReindex J n).symm ξ) (packedProjectedNoise E W a o) := by
    rw [← (fieldSampleReindex J n).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  rw [packedProjectedNoise_char P E W hd a ha _ φ hφ hφb]
  apply integral_congr_ae (ae_of_all _ fun o => ?_)
  congr 3
  rw [reindex_covariance_quad]
  ring

/-- The Gaussian marginal of the completion equals the projected white-noise
law from any realization with the same initial direction distribution. -/
theorem completion_noise_marginal {n J : ℕ} {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (E : Ω → Amb n) (E' : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n)
    (hE : Measurable E) (hd : IsLimitData P' E' W) (hdir : P.map E = P'.map E')
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (γ : ProbabilityMeasure (Amb n × Amb (J * n) × Amb (J * n)))
    (hchar : ∀ (ξ : Amb (J * n)) (φ : Amb n → ℂ), Measurable φ →
      (∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) →
      (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))
        ∂(γ : Measure (Amb n × Amb (J * n) × Amb (J * n)))) =
        ∫ o, φ (E o) * Complex.exp ((-(∑ i, ∑ j,
          ξ i * fieldNoiseCovariance a (E o) i j * ξ j) / 2 : ℝ) : ℂ) ∂P) :
    (γ : Measure (Amb n × Amb (J * n) × Amb (J * n))).map (fun z => (z.1, z.2.2)) =
      P'.map (fun o => (E' o, fieldSampleReindex J n (packedProjectedNoise E' W a o))) := by
  let G : Amb n × Amb (J * n) × Amb (J * n) → Amb n × Amb (J * n) :=
    fun z => (z.1, z.2.2)
  let H : Ω' → Amb n × Amb (J * n) :=
    fun o => (E' o, fieldSampleReindex J n (packedProjectedNoise E' W a o))
  have hG : Measurable G := by fun_prop
  have hH : Measurable H := hd.measurable_dir.prodMk
    ((fieldSampleReindex J n).continuous.measurable.comp (measurable_packedProjectedNoise hd a ha))
  apply joint_measure_ext_of_mixed_char
  intro ξ φ hφ hφb
  let g : Amb n × Amb (J * n) → ℂ := fun z =>
    φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))
  have hg : Measurable g := by dsimp [g]; fun_prop
  change (∫ z, g z ∂(γ : Measure (Amb n × Amb (J * n) × Amb (J * n))).map G) = ∫ z, g z ∂P'.map H
  rw [integral_map hG.aemeasurable hg.aestronglyMeasurable,
    integral_map hH.aemeasurable hg.aestronglyMeasurable]
  have h := hchar ξ φ hφ hφb
  have h' := indexedProjectedNoise_char P' E' W hd a ha ξ φ hφ hφb
  dsimp only [G, H, g]
  rw [h, h']
  let k : Amb n → ℂ := fun e =>
    φ e * Complex.exp ((-(∑ i, ∑ j,
      ξ i * fieldNoiseCovariance a e i j * ξ j) / 2 : ℝ) : ℂ)
  have hk : Measurable k := by
    apply hφ.mul
    refine Complex.measurable_exp.comp (Complex.measurable_ofReal.comp ?_)
    unfold fieldNoiseCovariance
    simp only [Matrix.of_apply]
    unfold mobProjection
    fun_prop
  change (∫ o, k (E o) ∂P) = ∫ o, k (E' o) ∂P'
  rw [← integral_map hE.aemeasurable hk.aestronglyMeasurable, hdir,
    integral_map hd.measurable_dir.aemeasurable hk.aestronglyMeasurable]

/-- Same-space quadratic coupling from separate L² bounds on the two coordinates. -/
theorem coupledWithin_joint_lp {Ω A S : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [NormedAddCommGroup S] [SecondCountableTopology A]
    [SecondCountableTopology S] [MeasurableSpace A] [MeasurableSpace S]
    [BorelSpace A] [BorelSpace S] (P : Measure Ω)
    (E E₀ : Ω → A) (X U : Ω → S)
    (hE : AEMeasurable E P) (hE₀ : AEMeasurable E₀ P)
    (hX : AEMeasurable X P) (hU : AEMeasurable U P)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : eLpNorm (E₀ - E) 2 P ≤ ENNReal.ofReal a)
    (hx : eLpNorm (X - U) 2 P ≤ ENNReal.ofReal b) :
    CoupledWithin (P.map fun o => (E₀ o, X o)) (P.map fun o => (E o, U o)) (a + b) := by
  have hsq {V : Type} [NormedAddCommGroup V] {g : Ω → V}
      (hg : MemLp g 2 P) : (∫⁻ o, ‖g o‖ₑ ^ 2 ∂P) = eLpNorm g 2 P ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hmemE : MemLp (E₀ - E) 2 P := memLp_iff.mpr (he.trans_lt ENNReal.ofReal_lt_top)
  have hmemX : MemLp (X - U) 2 P := memLp_iff.mpr (hx.trans_lt ENNReal.ofReal_lt_top)
  apply (Bg.CoupledWithinCalculus.proof A S S).1 Ω P
    (fun o => (E₀ o, X o)) (fun o => (E o, U o)) _ (hE₀.prodMk hX) (hE.prodMk hU)
  simp only [edist_eq_enorm_sub]
  change (∫⁻ o, ‖(E₀ - E) o‖ₑ ^ 2 + ‖(X - U) o‖ₑ ^ 2 ∂P) ≤ _
  rw [lintegral_add_right' _ (hmemX.aestronglyMeasurable.enorm.pow_const 2), hsq hmemE, hsq hmemX]
  calc
    _ ≤ ENNReal.ofReal a ^ 2 + ENNReal.ofReal b ^ 2 :=
      add_le_add (pow_le_pow_left' he 2) (pow_le_pow_left' hx 2)
    _ ≤ ENNReal.ofReal ((a + b) ^ 2) := by
      rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow hb,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The final mesh comparison, with its Gaussian marginal identified and
its output reindexed to the original profile coordinates. -/
theorem completion_noise_coupling {n J : ℕ} {Ω Ω' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (E : Ω → Amb n) (E' : Ω' → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω' → Amb n)
    (hE : Measurable E) (hd : IsLimitData P' E' W) (hdir : P.map E = P'.map E')
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (U : Ω → Amb (J * n)) (hU : AEMeasurable U P)
    (γ : ProbabilityMeasure (Amb n × Amb (J * n) × Amb (J * n)))
    (c : ℝ)
    (hsource : (γ : Measure (Amb n × Amb (J * n) × Amb (J * n))).map
      (fun z => (z.1, z.2.1)) = P.map (fun o => (E o, U o)))
    (hchar : ∀ (ξ : Amb (J * n)) (φ : Amb n → ℂ), Measurable φ →
      (∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) →
      (∫ z, φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2.2 : ℂ))
        ∂(γ : Measure (Amb n × Amb (J * n) × Amb (J * n)))) =
        ∫ o, φ (E o) * Complex.exp ((-(∑ i, ∑ j,
          ξ i * fieldNoiseCovariance a (E o) i j * ξ j) / 2 : ℝ) : ℂ) ∂P)
    (hcost : (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2
      ∂(γ : Measure (Amb n × Amb (J * n) × Amb (J * n)))) ≤ ENNReal.ofReal (c ^ 2)) :
    CoupledWithin (P.map fun o => (E o, (fieldSampleReindex J n).symm (U o)))
      (P'.map fun o => (E' o, packedProjectedNoise E' W a o)) c := by
  let L := fieldSampleReindex J n
  let ν := P'.map fun o => (E' o, L (packedProjectedNoise E' W a o))
  have hν := completion_noise_marginal P P' E E' W hE hd hdir a ha γ hchar
  have hc := coupledWithin_shared_direction (n := n) (d := J * n)
    (γ : Measure (Amb n × Amb (J * n) × Amb (J * n))) _ _ c hsource hν hcost
  let F : Amb n × Amb (J * n) → Amb n × EuclideanSpace ℝ (Fin J × Fin n) :=
    fun z => (z.1, L.symm z.2)
  have hF : Measurable F := continuous_fst.measurable.prodMk
    (L.symm.continuous.measurable.comp measurable_snd)
  have hL : ∀ p q, edist (F p).1 (F q).1 ^ 2 + edist (F p).2 (F q).2 ^ 2 ≤
      ((1 : ℝ≥0) : ℝ≥0∞) ^ 2 * (edist p.1 q.1 ^ 2 + edist p.2 q.2 ^ 2) := by
    intro p q
    simp only [F, L.symm.isometry.edist_eq, ENNReal.coe_one, one_pow, one_mul, le_refl]
  have h := (Bg.CoupledWithinCalculus.proof.{0, 0, 0, 0} (Amb n) (Amb (J * n))
    (EuclideanSpace ℝ (Fin J × Fin n))).2.2.1 _ _ c 1 F hF hL hc
  rw [NNReal.coe_one, one_mul] at h
  have hn : Measurable (fun o => (E' o, fieldSampleReindex J n
      (packedProjectedNoise E' W a o))) :=
    hd.measurable_dir.prodMk ((fieldSampleReindex J n).continuous.measurable.comp
      (measurable_packedProjectedNoise hd a ha))
  rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hE.aemeasurable.prodMk hU),
    Measure.map_map hF hn] at h
  simpa only [Function.comp_def, F, L, LinearIsometryEquiv.symm_apply_apply] using h

end

end SigmaModel
