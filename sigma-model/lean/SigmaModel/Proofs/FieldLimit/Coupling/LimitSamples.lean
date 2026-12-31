module

public import SigmaModel.Proofs.Field.Laws.LimitLaw
public import SigmaModel.Proofs.Field.Paths.NoiseMoments
public import SigmaModel.Proofs.FieldLimit.Coupling.Endpoint
public import SigmaModel.Proofs.FieldLimit.Coupling.CompletionLaw
public import SigmaModel.Defs.FieldLimit.Samples

/-! # Laws and costs of the truncated Gaussian samples, L8208 and L8236. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

noncomputable section

/-- Joint Gaussian sample of projected white noise tested against a finite family. -/
def packedProjectedNoise {n J : ℕ} {Ω : Type*} (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (a : Fin J → ℝ × E2 → ℝ) (o : Ω) :
    EuclideanSpace ℝ (Fin J × Fin n) :=
  WithLp.toLp 2 fun ij => FieldPaths.projectedNoise E W (a ij.1) o ij.2

theorem measurable_packedProjectedNoise {n J : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) : Measurable (packedProjectedNoise E W a) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_iff.mpr
  intro ij
  exact (EuclideanSpace.proj ij.2).continuous.measurable.comp
    (FieldPaths.measurable_projectedNoise hd (ha ij.1))

/-- The quadratic form of the projection matrix in Euclidean coordinates. -/
theorem projection_quad {n : ℕ} (E v w : Amb n) :
    (∑ i, ∑ j, v i * mobProjection E i j * w j) =
      inner ℝ v w - inner ℝ E v * inner ℝ E w := by
  simp only [mobProjection, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    PiLp.inner_apply, Real.inner_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h₁ (i : Fin n) : (∑ j, v i * (if i = j then 1 else 0) * w j) = v i * w i := by
    simp [mul_ite, Finset.sum_ite_eq]
  simp_rw [h₁]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The conditional characteristic function in the product coordinate type
of fieldLimitSamples. -/
theorem packedProjectedNoise_char {n J : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (hd : IsLimitData P E W)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (ξ : EuclideanSpace ℝ (Fin J × Fin n)) (φ : Amb n → ℂ)
    (hφ : Measurable φ) (hφb : ∃ C : ℝ, ∀ e, ‖φ e‖ ≤ C) :
    (∫ o, φ (E o) * Complex.exp (Complex.I *
      (inner ℝ ξ (packedProjectedNoise E W a o) : ℂ)) ∂P) =
      ∫ o, φ (E o) * Complex.exp ((-(1 / 2) *
        ∑ ij : Fin J × Fin n, ∑ kl : Fin J × Fin n,
          ξ ij * (2 * mobProjection (E o) ij.2 kl.2 *
            ∫ z, a ij.1 z * a kl.1 z) * ξ kl : ℝ) : ℂ) ∂P := by
  let x (i : Fin J) : Amb n := WithLp.toLp 2 fun j => ξ (i, j)
  have hx (o : Ω) : inner ℝ ξ (packedProjectedNoise E W a o) =
      ∑ i, inner ℝ (x i) (FieldPaths.projectedNoise E W (a i) o) := by
    simp only [PiLp.inner_apply, packedProjectedNoise, x, Fintype.sum_prod_type]
  simp_rw [hx]
  simp only [FieldPaths.projectedNoise]
  rw [FieldLimitLaw.proof n Ω P E W hd J a x φ ha hφ hφb]
  apply integral_congr_ae (ae_of_all _ fun o => ?_)
  congr 3
  simp only [Fintype.sum_prod_type]
  have hq (i k : Fin J) :
      (∑ j : Fin n, ∑ l : Fin n, ξ (i, j) *
        (2 * mobProjection (E o) j l * ∫ z, a i z * a k z) * ξ (k, l)) =
      2 * (inner ℝ (x i) (x k) - inner ℝ (E o) (x i) * inner ℝ (E o) (x k)) *
        ∫ z, a i z * a k z := by
    rw [← projection_quad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ξ (i, j) * (2 * mobProjection (E o) j l * _) * ξ (k, l) =
      2 * (ξ (i, j) * mobProjection (E o) j l * ξ (k, l)) * _
    ring
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin J)))]
  simp only [hq, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Changing square integrable deterministic tests on the same noise space
costs their L² differences, summed in Euclidean coordinates. -/
theorem packedProjectedNoise_coupled (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
      (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
      ∀ {J : ℕ} (a b : Fin J → ℝ × E2 → ℝ) (D : ℝ), 0 ≤ D →
      (∀ i, MemLp (a i) 2 volume) → (∀ i, MemLp (b i) 2 volume) →
      (∀ i, eLpNorm (a i - b i) 2 volume ≤ ENNReal.ofReal D) →
      CoupledWithin (P.map fun o => (E o, packedProjectedNoise E W a o))
        (P.map fun o => (E o, packedProjectedNoise E W b o)) (Real.sqrt J * C * D) := by
  obtain ⟨C, hC, hnoise⟩ := FieldPaths.projectedNoise_moments n 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ E W hd J a b D hD ha hb hbound
  let V (i : Fin J) := FieldPaths.projectedNoise E W (a i - b i)
  have hV (i : Fin J) : MemLp (V i) 2 P := by
    have h := (ha i).sub (hb i)
    exact memLp_iff.mpr (lt_of_le_of_lt (hnoise Ω P E W hd _ h)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.eLpNorm_lt_top))
  have hnorm (i : Fin J) : eLpNorm (V i) 2 P ≤ ENNReal.ofReal (C * D) := by
    calc
      _ ≤ ENNReal.ofReal C * eLpNorm (a i - b i) 2 volume :=
        hnoise Ω P E W hd _ ((ha i).sub (hb i))
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal D := mul_le_mul' le_rfl (hbound i)
      _ = _ := (ENNReal.ofReal_mul hC.le).symm
  let X := packedProjectedNoise E W a
  let Y := packedProjectedNoise E W b
  have hXY : (X - Y) =ᵐ[P]
      fun o => (WithLp.toLp 2 (fun ij : Fin J × Fin n => V ij.1 o ij.2) :
        EuclideanSpace ℝ (Fin J × Fin n)) := by
    filter_upwards [ae_all_iff.mpr fun i => FieldPaths.projectedNoise_sub hd (ha i) (hb i)]
      with o ho
    ext ij
    change FieldPaths.projectedNoise E W (a ij.1) o ij.2 -
      FieldPaths.projectedNoise E W (b ij.1) o ij.2 = V ij.1 o ij.2
    exact (congrArg (fun v : Amb n => v ij.2) (ho ij.1)).symm
  have hs : eLpNorm (X - Y) 2 P ≤ ENNReal.ofReal (Real.sqrt J * C * D) := by
    rw [eLpNorm_congr_ae hXY]
    simpa only [Fintype.card_fin, mul_assoc] using
      fieldPack_eLpNorm_le V (C * D) (by positivity) hV hnorm
  have hX := measurable_packedProjectedNoise hd a ha
  have hY := measurable_packedProjectedNoise hd b hb
  have hLp : MemLp (X - Y) 2 P :=
    memLp_iff.mpr (hs.trans_lt ENNReal.ofReal_lt_top)
  have hsq : (∫⁻ o, ‖(X - Y) o‖ₑ ^ 2 ∂P) = eLpNorm (X - Y) 2 P ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hLp.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  apply (Bg.CoupledWithinCalculus.proof (Amb n) (EuclideanSpace ℝ (Fin J × Fin n))
    (EuclideanSpace ℝ (Fin J × Fin n))).1 Ω P (fun o => (E o, X o))
      (fun o => (E o, Y o)) _ (hd.measurable_dir.prodMk hX).aemeasurable
      (hd.measurable_dir.prodMk hY).aemeasurable
  simp only [edist_self, zero_pow (by decide : 2 ≠ 0), zero_add, edist_eq_enorm_sub]
  change (∫⁻ o, ‖(X - Y) o‖ₑ ^ 2 ∂P) ≤ _
  rw [hsq, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' hs 2

end

end SigmaModel
