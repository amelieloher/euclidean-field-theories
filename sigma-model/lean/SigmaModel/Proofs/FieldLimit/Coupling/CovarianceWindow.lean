module

public import SigmaModel.Proofs.FieldLimit.Coupling.TargetCovariance
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import SigmaModel.Proofs.FieldLimit.Coupling.MeshIntegral
import all SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
import all SigmaModel.Proofs.FieldLimit.Coupling.SmoothMesh
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare

/-! # Covariance on each stopped-test time interval, L8208–L8236. -/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

noncomputable section

variable {J n : ℕ}

/-- Restriction of a space-time profile to an integration interval. -/
def windowProfile (s : Set ℝ) (a : ℝ × E2 → ℝ) : ℝ × E2 → ℝ :=
  (s ×ˢ (univ : Set E2)).indicator a

theorem windowProfile_memLp {s : Set ℝ} (hs : MeasurableSet s)
    {a : ℝ × E2 → ℝ} (ha : MemLp a 2 volume) :
    MemLp (windowProfile s a) 2 volume :=
  ha.indicator (hs.prod MeasurableSet.univ)

theorem windowProfile_pair_integral {s : Set ℝ} (hs : MeasurableSet s)
    {a b : ℝ × E2 → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    (∫ z, windowProfile s a z * windowProfile s b z) =
      ∫ t in s, ∫ x, a (t, x) * b (t, x) := by
  simp only [windowProfile, ← indicator_mul]
  rw [integral_indicator (hs.prod MeasurableSet.univ)]
  change (∫ z, (a z * b z) ∂(volume.prod volume).restrict (s ×ˢ univ)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  exact integral_prod _ ((ha.integrable_mul hb).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl))

/-- The instantaneous white-noise covariance before time integration. -/
def noiseBracket (a : Fin J → ℝ × E2 → ℝ) (e : Amb n) (t : ℝ) :
    Matrix (Fin (J * n)) (Fin (J * n)) ℝ :=
  Matrix.of fun i j =>
    let ij := finProdFinEquiv.symm i
    let kl := finProdFinEquiv.symm j
    2 * mobProjection e ij.2 kl.2 * ∫ x, a ij.1 (t, x) * a kl.1 (t, x)

theorem noiseBracket_integrable (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) (e : Amb n) (i j : Fin (J * n)) :
    Integrable (fun t => noiseBracket a e t i j) := by
  simp only [noiseBracket, Matrix.of_apply]
  exact ((ha (finProdFinEquiv.symm i).1).integrable_mul
    (ha (finProdFinEquiv.symm j).1)).integral_prod_left.const_mul _

/-- The covariance of restricted profiles is the integral of the bracket. -/
theorem window_covariance (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) {s : Set ℝ} (hs : MeasurableSet s) (e : Amb n)
    (i j : Fin (J * n)) :
    fieldNoiseCovariance (fun k => windowProfile s (a k)) e i j =
      ∫ t in s, noiseBracket a e t i j := by
  simp only [fieldNoiseCovariance, noiseBracket, Matrix.of_apply]
  rw [windowProfile_pair_integral hs (ha _) (ha _), integral_const_mul]

/-- Interval covariances add to the covariance on the full window. -/
theorem sum_window_covariance (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (e : Amb n) :
    (∑ k : Fin (m + 1), fieldNoiseCovariance
      (fun i => windowProfile (Icc (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1))) (a i)) e) =
      fieldNoiseCovariance (fun i => windowProfile (Icc 0 T) (a i)) e := by
  ext i j
  simp only [Matrix.sum_apply, window_covariance a ha measurableSet_Icc]
  exact sum_mesh_integrals hT m _ (noiseBracket_integrable a ha e i j).integrableOn

/-- A uniform bound on the time slices of each profile gives the trace bound
required by Gaussian completion, uniformly on the mesh. -/
theorem window_covariance_trace (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) {T Q : ℝ} (hT : 0 ≤ T)
    (hQ : ∀ i t, t ∈ Icc 0 T → (∫ x, a i (t, x) ^ 2) ≤ Q)
    (e : Amb n) (m : ℕ) (k : Fin (m + 1)) :
    (fieldNoiseCovariance (fun i => windowProfile (Icc (fieldMeshTime T m k.val)
      (fieldMeshTime T m (k.val + 1))) (a i)) e).trace ≤
      (2 * (n : ℝ) * J * Q * T) / (m + 1 : ℝ) := by
  let s := Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1))
  apply (fieldNoiseCovariance_trace_le e _).trans
  have hbound (i : Fin J) : (∫ z, windowProfile s (a i) z ^ 2) ≤
      Q * (T / (m + 1 : ℝ)) := by
    simp_rw [pow_two]
    rw [windowProfile_pair_integral measurableSet_Icc (ha i) (ha i)]
    have hi := ((ha i).integrable_mul (ha i)).integral_prod_left
    have : IsFiniteMeasure (volume.restrict s) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_Icc.measure_lt_top : volume s < ⊤)⟩
    calc
      _ ≤ ∫ _ : ℝ in s, Q := by
        apply integral_mono_ae hi.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := volume) (s := s) measurableSet_Icc] with t ht
        simpa only [pow_two, Pi.mul_apply] using hQ i t (mesh_interval_subset hT m k ht)
      _ = _ := by
        rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
        dsimp only [s]
        rw [Real.volume_Icc, mesh_interval_length, ENNReal.toReal_ofReal (by positivity)]
        ring
  calc
    _ ≤ 2 * (n : ℝ) * ∑ _i : Fin J, Q * (T / (m + 1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbound i) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The packed integral of a matrix has the expected coordinate integrals. -/
theorem completionPack_integral {d : ℕ} {s : Set ℝ}
    (H : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hH : IntegrableOn (completionPack ∘ H) s) :
    completionPack (Matrix.of fun i j => ∫ u in s, H u i j) =
      ∫ u in s, completionPack (H u) := by
  ext ij
  exact (EuclideanSpace.proj ij).integral_comp_comm hH

/-- The target bracket integrates to the corresponding interval covariance,
in Euclidean matrix coordinates. -/
theorem window_covariance_pack (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) {s : Set ℝ} (hs : MeasurableSet s) (e : Amb n)
    (hi : IntegrableOn (fun t => completionPack (noiseBracket a e t)) s) :
    completionPack (fieldNoiseCovariance (fun i => windowProfile s (a i)) e) =
      ∫ u in s, completionPack (noiseBracket a e u) := by
  rw [← completionPack_integral _ hi]
  congr 1
  ext i j
  exact window_covariance a ha hs e i j

/-- The bracket input for the mesh theorem follows from a timewise mean HS
bound and product integrability of the two instantaneous matrices. -/
theorem mesh_noise_budget {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Ω → Amb n)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (H : ℝ → Ω → Matrix (Fin (J * n)) (Fin (J * n)) ℝ) {T D : ℝ}
    (hT : 0 ≤ T)
    (hH : Integrable (fun z : ℝ × Ω => completionPack (H z.1 z.2))
      ((volume.restrict (Icc 0 T)).prod P))
    (hB : Integrable (fun z : ℝ × Ω => completionPack (noiseBracket a (E z.2) z.1))
      ((volume.restrict (Icc 0 T)).prod P))
    (hbudget : ∀ t ∈ Icc 0 T,
      (∫ o, Bg.completionHS (H t o - noiseBracket a (E o) t) ∂P) ≤ D)
    (m : ℕ) :
    let A := fun (k : Fin (m + 1)) o => Matrix.of fun i j =>
      ∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)), H t o i j
    let B := fun (k : Fin (m + 1)) o => fieldNoiseCovariance
      (fun i => windowProfile (Icc (fieldMeshTime T m k.val)
        (fieldMeshTime T m (k.val + 1))) (a i)) (E o)
    (∀ k, Integrable (completionPack ∘ A k) P ∧ Integrable (completionPack ∘ B k) P) ∧
      (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS (A k o - B k o)) ∂P) ≤
        ENNReal.ofReal (D * T) := by
  let A := fun (k : Fin (m + 1)) o => Matrix.of fun i j =>
    ∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)), H t o i j
  let B := fun (k : Fin (m + 1)) o => fieldNoiseCovariance
    (fun i => windowProfile (Icc (fieldMeshTime T m k.val)
      (fieldMeshTime T m (k.val + 1))) (a i)) (E o)
  let F (z : ℝ × Ω) := completionPack (H z.1 z.2) -
    completionPack (noiseBracket a (E z.2) z.1)
  have hF : Integrable F ((volume.restrict (Icc 0 T)).prod P) := hH.sub hB
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ o, ‖F (t, o)‖ ∂P) ≤ D := by
    simp only [F, ← show ∀ A B : Matrix (Fin (J * n)) (Fin (J * n)) ℝ,
      completionPack (A - B) = completionPack A - completionPack B from fun _ _ => rfl,
      norm_completionPack]
    exact hbudget t ht
  obtain ⟨hi, he⟩ := mean_norm_mesh_integrals P hT F hF hp m
  have hAB (k : Fin (m + 1)) :
      Integrable (completionPack ∘ A k) P ∧ Integrable (completionPack ∘ B k) P ∧
      (fun o => completionPack (A k o - B k o)) =ᵐ[P] fun o =>
        ∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)), F (t, o) := by
    let s := Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1))
    let ν := volume.restrict s
    have hν : ν ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (mesh_interval_subset hT m k) le_rfl
    have hHi := hH.mono_measure (Measure.prod_mono hν (le_refl P))
    have hBi := hB.mono_measure (Measure.prod_mono hν (le_refl P))
    have hAe : (completionPack ∘ A k) =ᵐ[P] fun o => ∫ t, completionPack (H t o) ∂ν := by
      filter_upwards [hHi.prod_left_ae] with o ho
      exact completionPack_integral _ ho
    have hBe : (completionPack ∘ B k) =ᵐ[P] fun o =>
        ∫ t, completionPack (noiseBracket a (E o) t) ∂ν := by
      filter_upwards [hBi.prod_left_ae] with o ho
      exact window_covariance_pack a ha measurableSet_Icc (E o) ho
    refine ⟨hHi.integral_prod_right.congr hAe.symm, hBi.integral_prod_right.congr hBe.symm, ?_⟩
    filter_upwards [hAe, hBe, hHi.prod_left_ae, hBi.prod_left_ae] with o ha' hb' hh hb''
    change completionPack (A k o) - completionPack (B k o) = _
    rw [Function.comp_apply] at ha' hb'
    rw [ha', hb', ← integral_sub hh hb'']
  refine ⟨fun k => ⟨(hAB k).1, (hAB k).2.1⟩, ?_⟩
  have hEq (k : Fin (m + 1)) :
      (∫⁻ o, ENNReal.ofReal (Bg.completionHS (A k o - B k o)) ∂P) =
        ENNReal.ofReal (∫ o,
          ‖∫ t in Icc (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)),
            F (t, o)‖ ∂P) := by
    simp_rw [← norm_completionPack]
    rw [ofReal_integral_eq_lintegral_ofReal (hi k).norm
      (ae_of_all _ fun _ => norm_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [(hAB k).2.2] with o ho
    rw [ho]
  change (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS (A k o - B k o)) ∂P) ≤ _
  simp_rw [hEq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal he

/-- Joint integrability of the target bracket follows from L² integrability
of the profiles and the bounded direction. -/
theorem noiseBracket_integrable_prod {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : Ω → Amb n) (hE : Measurable E)
    (hunit : ∀ᵐ o ∂P, ‖E o‖ ≤ 1) (a : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) (T : ℝ) :
    Integrable (fun z : ℝ × Ω => completionPack (noiseBracket a (E z.2) z.1))
      ((volume.restrict (Icc 0 T)).prod P) := by
  apply integrable_piLp_iff.mpr
  intro ij
  let i := finProdFinEquiv.symm ij.1
  let j := finProdFinEquiv.symm ij.2
  let b := fun o => 2 * mobProjection (E o) i.2 j.2
  have hbmeas : Measurable b := by
    simp only [b, mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply]
    fun_prop
  have hb : Integrable b P := by
    apply (integrable_const (4 : ℝ)).mono' hbmeas.aestronglyMeasurable
    filter_upwards [hunit] with o ho
    have hi := (PiLp.norm_apply_le (E o) i.2).trans ho
    have hj := (PiLp.norm_apply_le (E o) j.2).trans ho
    have hprod : ‖E o i.2 * E o j.2‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_mul hi hj (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    have hon : ‖(1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2‖ ≤ 1 := by
      by_cases he : i.2 = j.2 <;> simp [Matrix.one_apply, he]
    simp only [b, mobProjection, Matrix.sub_apply, Matrix.vecMulVec_apply, norm_mul,
      Real.norm_ofNat]
    have hh := (norm_sub_le _ _).trans (add_le_add hon hprod)
    linarith
  let g : ℝ → ℝ := fun t => ∫ x, a i.1 (t, x) * a j.1 (t, x)
  have hg : Integrable g (volume.restrict (Icc 0 T)) :=
    ((ha i.1).integrable_mul (ha j.1)).integral_prod_left.integrableOn
  change Integrable (fun z : ℝ × Ω => b z.2 * g z.1) _
  simpa only [mul_comm (b _)] using hg.mul_prod hb

end

end SigmaModel.FieldCouplingProof
