module

public import SigmaModel.Proofs.Exp.FreeGaussian.Chart
public import SigmaModel.Proofs.Exp.FreeGaussian.Tangent
public import SigmaModel.Proofs.Exp.FreeGaussian.Normalization

/-! # FreeGaussianIntegral, pointwise integration in the fixed spins (L1421–L1425, L1499). -/

public section

open MeasureTheory Matrix
open scoped Matrix Kronecker

namespace SigmaModel.FreeGaussian

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
  (η : Config (X.fixed B m) n)

open Classical in
omit [Fintype G] [Fintype G'] in
private theorem fixed_not_free {x : G} (hx : x ∈ X.fixed B m) : x ∉ X.free B m := by
  intro h
  exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hx).2

omit [Fintype G] [Fintype G'] in
private theorem affine_eq_of_fixed (q : Config G n)
    (hq : ∀ x ∈ X.fixed B m, q x = X.withFixed B m V η x) (r : RowOf G ⊕ G') :
    X.affine ⟨B, m, V, q⟩ r = X.affine ⟨B, m, V, X.withFixed B m V η⟩ r := by
  unfold StepOn.affine
  congr 1
  exact Finset.sum_congr rfl fun x hx => by simp [StepOn.coord, StepOn.turnSq, hq x hx]

omit [Fintype G] [Fintype G'] in
private theorem affine_chart (z : X.free B m → Amb n) (r : RowOf G ⊕ G') :
    X.affine ⟨B, m, V, chartFromAmbient X B m V η z⟩ r =
    X.affine ⟨B, m, V, X.withFixed B m V η⟩ r := by
  classical
  apply affine_eq_of_fixed
  intro x hx
  simp [chartFromAmbient, fixed_not_free X B m hx]

omit [Fintype G] [Fintype G'] in
private theorem coord_chart (Φ : Config G n → 𝕜)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1)
    (z : X.free B m → Amb n) (hz : ∀ x : X.free B m, z x ∈ Bg.SpinTangent (X.parent V x))
    (h : Φ (chartFromAmbient X B m V η z) ≠ 0)
    (x : X.free B m) :
    X.coord V (chartFromAmbient X B m V η z) x = z x := by
  classical
  let q := chartFromAmbient X B m V η z
  have hc := hcap q h x x.property
  have hx : q x = chartSpin (X.parent V x) (z x) := by
    simp only [q, chartFromAmbient, dite_eq_left x.property]
  rw [StepOn.turnSq, hx] at hc
  change X.coord V q x = z x
  rw [StepOn.coord, hx, (chart_tangent_coord _ _ hc).2]
  exact project_tangent (X.parent V x) ⟨z x, hz x⟩

omit [Fintype G] [Fintype G'] in
private theorem affine_chart_field (Φ : Config G n → 𝕜)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1)
    (z : TangentFields (fun x : X.free B m => X.parent V x))
    (h : Φ (chartFromAmbient X B m V η (fun x => (z x : Amb n))) ≠ 0)
    (r : X.rows B m) :
    let q := chartFromAmbient X B m V η (fun x => (z x : Amb n))
    let F : X.rows B m → Amb n := fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r
    X.affineAt ⟨B, m, V, q⟩ (X.coord V q) r =
      affineField (X.matD B m) F (fun x => (z x : Amb n)) r := by
  intro q F
  unfold StepOn.affineAt affineField
  rw [affine_chart]
  congr 1
  rw [← Finset.sum_coe_sort (X.free B m) (fun x => X.rowK r x • X.coord V q x)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [coord_chart X B m V η Φ hcap (fun x => (z x : Amb n))
      (fun x : X.free B m => (z x).property) h x]
    rfl

omit [Fintype G] [Fintype G'] in
private theorem integral_chart_affine (hn : 0 < n) (Φ : Config G n → 𝕜)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1) :
    let F : X.rows B m → Amb n := fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r
    (∫ ξ, Φ (X.chartConfig B m V η ξ) *
      X.freeAffineFactor ⟨B, m, V, X.chartConfig B m V η ξ⟩ ∂X.chartMeasure B m V) =
      (chartJ0 n ^ (X.free B m).card : ℝ) •
        ∫ z : TangentFields (fun x : X.free B m => X.parent V x),
          Real.exp (-X.b * (∑ r, ‖affineField (X.matD B m) F
            (fun x => (z x : Amb n)) r‖ ^ 2) / 2) •
          chartTest X B m V η Φ (fun x => (z x : Amb n)) := by
  classical
  intro F
  rw [chartMeasure_density X B m V hn]
  have hd : Measurable (fun z : TangentFields (fun x : X.free B m => X.parent V x) =>
      ENNReal.ofReal (∏ x : X.free B m, chartJ0 n * chartDensity (X.parent V x) (z x))) :=
    (Finset.measurable_prod (Finset.univ : Finset (X.free B m)) fun x _ => measurable_const.mul
      ((measurable_chartDensity (X.parent V x)).comp (measurable_pi_apply x))).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  let q := X.chartConfig B m V η z
  have hi : 0 ≤ ∏ x : X.free B m, chartJ0 n * chartDensity (X.parent V x) (z x) :=
    Finset.prod_nonneg fun x _ => mul_nonneg (chartJ0_pos hn).le (chartDensity_nonneg _ _)
  dsimp only
  rw [ENNReal.toReal_ofReal hi, ← smul_mul_assoc,
    chart_density_on_cap X B m V η Φ hcap z]
  have hq : chartFromAmbient X B m V η (fun x => (z x : Amb n)) = q := rfl
  by_cases h : Φ q = 0
  · simp only [chartTest, hq, h, zero_mul, smul_zero]
  · have hf : X.freeAffineFactor ⟨B, m, V, q⟩ =
        ((Real.exp (-X.b * (∑ r, ‖affineField (X.matD B m) F
          (fun x => (z x : Amb n)) r‖ ^ 2) / 2) : ℝ) : 𝕜) := by
      unfold StepOn.freeAffineFactor
      rw [← Finset.sum_coe_sort (X.rows B m) (fun r => ‖X.affineAt ⟨B, m, V, q⟩
        (X.coord V q) r‖ ^ 2)]
      rw [← hq]
      have he (r : X.rows B m) := affine_chart_field X B m V η Φ hcap z h r
      dsimp only at he
      simp_rw [he]
      congr 2
      ring
    rw [hf]
    simp only [RCLike.real_smul_eq_coe_mul]
    ring


omit [Fintype G] [Fintype G'] in
private theorem mean_chart (z : X.free B m → Amb n) (x : X.free B m) :
    X.mu ⟨B, m, V, chartFromAmbient X B m V η z⟩ x =
      tangentMean (X.matD B m) (X.matC B m) (fun y => X.parent V y)
        (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r) x := by
  classical
  simp only [StepOn.mu, dite_eq_left x.property, affine_chart]

omit [Fintype G] [Fintype G'] in
private theorem residual_chart (z : X.free B m → Amb n) (r : X.rows B m) :
    X.resid ⟨B, m, V, chartFromAmbient X B m V η z⟩ r =
      affineField (X.matD B m) (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r)
        (tangentMean (X.matD B m) (X.matC B m) (fun y => X.parent V y)
          (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r)) r := by
  classical
  unfold StepOn.resid StepOn.affineAt affineField
  rw [affine_chart]
  congr 1
  rw [← Finset.sum_coe_sort (X.free B m)
    (fun x => X.rowK r x • X.mu ⟨B, m, V, chartFromAmbient X B m V η z⟩ x)]
  exact Finset.sum_congr rfl fun x _ => by rw [mean_chart]; rfl

omit [Fintype G] [Fintype G'] in
private theorem sample_eq_chart (Z : X.free B m × Fin n → ℝ) :
    X.sample B m V η Z =
      chartFromAmbient X B m V η (tangentSample (fun y : X.free B m => X.parent V y)
        (tangentMean (X.matD B m) (X.matC B m) (fun y => X.parent V y)
          (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r)) X.eps Z) := by
  classical
  have hm (x : X.free B m) :
      X.mu ⟨B, m, V, X.withFixed B m V η⟩ x =
        tangentMean (X.matD B m) (X.matC B m) (fun y => X.parent V y)
          (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r) x := by
    simp only [StepOn.mu, dite_eq_left x.property]
  simp only [StepOn.sample, hm]
  rfl


noncomputable abbrev meanField :=
  tangentMean (X.matD B m) (X.matC B m) (fun y => X.parent V y)
    (fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r)

open Classical in
omit [Fintype G] in
theorem pointwise_integral (hn : 0 < n) (hb : 0 < X.b) (Φ : Config G n → 𝕜)
    (hm : Measurable Φ) (hΦ : ∃ C, ∀ q, ‖Φ q‖ ≤ C)
    (hcap : ∀ q, Φ q ≠ 0 → ∀ x ∈ X.free B m, X.turnSq V q x < 1)
    (hC : (X.matC B m).PosDef) (hD : ((X.matD B m)ᵀ * X.matD B m).PosDef)
    (hCorrection : ∀ q : Config G n,
      let s : StepState n G G' := ⟨B, m, V, q⟩
      let E := X.free B m
      let C := X.matC B m
      let D := X.matD B m
      let T := fun x : E => X.parent V x
      X.total s {.mat 0, .mat 1, .mat 2, .res} =
        ((((n : ℝ) - 1) / 2 * Real.log C.det - ∑ x ∈ E, X.nu B m x +
        Real.log (1 + C * radialError C T).det / 2 +
        X.b / 2 * (fieldForm (tangentError D C T) (fun x => X.coord V q x) -
          fieldForm (tangentError D C T) (fun x => X.mu s x)) : ℝ) : 𝕜)) :
    (∫ ξ, Φ (X.chartConfig B m V η ξ) *
      X.freeAffineFactor ⟨B, m, V, X.chartConfig B m V η ξ⟩ ∂X.chartMeasure B m V) =
      X.freeVolume B m * ∫ Z, X.freeNoiseIntegrand ⟨B, m, V, X.sample B m V η Z⟩ Φ
        ∂X.noise n B m := by
  let E := X.free B m
  let C := X.matC B m
  let D := X.matD B m
  let T := fun x : E => X.parent V x
  let F : X.rows B m → Amb n := fun r => X.affine ⟨B, m, V, X.withFixed B m V η⟩ r
  let μ := meanField X B m V η
  let test := chartTest X B m V η Φ
  let ν := ∑ x ∈ E, X.nu B m x
  let N := (1 + C * radialError C T).det
  let S := -X.b * (∑ r, ‖affineField D F μ r‖ ^ 2) / 2
  have hp : 0 < N := (TangentGaussian.proof E (X.rows B m) n T D C hC).2.1
  rw [integral_chart_affine X B m V η hn Φ hcap]
  rw [tangentIntegral_RCLike n T D C F X.b test hC hD hb
    (chartTest_measurable X B m V η Φ hm) (chartTest_bound X B m V η Φ hΦ hcap)]
  rw [smul_smul, ← integral_smul, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun Z => ?_
  let z := tangentSample T μ X.eps Z
  let q := chartFromAmbient X B m V η z
  have hq : X.sample B m V η Z = q := sample_eq_chart X B m V η Z
  have hz (x : E) : z x ∈ Bg.SpinTangent (T x) :=
    (TangentIntegral.proof E (X.rows B m) n T D C F X.b (fun _ => 0) hC hD hb
      measurable_const ⟨0, by simp⟩).1 Z x
  have hj : test z = Φ q * (chartJac X B m V q : 𝕜) := rfl
  dsimp only
  rw [hq, Fintype.card_coe]
  change (chartJ0 n ^ E.card *
      ((2 * Real.pi / X.b) ^ (((n : ℝ) - 1) * E.card / 2) *
        C.det ^ (((n : ℝ) - 1) / 2) * √N * Real.exp S)) •
      (Real.exp (X.b * (fieldForm (tangentError D C T) z -
        fieldForm (tangentError D C T) μ) / 2) • test z) = _
  rw [hj]
  by_cases hφ : Φ q = 0
  · simp [hφ, StepOn.freeNoiseIntegrand]
  have hcoord (x : E) : X.coord V q x = z x := by
    exact coord_chart X B m V η Φ hcap z hz hφ x
  have hres : -(X.b / 2) * ∑ r ∈ X.rows B m, ‖X.resid ⟨B, m, V, q⟩ r‖ ^ 2 = S := by
    rw [← Finset.sum_coe_sort (X.rows B m) (fun r => ‖X.resid ⟨B, m, V, q⟩ r‖ ^ 2)]
    simp_rw [q, residual_chart X B m V η z]
    unfold S
    ring
  let e := X.b * (fieldForm (tangentError D C T) z - fieldForm (tangentError D C T) μ) / 2
  have hcor := hCorrection q
  simp only [hcoord, q, mean_chart X B m V η z] at hcor
  have hcor' : X.total ⟨B, m, V, q⟩ {.mat 0, .mat 1, .mat 2, .res} =
      ((((n : ℝ) - 1) / 2 * Real.log C.det - ν + Real.log N / 2 + e : ℝ) : 𝕜) := by
    rw [hcor]
    congr 1
    ring
  rw [StepOn.freeNoiseIntegrand, hcor', hres, StepOn.freeVolume]
  have he (v : ℝ) : NormedSpace.exp (v : 𝕜) = (Real.exp v : 𝕜) := by
    simpa only [RCLike.algebraMap_eq_ofReal, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal v).symm
  rw [he]
  simp only [RCLike.real_smul_eq_coe_mul]
  have hnorm := normalization n E.card X.b C.det N ν S e hb hC.det_pos hp
  have hc := congrArg (fun r : ℝ => (r : 𝕜)) hnorm
  change ((chartJ0 n ^ E.card *
      ((2 * Real.pi / X.b) ^ (((n : ℝ) - 1) * E.card / 2) *
        C.det ^ (((n : ℝ) - 1) / 2) * √N * Real.exp S) : ℝ) : 𝕜) *
        ((Real.exp e : 𝕜) * (Φ q * (chartJac X B m V q : 𝕜))) =
      ((gaussVol n X.b ^ E.card * Real.exp ν : ℝ) : 𝕜) *
        ((Φ q * ((Real.exp S * chartJac X B m V q : ℝ) : 𝕜)) *
        (Real.exp (((n : ℝ) - 1) / 2 * Real.log C.det - ν + Real.log N / 2 + e) : 𝕜))
  simp only [RCLike.ofReal_mul] at hc ⊢
  linear_combination (Φ q * (chartJac X B m V q : 𝕜)) * hc

end SigmaModel.FreeGaussian




