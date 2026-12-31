module

public import SigmaModel.Proofs.Bg.Gauss.Sphere.GraphArea
public import SigmaModel.Proofs.Bg.Gauss.Sphere.Radial

/-!
# Graph and exponential sphere charts

`SphereGraphChart` is the product graph formula used at L3866–L3879.
`SphereExpChart` follows by the tangent-plane sine substitution at L1421–L1424,
for the coordinates of L1315 and L1333.
The product step is adapted from balaban-lean,
`Balaban/LargeField/Base/HemispherePi.lean` (Apache-2.0).
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SigmaModel.Bg

noncomputable section

private theorem product_chart {ι : Type*} [Fintype ι] {n : ℕ} (T : ι → Sph n)
    (ν : (i : ι) → Measure (SpinTangent (T i))) (f : (i : ι) → SpinTangent (T i) → Amb n)
    (hf : ∀ i, Measurable (f i))
    (h : ∀ i,
      ((sphUnif n).restrict {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)}).map
        (Subtype.val : Sph n → Amb n) = (ν i).map (f i)) :
    ((Measure.pi fun _ : ι => sphUnif n).restrict
      (univ.pi fun i => {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)})).map
      (fun q i => (q i : Amb n)) = (Measure.pi ν).map (fun z i => f i (z i)) := by
  let _ : IsFiniteMeasure (sphUnif n) := isFiniteMeasure_normalize _
  let μ := fun i : ι =>
    (sphUnif n).restrict {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)}
  have hμ (i : ι) : IsFiniteMeasure (μ i) := by dsimp [μ]; infer_instance
  let _ (i : ι) : SigmaFinite ((μ i).map (Subtype.val : Sph n → Amb n)) := by
    let _ := hμ i
    infer_instance
  let _ (i : ι) : SigmaFinite ((ν i).map (f i)) := by
    rw [← h i]
    exact inferInstanceAs (SigmaFinite ((μ i).map (Subtype.val : Sph n → Amb n)))
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi (μ := μ)
    (f := fun _ => (Subtype.val : Sph n → Amb n)) (fun _ => measurable_subtype_coe.aemeasurable),
    Measure.pi_map_pi (μ := ν) (fun i => (hf i).aemeasurable)]
  congr 1
  exact funext h

theorem SphereGraphChart.proof : SphereGraphChart.Stmt := by
  intro ι _ n T
  exact product_chart T _ _ (fun i => (SphereGraphArea.continuous_spinGraphChart (T i)).measurable)
    (fun i => SphereGraphArea.map_restrict_graph (T i))

private theorem finrank_spinTangent {n : ℕ} (T : Sph n) :
    Module.finrank ℝ (SpinTangent T) = n - 1 := by
  have hT : ‖(T : Amb n)‖ = 1 := by simp
  have hT0 : (T : Amb n) ≠ 0 := by
    intro h
    simp [h] at hT
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (T : Amb n))
  rw [finrank_span_singleton hT0, finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (SpinTangent T) = n at h
  omega

private theorem measurable_spinExpChart {n : ℕ} (T : Sph n) :
    Measurable (spinExpChart T) := by
  unfold spinExpChart
  exact (((Real.continuous_cos.comp continuous_norm).smul continuous_const).add
    ((Real.continuous_sinc.comp continuous_norm).smul continuous_subtype_val)).measurable

private theorem map_restrict_exp {n : ℕ} (T : Sph n) :
    ((sphUnif n).restrict {q : Sph n | 0 < inner ℝ (T : Amb n) (q : Amb n)}).map
        (Subtype.val : Sph n → Amb n) =
      (((volume : Measure (SpinTangent T)).restrict (ball 0 (Real.pi / 2))).withDensity
        (fun z => ((volume : Measure (Amb n)).toSphere univ)⁻¹ *
          ENNReal.ofReal (Real.sinc ‖z‖ ^ (n - 2)))).map (spinExpChart T) := by
  let c := ((volume : Measure (Amb n)).toSphere univ)⁻¹
  let μ : Measure (SpinTangent T) := (volume : Measure (SpinTangent T)).restrict
    (ball 0 (Real.pi / 2))
  let w : SpinTangent T → ℝ≥0∞ := fun z => c * ENNReal.ofReal (Real.sinc ‖z‖ ^ (n - 2))
  have hdim : Module.finrank ℝ (SpinTangent T) - 1 = n - 2 := by
    rw [finrank_spinTangent]
    omega
  have h := SphereRadial.map_sincRadial (E := SpinTangent T) c
  rw [hdim] at h
  change _ = (μ.withDensity w).map (spinExpChart T)
  rw [SphereGraphArea.map_restrict_graph T, ← h,
    Measure.map_map (SphereGraphArea.continuous_spinGraphChart T).measurable
      SphereRadial.continuous_sincRadial.measurable]
  apply Measure.map_congr
  filter_upwards [(withDensity_absolutelyContinuous μ w).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_ball)] with z hz
  have hz' : ‖z‖ < Real.pi / 2 := by simpa using hz
  change spinGraphChart T (SphereRadial.sincRadial z) = spinExpChart T z
  rw [spinGraphChart, SphereRadial.sqrt_one_sub_norm_sincRadial_sq z hz',
    spinExpChart, SphereRadial.sincRadial, Submodule.coe_smul]

theorem SphereExpChart.proof : SphereExpChart.Stmt := by
  intro ι _ n T
  exact product_chart T _ _ (fun i => measurable_spinExpChart (T i))
    (fun i => map_restrict_exp (T i))

end

end SigmaModel.Bg

