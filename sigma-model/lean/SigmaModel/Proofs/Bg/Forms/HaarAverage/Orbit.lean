module

public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Coupling
public import SigmaModel.Statements.Bg.Sphere.RotationGroup
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.Matrix

/-! The Haar orbit law for `FormAverageSmooth` (L228–L231). -/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace

namespace SigmaModel.Bg.HaarAverage

/-- The rotation group acting on one spin. -/
abbrev Rotation (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

theorem rotation_mul_apply {n : ℕ} (g h : Rotation n) (v : Amb n) :
    Matrix.toEuclideanLin (g * h).1 v =
      Matrix.toEuclideanLin g.1 (Matrix.toEuclideanLin h.1 v) := by
  change Matrix.toEuclideanLin (g.1 * h.1) v = _
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem rotation_norm {n : ℕ} (g : Rotation n) (v : Amb n) :
    ‖Matrix.toEuclideanLin g.1 v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  change inner ℝ x ((Matrix.toEuclideanLin g.1ᵀ ∘ₗ Matrix.toEuclideanLin g.1) y) = _
  rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]

private noncomputable def rotationIsometry {n : ℕ} (g : Rotation n) : Amb n ≃ₗᵢ[ℝ] Amb n where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin g.1)
    (Matrix.toEuclideanLin g⁻¹.1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, mul_inv_cancel]
      simp [Matrix.toLpLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, inv_mul_cancel]
      simp [Matrix.toLpLin_one])
  norm_map' := rotation_norm g

/-- The orthogonal matrix action on a unit spin. -/
noncomputable def rotate {n : ℕ} (g : Rotation n) (q : Sph n) : Sph n :=
  ⟨Matrix.toEuclideanLin g.1 q, by
    simpa only [Metric.mem_sphere, dist_zero_right, rotation_norm] using q.2⟩

theorem rotate_val {n : ℕ} (g : Rotation n) (q : Sph n) :
    (rotate g q : Amb n) = Matrix.toEuclideanLin g.1 q := rfl

@[simp] theorem rotate_mul {n : ℕ} (g h : Rotation n) (q : Sph n) :
    rotate (g * h) q = rotate g (rotate h q) :=
  Subtype.ext (rotation_mul_apply g h q)

theorem rotation_inv_val {n : ℕ} (g : Rotation n) :
    g⁻¹.1 = g.1ᵀ := by
  change g.1ᴴ = g.1ᵀ
  exact Matrix.conjTranspose_eq_transpose_of_trivial _

/-- Multiplication by a fixed rotation is measurable. -/
theorem rotation_measurableMul {n : ℕ} [MeasurableSpace (Rotation n)]
    [BorelSpace (Rotation n)] : MeasurableMul (Rotation n) :=
  ⟨fun g => ((continuous_const.matrix_mul continuous_subtype_val).subtype_mk
    (fun h : Rotation n => (g * h).2)).measurable,
  fun g => ((continuous_subtype_val.matrix_mul continuous_const).subtype_mk
    (fun h : Rotation n => (h * g).2)).measurable⟩

private theorem continuous_rotate {n : ℕ} :
    Continuous (fun z : Rotation n × Sph n => rotate z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Rotation n × Sph n => Matrix.toEuclideanLin z.1.1 (z.2 : Amb n))
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  exact (L.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

private theorem exists_rotate {n : ℕ} (hn : 2 ≤ n) (a b : Sph n) :
    ∃ g : Rotation n, rotate g a = b := by
  obtain ⟨S, -, hS⟩ := ShortestRotationCoupling.proof n hn
  obtain ⟨hnorm, hdet, hab, -, -⟩ := hS a b
  let A := S (a, b)
  have hinner := (LinearMap.norm_map_iff_inner_map_map (Matrix.toEuclideanLin A)).1 hnorm
  have horth : Aᵀ * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext1 x
    apply ext_inner_left ℝ
    intro y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right] using
      (hinner y x)
  let g : Rotation n :=
    ⟨A, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 horth, hdet⟩⟩
  exact ⟨g, Subtype.ext hab⟩

/-- Haar probability pushes forward to sphere area at each base spin. -/
theorem orbit_measurePreserving {n : ℕ} (hn : 2 ≤ n) [MeasurableSpace (Rotation n)]
    [BorelSpace (Rotation n)] (μ : Measure (Rotation n)) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (q : Sph n) :
    MeasurePreserving (fun g => rotate g q) μ (sphUnif n) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : MeasurableMul (Rotation n) := rotation_measurableMul
  have hq : Measurable (fun g => rotate g q) :=
    (continuous_rotate.comp (continuous_id.prodMk continuous_const)).measurable
  refine ⟨hq, Measure.ext fun s hs => ?_⟩
  let f : Sph n → ℝ≥0∞ := s.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hs
  have hconst (v : Sph n) :
      ∫⁻ g, f (rotate g v) ∂μ = ∫⁻ g, f (rotate g q) ∂μ := by
    obtain ⟨g, rfl⟩ := exists_rotate hn q v
    simpa only [Function.comp_apply, rotate_mul] using
      (measurePreserving_mul_right μ g).lintegral_comp (hf.comp hq)
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := sphUnif n)
    (f := fun g v => f (rotate g v)) (hf.comp continuous_rotate.measurable).aemeasurable
  have harea (g : Rotation n) : ∫⁻ v, f (rotate g v) ∂sphUnif n = ∫⁻ v, f v ∂sphUnif n :=
    (SphereUniform.proof n (rotationIsometry g)).lintegral_comp hf
  simp only [harea, hconst, lintegral_const, measure_univ, mul_one] at hswap
  rw [Measure.map_apply hq hs]
  have hpre : (fun g => f (rotate g q)) = ((fun g => rotate g q) ⁻¹' s).indicator
      (fun _ => 1) := by
    funext g
    by_cases hg : rotate g q ∈ s <;> simp [f, hg]
  rw [hpre] at hswap
  simpa only [f, lintegral_indicator (hs.preimage hq), lintegral_indicator hs,
    lintegral_const, Measure.restrict_apply_univ, one_mul] using hswap.symm

end SigmaModel.Bg.HaarAverage
