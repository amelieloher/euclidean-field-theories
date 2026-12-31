module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Compact
public import SigmaModel.Statements.Bg.Sphere.RotationGroup
public import SigmaModel.Defs.Spins
public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Coupling
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Rotations of one spin for `CompactObservedReplacement` (P2:L1708–1722)

The rotation group as a compact mark space with its Haar probability, its action on spins as a
continuous family of operators, conjugation by an orthogonal map, and transitivity.
-/

@[expose] public section

open MeasureTheory SigmaModel.Bg.HaarAverage SigmaModel.Compact

namespace SigmaModel.CompactObservedReplacement

noncomputable section

/-- The mark space of one site. -/
abbrev G := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The ambient space of one spin. -/
abbrev E := Amb 3

scoped instance : MeasurableSpace G := borel G

scoped instance : BorelSpace G := ⟨rfl⟩

scoped instance : CompactSpace G := Bg.RotationGroupCompact.proof 3

scoped instance : ContinuousInv G :=
  ⟨by
    refine Continuous.subtype_mk (f := fun g : G => (g⁻¹).1) ?_ fun g => (g⁻¹).2
    have h : (fun g : G => (g⁻¹).1) = fun g : G => g.1.transpose := by
      funext g
      exact rotation_inv_val g
    rw [h]
    exact continuous_subtype_val.matrix_transpose⟩

scoped instance : IsTopologicalGroup G where
  continuous_mul := (Submonoid.continuousMul _).continuous_mul
  continuous_inv := continuous_inv

scoped instance : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))

scoped instance : SecondCountableTopology G :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The Haar probability of the rotation group. -/
def haar : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

scoped instance : haar.IsHaarMeasure :=
  inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)).IsHaarMeasure

scoped instance : IsProbabilityMeasure haar :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩

scoped instance : haar.IsMulRightInvariant :=
  ⟨fun g => by
    have : IsProbabilityMeasure (haar.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_id.mul_const g).aemeasurable).2
        inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haar.map (· * g)) haar⟩

/-- A rotation as an operator. -/
def opL : (Matrix (Fin 3) (Fin 3) ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap

def op (g : G) : E →L[ℝ] E := opL g.1

theorem op_apply (g : G) (v : E) : op g v = Matrix.toEuclideanLin g.1 v := rfl

theorem continuous_op : Continuous op :=
  opL.continuous_of_finiteDimensional.comp continuous_subtype_val

theorem op_mul (g h : G) (v : E) : op (g * h) v = op g (op h v) :=
  rotation_mul_apply g h v

@[simp] theorem op_one (v : E) : op 1 v = v := by
  rw [op_apply]
  change Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v
  simp [Matrix.toLpLin_one]

theorem op_inv_op (g : G) (v : E) : op g⁻¹ (op g v) = v := by
  rw [← op_mul, inv_mul_cancel, op_one]

theorem op_op_inv (g : G) (v : E) : op g (op g⁻¹ v) = v := by
  rw [← op_mul, mul_inv_cancel, op_one]

/-- The action on a unit spin. -/
def turnSpin (g : G) : Sph 3 ≃ Sph 3 where
  toFun := rotate g
  invFun := rotate g⁻¹
  left_inv q := Subtype.ext (op_inv_op g (q : E))
  right_inv q := Subtype.ext (op_op_inv g (q : E))

theorem turnSpin_val (g : G) (q : Sph 3) : (turnSpin g q : E) = op g q := rfl

theorem turnSpin_symm (g : G) : (turnSpin g).symm = turnSpin g⁻¹ :=
  Equiv.ext fun _ => rfl

@[simp] theorem turnSpin_one (q : Sph 3) : turnSpin 1 q = q :=
  Subtype.ext (op_one (q : E))

@[simp] theorem norm_op (g : G) (v : E) : ‖op g v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have h1 := norm_eq_of_mem_sphere (turnSpin g (unitSpin v hv))
  rw [turnSpin_val] at h1
  change ‖op g (‖v‖⁻¹ • v)‖ = 1 at h1
  rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr hv)] at h1

theorem continuous_turnSpin : Continuous fun z : G × Sph 3 => turnSpin z.1 z.2 := by
  apply Continuous.subtype_mk
  exact (continuous_op.comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)

/-- A rotation as a linear isometry. -/
def iso (g : G) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofLinearMap (op g).toLinearMap (op g⁻¹).toLinearMap
    (LinearMap.ext fun v => op_op_inv g v) (LinearMap.ext fun v => op_inv_op g v)
  norm_map' v := norm_op g v

theorem iso_apply (g : G) (v : E) : iso g v = op g v := rfl

theorem rotSpin_iso (g : G) (q : Sph 3) : rotSpin (iso g) q = turnSpin g q := rfl

theorem iso_det (g : G) : LinearMap.det ((iso g).toLinearEquiv : E →ₗ[ℝ] E) = 1 := by
  change LinearMap.det (Matrix.toEuclideanLin g.1) = 1
  rw [LinearMap.det_toLpLin]
  exact (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2

/-- An orientation preserving linear isometry is a rotation. -/
theorem exists_rotation_of_isometry (f : E ≃ₗᵢ[ℝ] E)
    (hf : LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E) = 1) : ∃ g : G, ∀ v, op g v = f v := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm (f.toLinearEquiv : E →ₗ[ℝ] E)
  have hA : Matrix.toEuclideanLin A = (f.toLinearEquiv : E →ₗ[ℝ] E) :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have horth : A.transpose * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA]
    ext1 x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right]
    exact f.inner_map_map y x
  have hdet : A.det = 1 := by
    rw [← LinearMap.det_toLpLin 2 A]
    exact (congrArg LinearMap.det hA).trans hf
  refine ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 horth, hdet⟩⟩, fun v => ?_⟩
  change Matrix.toEuclideanLin A v = f v
  rw [hA]
  rfl

theorem exists_conj (a : E ≃ₗᵢ[ℝ] E) (g : G) :
    ∃ h : G, ∀ v, op h v = a (op g (a.symm v)) := by
  refine exists_rotation_of_isometry ((a.symm.trans (iso g)).trans a) ?_
  have h : (((a.symm.trans (iso g)).trans a).toLinearEquiv : E →ₗ[ℝ] E) =
      (a.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ ((iso g).toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ
        (a.toLinearEquiv.symm : E →ₗ[ℝ] E) := rfl
  rw [h, LinearMap.det_conj, iso_det]

theorem op_injective {g h : G} (e : ∀ v, op g v = op h v) : g = h := by
  apply Subtype.ext
  apply Matrix.toEuclideanLin.injective
  exact LinearMap.ext fun v => e v

/-- Conjugation of a rotation by an orthogonal map. -/
def conj (a : E ≃ₗᵢ[ℝ] E) (g : G) : G := (exists_conj a g).choose

theorem op_conj (a : E ≃ₗᵢ[ℝ] E) (g : G) (v : E) : op (conj a g) v = a (op g (a.symm v)) :=
  (exists_conj a g).choose_spec v

theorem op_conj_apply (a : E ≃ₗᵢ[ℝ] E) (g : G) (v : E) : op (conj a g) (a v) = a (op g v) := by
  rw [op_conj, a.symm_apply_apply]

@[simp] theorem conj_one (a : E ≃ₗᵢ[ℝ] E) : conj a 1 = 1 :=
  op_injective fun v => by rw [op_conj]; simp

theorem conj_mul (a : E ≃ₗᵢ[ℝ] E) (g h : G) : conj a (g * h) = conj a g * conj a h :=
  op_injective fun v => by
    rw [op_mul, op_conj, op_conj, op_conj, op_mul, a.symm_apply_apply]

theorem conj_symm_conj (a : E ≃ₗᵢ[ℝ] E) (g : G) : conj a.symm (conj a g) = g :=
  op_injective fun v => by simp [op_conj]

theorem conj_conj_symm (a : E ≃ₗᵢ[ℝ] E) (g : G) : conj a (conj a.symm g) = g :=
  op_injective fun v => by simp [op_conj]

theorem continuous_conj (a : E ≃ₗᵢ[ℝ] E) : Continuous (conj a) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm (a.toLinearEquiv : E →ₗ[ℝ] E)
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.toEuclideanLin.symm (a.symm.toLinearEquiv : E →ₗ[ℝ] E)
  have h (g : G) : (conj a g).1 = A * g.1 * B := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, A, B, LinearEquiv.apply_symm_apply]
    exact op_conj a g v
  refine Continuous.subtype_mk (f := fun g => (conj a g).1) ?_ fun g => (conj a g).2
  simp only [h]
  exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const

/-- Conjugation as a homeomorphism of the mark space. -/
def conjHomeo (a : E ≃ₗᵢ[ℝ] E) : G ≃ₜ G where
  toFun := conj a
  invFun := conj a.symm
  left_inv := conj_symm_conj a
  right_inv := conj_conj_symm a
  continuous_toFun := continuous_conj a
  continuous_invFun := continuous_conj a.symm

theorem measurePreserving_conj (a : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (conj a) haar haar := by
  let e : G ≃* G := { (conjHomeo a).toEquiv with map_mul' := conj_mul a }
  have h : (haar.map e).IsHaarMeasure :=
    e.isHaarMeasure_map haar (continuous_conj a) (continuous_conj a.symm)
  have : IsProbabilityMeasure (haar.map e) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_conj a).measurable.aemeasurable).2
      inferInstance
  exact ⟨(continuous_conj a).measurable,
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haar.map e) haar⟩

/-- The rotations act transitively on unit spins. -/
theorem exists_turnSpin (a b : Sph 3) : ∃ g : G, turnSpin g a = b := by
  obtain ⟨S, -, hS⟩ := Bg.ShortestRotationCoupling.proof 3 (by norm_num)
  obtain ⟨hnorm, hdet, hab, -, -⟩ := hS a b
  let A := S (a, b)
  have hinner := (LinearMap.norm_map_iff_inner_map_map (Matrix.toEuclideanLin A)).1 hnorm
  have horth : A.transpose * A = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one,
      ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext1 x
    apply ext_inner_left ℝ
    intro y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right] using
      (hinner y x)
  refine ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 horth, hdet⟩⟩, ?_⟩
  exact Subtype.ext hab

/-- A linear isometry of one spin has determinant of absolute value one. -/
theorem abs_det_isometry (f : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h : b.toBasis.det (b.map f) = LinearMap.det (f.toLinearEquiv : E →ₗ[ℝ] E) := by
    have h1 := Module.Basis.det_comp_basis b.toBasis b.toBasis
      (f.toLinearEquiv : E →ₗ[ℝ] E)
    have h2 : (⇑(f.toLinearEquiv : E →ₗ[ℝ] E) ∘ ⇑b.toBasis) = ⇑(b.map f) := by
      funext i
      simp
    rwa [h2] at h1
  rcases b.det_to_matrix_orthonormalBasis_real (b.map f) with h1 | h1 <;>
    rw [← h, h1] <;> simp

end

end SigmaModel.CompactObservedReplacement
