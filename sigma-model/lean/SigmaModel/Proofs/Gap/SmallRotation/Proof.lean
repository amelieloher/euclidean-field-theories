module

public import SigmaModel.Statements.Gap.SmallRotation
public import SigmaModel.Proofs.Gap.SmallRotation.Cayley
public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Haar
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# `GapSmallRotation`: random rotations with slow paths, P2:L6213–6215

The rotation is Haar distributed on `SO(n)`. Near the identity (a neighbourhood of positive
mass) it is joined to the identity by the Cayley path; elsewhere the path jumps at time `0`.
The paper uses the logarithm; the Cayley transform serves the same purpose.

`GapSmallRotation.exists_isometric` adds that the maps of one spin preserve chords.
-/

public section

open MeasureTheory Matrix

namespace SigmaModel.GapSmallRotation

open Bg.HaarAverage

variable {n : ℕ}

private theorem op_eq_rotate (g : Rotation n) (q : Sph n) :
    op g.1 (q : Amb n) = (rotate g q : Amb n) := by
  rw [rotate_val, op, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  rfl

private theorem norm_op (g : Rotation n) (v : Amb n) : ‖op g.1 v‖ = ‖v‖ := by
  have hu : g.1 ∈ unitary (Matrix (Fin n) (Fin n) ℝ) :=
    (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
  exact Unitary.norm_map ⟨op g.1, Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℝ)) hu⟩ v

/-- A rotation preserves chords. -/
theorem isometry_rotate (g : Rotation n) : Isometry (rotate g) := by
  refine Isometry.of_dist_eq fun q q' => ?_
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← op_eq_rotate,
    ← op_eq_rotate, ← map_sub, norm_op]

/-- A fixed rotation preserves the uniform law of one spin. -/
theorem measurePreserving_rotate (g : Rotation n) :
    MeasurePreserving (rotate g) (sphUnif n) (sphUnif n) := by
  let f : Amb n →ₗᵢ[ℝ] Amb n := ⟨(op g.1).toLinearMap, norm_op g⟩
  have h : rotate g = rotSpin (f.toLinearIsometryEquiv rfl) := by
    funext q
    exact Subtype.ext (op_eq_rotate g q).symm
  rw [h]
  exact Bg.SphereUniform.proof n _

private theorem continuous_opMatrix : Continuous (op (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap

private theorem measurable_path [MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)]
    [BorelSpace (Matrix (Fin n) (Fin n) ℝ)] :
    Measurable (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ => path p.1 p.2) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hinv : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) := by
    have h : (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
      funext A
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [h]
    exact (continuous_id.matrix_det.measurable.inv).smul
      continuous_id.matrix_adjugate.measurable
  have hgen : Measurable (generator (n := n)) :=
    (measurable_const.sub measurable_id).mul (hinv.comp (measurable_const.add measurable_id))
  have hA : Measurable (fun p : ℝ × Matrix (Fin n) (Fin n) ℝ => p.1 • generator p.2) :=
    measurable_fst.smul (hgen.comp measurable_snd)
  exact (measurable_const.sub hA).mul (hinv.comp (measurable_const.add hA))

/-- The set of rotations near the identity. -/
private def nearOne (n : ℕ) (δ : ℝ) : Set (Rotation n) := {g | ‖op (g.1 - 1)‖ < δ}

private theorem isOpen_nearOne (δ : ℝ) : IsOpen (nearOne n δ) :=
  isOpen_lt (continuous_opMatrix.comp (continuous_subtype_val.sub continuous_const)).norm
    continuous_const

private theorem one_mem_nearOne {δ : ℝ} (hδ : 0 < δ) : (1 : Rotation n) ∈ nearOne n δ := by
  change ‖op ((1 : Matrix (Fin n) (Fin n) ℝ) - 1)‖ < δ
  simpa [op] using hδ

private theorem orthogonal (g : Rotation n) : g.1 ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1

private theorem near_of_mem {δ : ℝ} {g : Rotation n} (h : g ∈ nearOne n δ) : Near δ g.1 :=
  le_of_lt h

open Classical in
/-- The rotation at time `t` on the way to `g`. -/
private noncomputable def turn {δ : ℝ} (hδ : δ ≤ 1 / 2) (t : ℝ) (g : Rotation n) : Rotation n :=
  if h : g ∈ nearOne n δ then
    ⟨path t g.1, path_mem (orthogonal g) (near_of_mem h) hδ t⟩
  else if t = 0 then 1 else g

private theorem turn_val {δ : ℝ} (hδ : δ ≤ 1 / 2) {t : ℝ} {g : Rotation n}
    (h : g ∈ nearOne n δ) : (turn hδ t g).1 = path t g.1 := by
  rw [turn, dite_eq_left h]

private theorem turn_zero {δ : ℝ} (hδ : δ ≤ 1 / 2) (g : Rotation n) : turn hδ 0 g = 1 := by
  by_cases h : g ∈ nearOne n δ
  · exact Subtype.ext ((turn_val hδ h).trans (path_zero _))
  · rw [turn, dite_eq_right h, ite_eq_left rfl]

private theorem turn_one {δ : ℝ} (hδ : δ ≤ 1 / 2) (g : Rotation n) : turn hδ 1 g = g := by
  by_cases h : g ∈ nearOne n δ
  · exact Subtype.ext ((turn_val hδ h).trans (path_one (near_of_mem h) hδ))
  · rw [turn, dite_eq_right h, ite_eq_right one_ne_zero]

private theorem measurable_turn {δ : ℝ} (hδ : δ ≤ 1 / 2)
    [MeasurableSpace (Rotation n)] [BorelSpace (Rotation n)]
    [MeasurableSpace (Matrix (Fin n) (Fin n) ℝ)] [BorelSpace (Matrix (Fin n) (Fin n) ℝ)]
    {X : Type*} [MeasurableSpace X] {τ : X → ℝ} {g : X → Rotation n} (hτ : Measurable τ)
    (hg : Measurable g) : Measurable (fun x => (turn hδ (τ x) (g x)).1) := by
  classical
  have h : (fun x => (turn hδ (τ x) (g x)).1) = fun x =>
      if g x ∈ nearOne n δ then path (τ x) (g x).1 else if τ x = 0 then 1 else (g x).1 := by
    funext x
    by_cases h : g x ∈ nearOne n δ
    · rw [turn_val hδ h, ite_eq_left h]
    · rw [turn, dite_eq_right h, ite_eq_right h]
      split_ifs <;> rfl
  rw [h]
  have hval : Measurable (fun x => (g x).1) := continuous_subtype_val.measurable.comp hg
  have hpath : Measurable (fun x => path (τ x) (g x).1) :=
    Measurable.comp (g := fun p : ℝ × Matrix (Fin n) (Fin n) ℝ => path p.1 p.2)
      (f := fun x => (τ x, (g x).1)) measurable_path (hτ.prodMk hval)
  have hB : MeasurableSet {x | g x ∈ nearOne n δ} := hg (isOpen_nearOne δ).measurableSet
  have h0 : MeasurableSet {x | τ x = 0} := hτ (measurableSet_singleton 0)
  exact Measurable.ite hB hpath (Measurable.ite h0 measurable_const hval)

private theorem measurable_act {δ : ℝ} (hδ : δ ≤ 1 / 2)
    [MeasurableSpace (Rotation n)] [BorelSpace (Rotation n)] :
    Measurable (fun p : ℝ × (Rotation n × Sph n) => rotate (turn hδ p.1 p.2.1) p.2.2) := by
  let : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
  have : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hc : Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × Amb n => op z.1 z.2) :=
    (continuous_opMatrix.comp continuous_fst).clm_apply continuous_snd
  have hq : Measurable (fun p : ℝ × (Rotation n × Sph n) => (p.2.2 : Amb n)) :=
    continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
  have hM : Measurable (fun p : ℝ × (Rotation n × Sph n) => (turn hδ p.1 p.2.1).1) :=
    measurable_turn hδ measurable_fst (measurable_fst.comp measurable_snd)
  have hop : Measurable (fun p : ℝ × (Rotation n × Sph n) =>
      op (turn hδ p.1 p.2.1).1 (p.2.2 : Amb n)) :=
    Measurable.comp (g := fun z : Matrix (Fin n) (Fin n) ℝ × Amb n => op z.1 z.2)
      (f := fun p : ℝ × (Rotation n × Sph n) => ((turn hδ p.1 p.2.1).1, (p.2.2 : Amb n)))
      hc.measurable (hM.prodMk hq)
  have h : Measurable (fun p : ℝ × (Rotation n × Sph n) =>
      (rotate (turn hδ p.1 p.2.1) p.2.2 : Amb n)) := by
    have e : (fun p : ℝ × (Rotation n × Sph n) =>
        (rotate (turn hδ p.1 p.2.1) p.2.2 : Amb n)) =
        fun p => op (turn hδ p.1 p.2.1).1 (p.2.2 : Amb n) :=
      funext fun p => (op_eq_rotate _ _).symm
    rw [e]
    exact hop
  exact h.subtype_mk

private theorem lipschitz_turn {δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hδ0 : 0 ≤ δ) (h2δ : 2 * δ ≤ ε)
    {g : Rotation n} (hg : g ∈ nearOne n δ) (q : Sph n) :
    LipschitzOnWith ε.toNNReal (fun t => rotate (turn hδ t g) q) (Set.Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
  have hε : 0 ≤ ε := by linarith
  rw [Subtype.dist_eq, dist_eq_norm, ← op_eq_rotate, ← op_eq_rotate, turn_val hδ hg,
    turn_val hδ hg, Real.coe_toNNReal _ hε, Real.dist_eq]
  refine (norm_path_sub (orthogonal g) (near_of_mem hg) hδ0 hδ s t _).trans ?_
  rw [norm_eq_of_mem_sphere q, mul_one]
  exact mul_le_mul_of_nonneg_right h2δ (abs_nonneg _)

/-- `GapSmallRotation` with one more clause: every `act (t, (o, ·))` preserves chords.
The middle arc of P2:L6219–6223, which applies `act (1, (o, ·))` to a moving path, needs it for
the speed of that path. -/
theorem exists_isometric (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ (O : Type) (_ : MeasurableSpace O) (η : Measure O) (_ : IsProbabilityMeasure η)
      (act : ℝ × (O × Sph n) → Sph n) (B : Set O),
      Measurable act ∧ MeasurableSet B ∧ η B ≠ 0 ∧
      (∀ o q, act (0,(o,q)) = q) ∧
      (∀ q, η.map (fun o => act (1,(o,q))) = sphUnif n) ∧
      (∀ o ∈ B, (∀ t ∈ Set.Icc (0:ℝ) 1,
          (sphUnif n).map (fun q => act (t,(o,q))) = sphUnif n) ∧
        ∀ q, LipschitzOnWith ε.toNNReal (fun t => act (t,(o,q))) (Set.Icc 0 1)) ∧
      ∀ t o, Isometry (fun q => act (t,(o,q))) := by
  let : MeasurableSpace (Rotation n) := borel (Rotation n)
  have : BorelSpace (Rotation n) := ⟨rfl⟩
  obtain ⟨μ, hprob, hhaar, hright, -⟩ := Bg.RotationGroup.proof n
  have hδ0 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  have hδ : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h2δ : 2 * min (ε / 2) (1 / 2) ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
  have hB := isOpen_nearOne (n := n) (min (ε / 2) (1 / 2))
  refine ⟨Rotation n, inferInstance, μ, hprob,
    fun p => rotate (turn hδ p.1 p.2.1) p.2.2, nearOne n _, measurable_act hδ, hB.measurableSet,
    hB.measure_ne_zero μ ⟨1, one_mem_nearOne hδ0⟩, ?_, ?_, ?_,
    fun t o => isometry_rotate (turn hδ t o)⟩
  · intro o q
    change rotate (turn hδ 0 o) q = q
    rw [turn_zero]
    refine Subtype.ext ?_
    rw [rotate_val]
    simp [Matrix.toLpLin_one]
  · intro q
    simp only [turn_one]
    exact (orbit_measurePreserving hn μ q).map_eq
  · intro o ho
    exact ⟨fun t _ => (measurePreserving_rotate (turn hδ t o)).map_eq,
      fun q => lipschitz_turn hδ hδ0.le h2δ ho q⟩

end SigmaModel.GapSmallRotation

namespace SigmaModel

theorem GapSmallRotation.proof : GapSmallRotation.Stmt := by
  intro n hn ε hε
  obtain ⟨O, mO, η, hη, act, B, h1, h2, h3, h4, h5, h6, -⟩ :=
    GapSmallRotation.exists_isometric n hn ε hε
  exact ⟨O, mO, η, hη, act, B, h1, h2, h3, h4, h5, h6⟩

end SigmaModel
