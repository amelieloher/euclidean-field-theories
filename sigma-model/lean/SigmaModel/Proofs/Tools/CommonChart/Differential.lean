module

public import SigmaModel.Proofs.Tools.CommonChart.Identities
public import SigmaModel.Proofs.Spin.Output.Graph
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Differentials of the open sphere graph of L3868, including its inverse on tangent
velocities, are used for the pushforward in L4022–L4056 and the pin source at L4407.
They are formulated on the tangent plane `Bg.SpinTangent` of the common pole.
-/

public section

open ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.Tools

open Bg

noncomputable section

variable {n : ℕ}

/-- The differential of the scaled graph on its fixed tangent plane. -/
@[expose] def graphDifferential (e : Sph n) (g : ℝ) (z : SpinTangent e) :
    SpinTangent e →L[ℝ] Amb n :=
  g • (SpinTangent e).subtypeL -
    ((g ^ 2 / LiftFlatScore.height g (z : Amb n)) • innerSL ℝ z).smulRight (e : Amb n)

/-- The differential formula for the scaled tangent graph. -/
theorem hasFDerivAt_graphPoint (e : Sph n) (g : ℝ) (z : SpinTangent e)
    (hz : |g| * ‖z‖ < 1) :
    HasFDerivAt (fun w : SpinTangent e => LiftFlatScore.graphPoint e g (w : Amb n))
      (graphDifferential e g z) z := by
  have hp : 0 < 1 - g ^ 2 * ‖z‖ ^ 2 := by
    have h := pow_lt_pow_left₀ hz (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (by decide : 2 ≠ 0)
    rw [mul_pow, sq_abs, one_pow] at h
    linarith
  have h := (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_smul (g ^ 2)).const_sub 1).sqrt
    hp.ne'
  have h₁ := h.smul_const (e : Amb n)
  have h₂ := ((SpinTangent e).subtypeL.hasFDerivAt (x := z)).const_smul g
  have hd := h₁.add h₂
  convert hd using 1
  · rfl
  · ext w : 1
    simp only [graphDifferential, LiftFlatScore.height, add_apply, sub_apply, smul_apply,
      smulRight_apply, innerSL_apply_apply, comp_apply, id_apply, neg_apply,
      Submodule.subtypeL_apply, id_eq]
    have hpos : √(1 - g ^ 2 * ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    change g • (w : Amb n) - (g ^ 2 / √(1 - g ^ 2 * ‖z‖ ^ 2) * inner ℝ z w) •
      (e : Amb n) = _
    rw [← neg_smul, add_comm]
    field_simp
    ring_nf
    simp [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul, neg_smul]

private theorem project_pole (e : Sph n) : SpinOutput.project e (e : Amb n) = 0 := by
  apply Subtype.ext
  simp [SpinOutput.project_coe, spinProj]

private theorem project_tangent (e : Sph n) (w : SpinTangent e) :
    SpinOutput.project e (w : Amb n) = w := by
  apply Subtype.ext
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  simp [SpinOutput.project_coe, spinProj, hw]

/-- Scaled projection inverts the differential on every tangent velocity at the graph. -/
theorem graphDifferential_rightInverse (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (z : SpinTangent e) (hz : |g| * ‖z‖ < 1) (w : Amb n)
    (hw : inner ℝ (LiftFlatScore.graphPoint e g (z : Amb n)) w = 0) :
    graphDifferential e g z ((g⁻¹ • SpinOutput.project e) w) = w := by
  let a := LiftFlatScore.height g (z : Amb n)
  have ha : 0 < a := by
    have h := pow_lt_pow_left₀ hz (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (by decide : 2 ≠ 0)
    rw [mul_pow, sq_abs, one_pow] at h
    exact Real.sqrt_pos.mpr (by change 0 < 1 - g ^ 2 * ‖z‖ ^ 2; linarith)
  have hze : inner ℝ (z : Amb n) (e : Amb n) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have hi : inner ℝ z (SpinOutput.project e w) = inner ℝ (z : Amb n) w := by
    rw [Submodule.coe_inner, SpinOutput.project_coe, spinProj, inner_sub_right,
      real_inner_smul_right, hze, mul_zero, sub_zero]
  have hrel : a * inner ℝ (e : Amb n) w + g * inner ℝ (z : Amb n) w = 0 := by
    simpa only [LiftFlatScore.graphPoint, ← show a = LiftFlatScore.height g (z : Amb n) from rfl,
      inner_add_left, real_inner_smul_left] using hw
  have hcoef : g ^ 2 / a * (g⁻¹ * inner ℝ (z : Amb n) w) = - inner ℝ (e : Amb n) w := by
    field_simp [hg, ha.ne']
    linear_combination hrel
  simp only [graphDifferential, sub_apply, smul_apply, Submodule.subtypeL_apply,
    Submodule.coe_smul, SpinOutput.project_coe, smulRight_apply, innerSL_apply_apply,
    real_inner_smul_right, hi, smul_smul, mul_inv_cancel₀ hg, one_smul]
  change spinProj e w - (g ^ 2 / a * (g⁻¹ * inner ℝ (z : Amb n) w)) • (e : Amb n) = w
  rw [hcoef, spinProj, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Exchanging the two arguments of the rotation formula transposes its linear map. -/
theorem shortestRotation_inner_reverse (a b x y : Amb n) :
    inner ℝ (shortestRotation b a x) y = inner ℝ x (shortestRotation a b y) := by
  rw [Bg.Shortest.rotation_apply, Bg.Shortest.rotation_apply]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_add_right,
    inner_sub_right, real_inner_smul_right, real_inner_comm b a]
  rw [real_inner_comm b x, real_inner_comm a x]
  ring

/-- The shortest rotation with the two poles exchanged is its inverse. -/
theorem shortestRotation_reverse (e v : Sph n)
    (h : -1 < inner ℝ (e : Amb n) (v : Amb n)) (w : Amb n) :
    shortestRotation v e (shortestRotation e v w) = w := by
  let R := shortestRotation (e : Amb n) (v : Amb n)
  have hnorm : ∀ x, ‖R x‖ = ‖x‖ := (Bg.ShortestRotation.proof n e v h).1
  have hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y :=
    (LinearMap.norm_map_iff_inner_map_map R).mp hnorm
  apply ext_inner_right ℝ
  intro y
  rw [shortestRotation_inner_reverse]
  exact hR w y

/-- The inverse fixed-parent differential rotates back and projects at the common pole. -/
theorem rotatedGraphDifferential_rightInverse (e v : Sph n)
    (h : -1 < inner ℝ (e : Amb n) (v : Amb n)) {g : ℝ} (hg : g ≠ 0)
    (z : SpinTangent e) (hz : |g| * ‖z‖ < 1) (w : Amb n)
    (hw : inner ℝ (shortestRotation e v (LiftFlatScore.graphPoint e g (z : Amb n))) w = 0) :
    shortestRotation e v (graphDifferential e g z
      (g⁻¹ • SpinOutput.project e (shortestRotation v e w))) = w := by
  have ht : inner ℝ (LiftFlatScore.graphPoint e g (z : Amb n))
      (shortestRotation v e w) = 0 := by
    rw [real_inner_comm, shortestRotation_inner_reverse, real_inner_comm]
    exact hw
  let t : Amb n := shortestRotation (v : Amb n) (e : Amb n) w
  have hr := graphDifferential_rightInverse e hg z hz t (show
    inner ℝ (LiftFlatScore.graphPoint e g (z : Amb n)) t = 0 from ht)
  rw [smul_apply] at hr
  change shortestRotation e v (graphDifferential e g z (g⁻¹ • SpinOutput.project e t)) = w
  rw [hr]
  exact shortestRotation_reverse v e (by rw [real_inner_comm]; exact h) w

/-- The joint chart has the output first and the read spin second. -/
@[expose] def jointGraph (e : Sph n) (g : ℝ) (p : SpinTangent e × SpinTangent e) : Amb n × Amb n :=
  let a := LiftFlatScore.graphPoint e g (p.1 : Amb n)
  let b := LiftFlatScore.graphPoint e g (p.2 : Amb n)
  (a, shortestRotation e a b)

/-- Recover both fixed-pole tangent coordinates by projection and inverse rotation. -/
@[expose] def jointGraphInverse (e : Sph n) (g : ℝ) (q : Amb n × Amb n) :
    SpinTangent e × SpinTangent e :=
  (g⁻¹ • SpinOutput.project e q.1,
    g⁻¹ • SpinOutput.project e (shortestRotation q.1 e q.2))

private theorem graphPoint_project (e : Sph n) (g : ℝ) (z : SpinTangent e) :
    SpinOutput.project e (LiftFlatScore.graphPoint e g (z : Amb n)) = g • z := by
  simp [LiftFlatScore.graphPoint, project_pole, project_tangent]

/-- The inverse recovers the coordinates on the open parent hemisphere. -/
theorem jointGraph_leftInverse (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (p : SpinTangent e × SpinTangent e) (hp : |g| * ‖p.1‖ < 1) :
    jointGraphInverse e g (jointGraph e g p) = p := by
  let a := LiftFlatScore.graphPoint e g (p.1 : Amb n)
  let b := LiftFlatScore.graphPoint e g (p.2 : Amb n)
  have ht : inner ℝ (e : Amb n) (p.1 : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property
  let V : Sph n := ⟨a, LiftFlatScore.graphPoint_mem e ht hp.le⟩
  have ha : -1 < inner ℝ (e : Amb n) (V : Amb n) := by
    change -1 < inner ℝ (e : Amb n) a
    rw [LiftFlatScore.graphPoint_inner e g ht]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  change (g⁻¹ • SpinOutput.project e a,
    g⁻¹ • SpinOutput.project e (shortestRotation (V : Amb n) e
      (shortestRotation e V b))) = p
  rw [shortestRotation_reverse e V ha, graphPoint_project, graphPoint_project,
    smul_smul, smul_smul, inv_mul_cancel₀ hg, one_smul, one_smul]

private theorem graph_parent_inner (e : Sph n) (g : ℝ) (u : SpinTangent e) :
    -1 < inner ℝ (e : Amb n) (LiftFlatScore.graphPoint e g (u : Amb n)) := by
  rw [LiftFlatScore.graphPoint_inner e g
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property)]
  exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)

/-- Scaled differential of the joint chart, with the derivative of the moving frame included. -/
@[expose] def jointGraphDifferential (e : Sph n) (g : ℝ) (p : SpinTangent e × SpinTangent e) :
    (SpinTangent e × SpinTangent e) →L[ℝ] Amb n × Amb n :=
  let a := LiftFlatScore.graphPoint e g (p.1 : Amb n)
  let b := LiftFlatScore.graphPoint e g (p.2 : Amb n)
  let A := (graphDifferential e g p.1).comp (fst ℝ _ _)
  let B := (graphDifferential e g p.2).comp (snd ℝ _ _)
  A.prod ((shortestRotation e a).comp B +
    ((fderiv ℝ (fun v : Amb n => shortestRotation e v) a).comp A).flip b)

private theorem rotation_right_hasFDerivAt (e : Sph n) (a : Amb n)
    (h : -1 < inner ℝ (e : Amb n) a) :
    HasFDerivAt (fun v : Amb n => shortestRotation e v)
      (fderiv ℝ (fun v : Amb n => shortestRotation e v) a) a := by
  let U : Set (Amb n) := {v | -1 < inner ℝ (e : Amb n) v}
  have hopen : IsOpen U := isOpen_lt continuous_const (innerSL ℝ (e : Amb n)).continuous
  have hc : ContDiffOn ℝ (⊤ : ENat) (fun v : Amb n => shortestRotation e v) U :=
    Shortest.rotation_contDiffOn (a := fun _ => (e : Amb n)) (b := id)
      contDiffOn_const contDiffOn_id (fun _ hv => hv)
  have hd := (hc.contDiffAt (hopen.mem_nhds h)).differentiableAt (by simp)
  exact hd.hasFDerivAt

/-- The joint differential is the graph differential followed by differentiation of the frame. -/
theorem hasFDerivAt_jointGraph (e : Sph n) (g : ℝ) (p : SpinTangent e × SpinTangent e)
    (hu : |g| * ‖p.1‖ < 1) (hv : |g| * ‖p.2‖ < 1) :
    HasFDerivAt (jointGraph e g) (jointGraphDifferential e g p) p := by
  let a := LiftFlatScore.graphPoint e g (p.1 : Amb n)
  let b := LiftFlatScore.graphPoint e g (p.2 : Amb n)
  let A := (graphDifferential e g p.1).comp (fst ℝ (SpinTangent e) (SpinTangent e))
  let B := (graphDifferential e g p.2).comp (snd ℝ (SpinTangent e) (SpinTangent e))
  let R : Amb n → Amb n →L[ℝ] Amb n := fun v => shortestRotation e v
  let Da := fderiv ℝ R a
  have ha : HasFDerivAt
      (fun q : SpinTangent e × SpinTangent e => LiftFlatScore.graphPoint e g (q.1 : Amb n))
      A p :=
    (hasFDerivAt_graphPoint e g p.1 hu).comp p
      (fst ℝ (SpinTangent e) (SpinTangent e)).hasFDerivAt
  have hb : HasFDerivAt
      (fun q : SpinTangent e × SpinTangent e => LiftFlatScore.graphPoint e g (q.2 : Amb n))
      B p :=
    (hasFDerivAt_graphPoint e g p.2 hv).comp p
      (snd ℝ (SpinTangent e) (SpinTangent e)).hasFDerivAt
  have hR : HasFDerivAt R Da a := rotation_right_hasFDerivAt e a
    (graph_parent_inner e g p.1)
  have hcomp : HasFDerivAt
      (fun q : SpinTangent e × SpinTangent e =>
        R (LiftFlatScore.graphPoint e g (q.1 : Amb n))) (Da.comp A) p :=
    HasFDerivAt.comp (g := R) (g' := Da) p hR ha
  have hread : HasFDerivAt
      (fun q : SpinTangent e × SpinTangent e =>
        R (LiftFlatScore.graphPoint e g (q.1 : Amb n))
          (LiftFlatScore.graphPoint e g (q.2 : Amb n)))
      ((R a).comp B + (Da.comp A).flip b) p := hcomp.clm_apply hb
  exact ha.prodMk hread

/-- The differential of the inverse, including differentiation of the inverse frame. -/
@[expose] def jointGraphInverseDifferential (e : Sph n) (g : ℝ) (q : Amb n × Amb n) :
    (Amb n × Amb n) →L[ℝ] SpinTangent e × SpinTangent e :=
  let P := g⁻¹ • SpinOutput.project e
  let R : Amb n → Amb n →L[ℝ] Amb n := fun v => shortestRotation v e
  let A := fst ℝ (Amb n) (Amb n)
  let B := snd ℝ (Amb n) (Amb n)
  (P.comp A).prod (P.comp ((R q.1).comp B + ((fderiv ℝ R q.1).comp A).flip q.2))

private theorem rotation_left_hasFDerivAt (e : Sph n) (a : Amb n)
    (h : -1 < inner ℝ a (e : Amb n)) :
    HasFDerivAt (fun v : Amb n => shortestRotation v e)
      (fderiv ℝ (fun v : Amb n => shortestRotation v e) a) a := by
  let U : Set (Amb n) := {v | -1 < inner ℝ v (e : Amb n)}
  have hopen : IsOpen U := by
    apply isOpen_lt continuous_const
    exact continuous_id.inner continuous_const
  have hc : ContDiffOn ℝ (⊤ : ENat) (fun v : Amb n => shortestRotation v e) U :=
    Shortest.rotation_contDiffOn (a := id) (b := fun _ => (e : Amb n))
      contDiffOn_id contDiffOn_const (fun _ hv => hv)
  exact ((hc.contDiffAt (hopen.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt

/-- Differentiation of the inverse chart on the nonantipodal ambient domain. -/
theorem hasFDerivAt_jointGraphInverse (e : Sph n) (g : ℝ) (q : Amb n × Amb n)
    (h : -1 < inner ℝ q.1 (e : Amb n)) :
    HasFDerivAt (jointGraphInverse e g) (jointGraphInverseDifferential e g q) q := by
  let P := g⁻¹ • SpinOutput.project e
  let R : Amb n → Amb n →L[ℝ] Amb n := fun v => shortestRotation v e
  let A := fst ℝ (Amb n) (Amb n)
  let B := snd ℝ (Amb n) (Amb n)
  let D := fderiv ℝ R q.1
  have hR : HasFDerivAt R D q.1 := rotation_left_hasFDerivAt e q.1 h
  have ha : HasFDerivAt (fun t : Amb n × Amb n => R t.1) (D.comp A) q :=
    HasFDerivAt.comp (g := R) (g' := D) q hR A.hasFDerivAt
  have hb : HasFDerivAt (fun t : Amb n × Amb n => R t.1 t.2)
      ((R q.1).comp B + (D.comp A).flip q.2) q := ha.clm_apply B.hasFDerivAt
  have h₁ : HasFDerivAt (fun t : Amb n × Amb n => P t.1) (P.comp A) q :=
    P.hasFDerivAt.comp q A.hasFDerivAt
  have h₂ : HasFDerivAt (fun t : Amb n × Amb n => P (R t.1 t.2))
      (P.comp ((R q.1).comp B + (D.comp A).flip q.2)) q := P.hasFDerivAt.comp q hb
  exact h₁.prodMk h₂

/-- The differential of the inverse is a left inverse of the joint chart differential. -/
theorem jointGraphDifferential_leftInverse (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (p : SpinTangent e × SpinTangent e) (hu : |g| * ‖p.1‖ < 1)
    (hv : |g| * ‖p.2‖ < 1) :
    (jointGraphInverseDifferential e g (jointGraph e g p)).comp
      (jointGraphDifferential e g p) = ContinuousLinearMap.id ℝ _ := by
  have h := hasFDerivAt_jointGraph e g p hu hv
  have hinner : -1 < inner ℝ (jointGraph e g p).1 (e : Amb n) := by
    rw [real_inner_comm]
    exact graph_parent_inner e g p.1
  have hi := hasFDerivAt_jointGraphInverse e g (jointGraph e g p) hinner
  have hcomp := hi.comp p h
  have hnear : ((fun q : SpinTangent e × SpinTangent e => q)) =ᶠ[𝓝 p]
      (jointGraphInverse e g ∘ jointGraph e g) := by
    have hc : Continuous (fun q : SpinTangent e × SpinTangent e => |g| * ‖q.1‖) :=
      continuous_const.mul continuous_fst.norm
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hu] with q hq
    exact (jointGraph_leftInverse e hg q hq).symm
  exact (hcomp.congr_of_eventuallyEq hnear).unique (hasFDerivAt_id p)

/-- Both spins in the joint graph have unit length on the open product of graph balls. -/
theorem jointGraph_unit (e : Sph n) (g : ℝ) (p : SpinTangent e × SpinTangent e)
    (hu : |g| * ‖p.1‖ ≤ 1) (hv : |g| * ‖p.2‖ ≤ 1) :
    ‖(jointGraph e g p).1‖ = 1 ∧ ‖(jointGraph e g p).2‖ = 1 := by
  let U : Sph n := ⟨LiftFlatScore.graphPoint e g (p.1 : Amb n),
    LiftFlatScore.graphPoint_mem e
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property) hu⟩
  let V : Sph n := ⟨LiftFlatScore.graphPoint e g (p.2 : Amb n),
    LiftFlatScore.graphPoint_mem e
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.2.property) hv⟩
  change ‖(U : Amb n)‖ = 1 ∧ ‖shortestRotation e U (V : Amb n)‖ = 1
  exact ⟨by simp, ((Bg.ShortestRotation.proof n e U
    (graph_parent_inner e g p.1)).1 V).trans (by simp)⟩

/-- Derivatives of a locally constant-norm map are orthogonal to its values. -/
theorem inner_hasFDerivAt_of_norm_const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {p : E} {L : E →L[ℝ] F}
    (hf : HasFDerivAt f L p) {c : ℝ} (hunit : ∀ᶠ q in 𝓝 p, ‖f q‖ = c)
    (v : E) : inner ℝ (f p) (L v) = 0 := by
  have he : (fun _ : E => c ^ 2) =ᶠ[𝓝 p] fun q => ‖f q‖ ^ 2 :=
    hunit.mono fun q h => by simp [h]
  have hz := (hf.norm_sq.congr_of_eventuallyEq he).unique (hasFDerivAt_const (c ^ 2) p)
  have h := congrArg (fun D : E →L[ℝ] ℝ => D v) hz
  simp only [two_nsmul, add_apply, comp_apply, innerSL_apply_apply, zero_apply] at h
  linarith

/-- The joint differential has values tangent to both spins in its image. -/
theorem jointGraphDifferential_tangent (e : Sph n) (g : ℝ)
    (p : SpinTangent e × SpinTangent e) (hu : |g| * ‖p.1‖ < 1)
    (hv : |g| * ‖p.2‖ < 1) (v : SpinTangent e × SpinTangent e) :
    let q := jointGraph e g p
    let f := jointGraphDifferential e g p v
    inner ℝ q.1 f.1 = 0 ∧ inner ℝ q.2 f.2 = 0 := by
  let Q := jointGraph e g
  let D := jointGraphDifferential e g p
  have hd : HasFDerivAt Q D p := hasFDerivAt_jointGraph e g p hu hv
  have hU : Continuous (fun q : SpinTangent e × SpinTangent e => |g| * ‖q.1‖) :=
    continuous_const.mul continuous_fst.norm
  have hV : Continuous (fun q : SpinTangent e × SpinTangent e => |g| * ‖q.2‖) :=
    continuous_const.mul continuous_snd.norm
  have hunit : ∀ᶠ q in 𝓝 p, ‖(Q q).1‖ = 1 ∧ ‖(Q q).2‖ = 1 := by
    filter_upwards [hU.continuousAt.eventually_lt continuousAt_const hu,
      hV.continuousAt.eventually_lt continuousAt_const hv] with q hq hq'
    exact jointGraph_unit e g q hq.le hq'.le
  exact ⟨inner_hasFDerivAt_of_norm_const ((fst ℝ (Amb n) (Amb n)).hasFDerivAt.comp p hd)
      (hunit.mono fun _ h => h.1) v,
    inner_hasFDerivAt_of_norm_const ((snd ℝ (Amb n) (Amb n)).hasFDerivAt.comp p hd)
      (hunit.mono fun _ h => h.2) v⟩

private theorem jointGraphInverseDifferential_tangent_kernel (e : Sph n)
    {g : ℝ} (hg : g ≠ 0) (p : SpinTangent e × SpinTangent e)
    (hu : |g| * ‖p.1‖ < 1) (hv : |g| * ‖p.2‖ < 1) (v : Amb n × Amb n)
    (h₁ : inner ℝ (jointGraph e g p).1 v.1 = 0)
    (h₂ : inner ℝ (jointGraph e g p).2 v.2 = 0)
    (hker : jointGraphInverseDifferential e g (jointGraph e g p) v = 0) : v = 0 := by
  let a := LiftFlatScore.graphPoint e g (p.1 : Amb n)
  let U : Sph n := ⟨a, LiftFlatScore.graphPoint_mem e
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property) hu.le⟩
  have h₁' : g⁻¹ • SpinOutput.project e v.1 = 0 := congrArg Prod.fst hker
  have hz₁ := graphDifferential_rightInverse e hg p.1 hu v.1 (show inner ℝ a v.1 = 0 from h₁)
  rw [smul_apply, h₁', map_zero] at hz₁
  have hzero₁ : v.1 = 0 := hz₁.symm
  have h₂' := congrArg Prod.snd hker
  change g⁻¹ • SpinOutput.project e
    (shortestRotation a e v.2 + fderiv ℝ (fun t : Amb n => shortestRotation t e) a
      v.1 (jointGraph e g p).2) = 0 at h₂'
  rw [hzero₁, map_zero, zero_apply, add_zero] at h₂'
  have hanti : -1 < inner ℝ (e : Amb n) (U : Amb n) := graph_parent_inner e g p.1
  have hz₂ := rotatedGraphDifferential_rightInverse e U hanti hg p.2 hv v.2 h₂
  change shortestRotation e a (graphDifferential e g p.2
    (g⁻¹ • SpinOutput.project e (shortestRotation a e v.2))) = v.2 at hz₂
  rw [h₂', map_zero, map_zero] at hz₂
  exact Prod.ext hzero₁ hz₂.symm

/-- The inverse differential is also a right inverse on the pair of spin tangent planes. -/
theorem jointGraphDifferential_rightInverse (e : Sph n) {g : ℝ} (hg : g ≠ 0)
    (p : SpinTangent e × SpinTangent e) (hu : |g| * ‖p.1‖ < 1)
    (hv : |g| * ‖p.2‖ < 1) (v : Amb n × Amb n)
    (h₁ : inner ℝ (jointGraph e g p).1 v.1 = 0)
    (h₂ : inner ℝ (jointGraph e g p).2 v.2 = 0) :
    jointGraphDifferential e g p (jointGraphInverseDifferential e g (jointGraph e g p) v) = v := by
  let D := jointGraphDifferential e g p
  let E := jointGraphInverseDifferential e g (jointGraph e g p)
  have hE : E.comp D = ContinuousLinearMap.id ℝ _ :=
    jointGraphDifferential_leftInverse e hg p hu hv
  have hD := jointGraphDifferential_tangent e g p hu hv (E v)
  change inner ℝ (jointGraph e g p).1 (D (E v)).1 = 0 ∧
    inner ℝ (jointGraph e g p).2 (D (E v)).2 = 0 at hD
  have hker : E (D (E v) - v) = 0 := by
    rw [map_sub, ← comp_apply, hE, id_apply, sub_self]
  apply sub_eq_zero.mp
  exact jointGraphInverseDifferential_tangent_kernel e hg p hu hv (D (E v) - v)
    (by change inner ℝ (jointGraph e g p).1 ((D (E v)).1 - v.1) = 0
        rw [inner_sub_right, hD.1, h₁, sub_zero])
    (by change inner ℝ (jointGraph e g p).2 ((D (E v)).2 - v.2) = 0
        rw [inner_sub_right, hD.2, h₂, sub_zero]) hker

end
end SigmaModel.Tools
