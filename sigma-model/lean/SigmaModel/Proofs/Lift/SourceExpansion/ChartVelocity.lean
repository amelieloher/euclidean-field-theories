module

public import SigmaModel.Proofs.Tools.CommonChart.Differential
import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative
public import SigmaModel.Proofs.Lift.FlatCost.SliceReadout
import SigmaModel.Proofs.Lift.FlatCost.Scale

/-!
# Rotation velocity in the common chart (L4028–L4032)

The inverse graph differential pulls the joint physical rotation field back to the
output and input coordinates.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace Matrix

namespace SigmaModel.LiftSource

open Bg Tools LiftFlatScore

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev Coords (X Y : Type) (n : ℕ) :=
  (Y × Fin n → ℝ) × (X × Fin n → ℝ)

/-- The projected site coordinates, as vectors on the fixed tangent plane. -/
@[expose] def tangentAt {I : Type} [Fintype I] (e : Sph n) (i : I) :
    (I × Fin n → ℝ) →L[ℝ] SpinTangent e :=
  (SpinOutput.project e).comp (siteVector i)

@[expose] def localCoords (e : Sph n) (parent : X → Y) (x : X) :
    Coords X Y n →L[ℝ] SpinTangent e × SpinTangent e :=
  ((tangentAt e (parent x)).comp (fst ℝ _ _)).prod
    ((tangentAt e x).comp (snd ℝ _ _))

private theorem tangentAt_pack {I : Type} [Fintype I] (e : Sph n)
    (v : I → SpinTangent e) (i : I) :
    tangentAt e i (fun j => (v j.1 : Amb n) j.2) = v i := by
  have he : siteVector i (fun j => (v j.1 : Amb n) j.2) = (v i : Amb n) := by
    ext j
    exact siteVector_apply i _ j
  change SpinOutput.project e (siteVector i _) = _
  rw [he]
  apply Subtype.ext
  simp [SpinOutput.project_coe, spinProj,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v i).property]

/-- Read the two arrays in their common chart. -/
@[expose] def graphRead (e : Sph n) (g : ℝ) (parent : X → Y) (p : Coords X Y n) :
    (X → Amb n) × (Y → Amb n) :=
  (fun x => (jointGraph e g (localCoords e parent x p)).2,
    fun y => graphPoint e g (tangentAt e y p.1 : Amb n))

/-- A sitewise rotation field with scalar input and output coefficients in one plane. -/
@[expose] def physicalField (A : Amb n →L[ℝ] Amb n) (P : X → ℝ) (B : Y → ℝ)
    (q : (X → Amb n) × (Y → Amb n)) : (X → Amb n) × (Y → Amb n) :=
  (fun x => P x • A (q.1 x), fun y => B y • A (q.2 y))

/-- The common-chart expression for the physical field, using the inverse
differential at each site together with its moving parent. -/
@[expose] def coordField (e : Sph n) (g : ℝ) (parent : X → Y)
    (A : Amb n →L[ℝ] Amb n) (P : X → ℝ) (B : Y → ℝ) (p : Coords X Y n) :
    Coords X Y n :=
  let q := graphRead e g parent p
  let v := physicalField A P B q
  (fun i => ((g⁻¹ • SpinOutput.project e (v.2 i.1) : SpinTangent e) : Amb n) i.2,
    fun j => (((jointGraphInverseDifferential e g (q.2 (parent j.1), q.1 j.1)
      (v.2 (parent j.1), v.1 j.1)).2 : SpinTangent e) : Amb n) j.2)

private theorem coordField_local (e : Sph n) (g : ℝ) (parent : X → Y)
    (A : Amb n →L[ℝ] Amb n) (P : X → ℝ) (B : Y → ℝ) (p : Coords X Y n)
    (x : X) :
    let q := graphRead e g parent p
    let v := physicalField A P B q
    localCoords e parent x (coordField e g parent A P B p) =
      jointGraphInverseDifferential e g (q.2 (parent x), q.1 x)
        (v.2 (parent x), v.1 x) := by
  intro q v
  apply Prod.ext
  · change tangentAt e (parent x) (fun i =>
      ((g⁻¹ • SpinOutput.project e (v.2 i.1) : SpinTangent e) : Amb n) i.2) = _
    rw [tangentAt_pack e (fun y => g⁻¹ • SpinOutput.project e (v.2 y))]
    rfl
  · change tangentAt e x (fun j => (((jointGraphInverseDifferential e g
      (q.2 (parent j.1), q.1 j.1) (v.2 (parent j.1), v.1 j.1)).2 :
        SpinTangent e) : Amb n) j.2) = _
    exact tangentAt_pack e (fun y => (jointGraphInverseDifferential e g
      (q.2 (parent y), q.1 y) (v.2 (parent y), v.1 y)).2) x

private theorem graphRead_output_deriv (e : Sph n) (g : ℝ) (parent : X → Y)
    (p : Coords X Y n) (y : Y) (hy : |g| * ‖tangentAt e y p.1‖ < 1) :
    HasFDerivAt (fun t => (graphRead e g parent t).2 y)
      ((graphDifferential e g (tangentAt e y p.1)).comp
        ((tangentAt e y).comp (fst ℝ _ _))) p := by
  let W : Coords X Y n →L[ℝ] SpinTangent e := (tangentAt e y).comp (fst ℝ _ _)
  exact (hasFDerivAt_graphPoint e g (W p) hy).comp p W.hasFDerivAt

private theorem graphRead_input_deriv (e : Sph n) (g : ℝ) (parent : X → Y)
    (p : Coords X Y n) (x : X) (hu : |g| * ‖tangentAt e (parent x) p.1‖ < 1)
    (hv : |g| * ‖tangentAt e x p.2‖ < 1) :
    HasFDerivAt (fun t => (graphRead e g parent t).1 x)
      ((snd ℝ _ _).comp ((jointGraphDifferential e g (localCoords e parent x p)).comp
        (localCoords e parent x))) p := by
  let L := localCoords e parent x
  let S := snd ℝ (Amb n) (Amb n)
  exact S.hasFDerivAt.comp p
    ((hasFDerivAt_jointGraph e g (L p) hu hv).comp p L.hasFDerivAt)

/-- The pullback field produces exactly the physical field after the chart
differential. -/
theorem graphRead_deriv_field (e : Sph n) {g : ℝ} (hg : g ≠ 0) (parent : X → Y)
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (P : X → ℝ) (B : Y → ℝ)
    (p : Coords X Y n) (hu : ∀ y, |g| * ‖tangentAt e y p.1‖ < 1)
    (hv : ∀ x, |g| * ‖tangentAt e x p.2‖ < 1) :
    DifferentiableAt ℝ (graphRead e g parent) p ∧
      fderiv ℝ (graphRead e g parent) p (coordField e g parent A P B p) =
        physicalField A P B (graphRead e g parent p) := by
  let q := graphRead e g parent p
  let v := physicalField A P B q
  let w := coordField e g parent A P B p
  have hinput (x : X) := graphRead_input_deriv e g parent p x (hu (parent x)) (hv x)
  have houtput (y : Y) := graphRead_output_deriv e g parent p y (hu y)
  have hd : DifferentiableAt ℝ (graphRead e g parent) p := by
    apply DifferentiableAt.prodMk
    · exact differentiableAt_pi.mpr fun x => (hinput x).differentiableAt
    · exact differentiableAt_pi.mpr fun y => (houtput y).differentiableAt
  have horth (u : Amb n) (a : ℝ) : inner ℝ u (a • A u) = 0 := by
    rw [real_inner_smul_right]
    have h := hA u u
    have he : inner ℝ u (A u) = 0 := by
      rw [← real_inner_comm (A u) u] at h
      linarith only [h]
    rw [he, mul_zero]
  refine ⟨hd, ?_⟩
  apply Prod.ext
  · funext x
    have h := ((ContinuousLinearMap.proj x).comp (fst ℝ _ _)).hasFDerivAt.comp p
      hd.hasFDerivAt
    have he := congrArg (fun L : Coords X Y n →L[ℝ] Amb n => L w) (h.unique (hinput x))
    change (fderiv ℝ (graphRead e g parent) p w).1 x =
      (jointGraphDifferential e g (localCoords e parent x p)
        (localCoords e parent x w)).2 at he
    rw [he, coordField_local]
    exact congrArg Prod.snd (jointGraphDifferential_rightInverse e hg
      (localCoords e parent x p) (hu (parent x)) (hv x) (v.2 (parent x), v.1 x)
      (horth _ _) (horth _ _))
  · funext y
    have h := ((ContinuousLinearMap.proj y).comp (snd ℝ _ _)).hasFDerivAt.comp p
      hd.hasFDerivAt
    have he := congrArg (fun L : Coords X Y n →L[ℝ] Amb n => L w) (h.unique (houtput y))
    change (fderiv ℝ (graphRead e g parent) p w).2 y =
      graphDifferential e g (tangentAt e y p.1) (tangentAt e y w.1) at he
    rw [he]
    change graphDifferential e g (tangentAt e y p.1)
      (tangentAt e y (fun i => ((g⁻¹ • SpinOutput.project e (v.2 i.1) :
        SpinTangent e) : Amb n) i.2)) = _
    rw [tangentAt_pack e (fun y => g⁻¹ • SpinOutput.project e (v.2 y))]
    exact graphDifferential_rightInverse e hg _ (hu y) (v.2 y) (horth _ _)

section Step

variable {L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem siteVector_eq {I : Type} [Fintype I] (x : I) (u : I × Fin n → ℝ) :
    LiftFlat.coordinatesAt u x = siteVector x u := by
  ext j
  rw [siteVector_apply]
  rfl

/-- The local chart agrees with the implemented readout on the small open box. -/
theorem graphRead_eq_commonRead (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength)
    (hR : (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58 ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * ((2 * (n + 1) : ℝ) * Real.log D.strength ^ 58) ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D) :
    graphRead e (spinNoise D.strength) D.chart.parent p =
      (ambientConfig (D.commonRead e p).1, ambientConfig (D.commonRead e p).2) := by
  let R := (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58
  let g := spinNoise D.strength
  have hsite {I : Type} [Fintype I] (i : I) (v : I × Fin n → ℝ)
      (hv : ‖v‖ < 2 * Real.log D.strength ^ 58) :
      ‖siteVector i v‖ ≤ R := by
    refine ((siteVector i).le_opNorm v).trans ?_
    exact (mul_le_mul (siteVector_norm i) hv.le (norm_nonneg _) (Nat.cast_nonneg _)).trans
      (by dsimp [R]; nlinarith [pow_nonneg (zero_le_one.trans hs) 58])
  have hphys {I : Type} [Fintype I] (i : I) (v : I × Fin n → ℝ)
      (hv : ‖v‖ < 2 * Real.log D.strength ^ 58) :
      |g| * ‖spinProj e (LiftFlat.coordinatesAt v i)‖ ≤ 1 / 4 := by
    rw [siteVector_eq]
    refine ((mul_le_mul_of_nonneg_left
      ((LiftFlatProof.projection_norm e _).trans (hsite i v hv)) (abs_nonneg g)).trans
      hgR).trans (by norm_num)
  apply Prod.ext
  · funext x
    change (jointGraph e g (localCoords e D.chart.parent x p)).2 =
      (D.chart.read (D.chart.outputAt e p.1)
        (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2) x : Amb n)
    rw [Tools.read_eq_flatGraph D.chart e p.1 p.2 x (zero_lt_one.trans_le hs)
      (by rw [siteVector_eq]; exact ((LiftFlatProof.projection_norm e _).trans
        (hsite x _ hp.2)).trans hR) (hphys _ _ hp.1) (hphys _ _ hp.2)]
    rw [show (jointGraph e g (localCoords e D.chart.parent x p)).2 =
        LiftFlatProof.commonPoint (e, g • LiftFlat.coordinatesAt p.1 (D.chart.parent x),
          g • LiftFlat.coordinatesAt p.2 x) by
      rw [commonPoint_eq_graphPoint]
      simp only [jointGraph, localCoords, tangentAt, prod_apply, comp_apply,
        SpinOutput.project_coe, siteVector_eq]
      rfl]
    exact commonPoint_eq_flatGraph e g _ _ (hphys _ _ hp.1) (hphys _ _ hp.2)
  · funext y
    change graphPoint e g (tangentAt e y p.1 : Amb n) = (D.chart.outputAt e p.1 y : Amb n)
    rw [LiftFlat.output_graph D.chart e p.1 y ((hphys y _ hp.1).trans (by norm_num))]
    simp only [tangentAt, comp_apply, SpinOutput.project_coe, siteVector_eq, graphPoint,
      LiftFlatScore.height, LiftFlat.graphHeight]
    rfl

/-- The local chart derivative represents the uncut source exactly on the coherent box. -/
theorem source_as_derivative (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hg : spinNoise D.strength ≠ 0)
    (hR : (2 * (n + 1) : ℝ) * Real.log D.strength ^ 58 ≤ Real.log D.strength ^ 60)
    (hgR : |spinNoise D.strength| * ((2 * (n + 1) : ℝ) * Real.log D.strength ^ 58) ≤ 1 / 64)
    (hp : p ∈ LiftFlat.commonOpen D)
    (hu : ∀ y, |spinNoise D.strength| * ‖tangentAt e y p.1‖ < 1)
    (hv : ∀ x, |spinNoise D.strength| * ‖tangentAt e x p.2‖ < 1)
    (f : (((liftAux L D.strength).Grp 0 → Amb n) ×
      ((liftAux L D.strength).Grp 1 → Amb n)) → ℝ)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V) :
    let V := D.chart.outputAt e p.1
    let z := D.chart.commonFrame e V *ᵥ p.2
    let P := fun x => foldKernel ((liftAux L D.strength).per 0).lift
      ((liftAux L D.strength).per 1).proj
      (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x α.1
    let B := Pi.single α.1 (1 : ℝ)
    D.uncutSource V α z =
      fderiv ℝ (fun t => f (graphRead e (spinNoise D.strength) D.chart.parent t)) p
        (coordField e (spinNoise D.strength) D.chart.parent (planeGenerator α.2) P B p) := by
  classical
  intro V z P B
  let g := spinNoise D.strength
  let A := planeGenerator α.2
  let q := D.chart.read V z
  let Q := graphRead e g D.chart.parent
  let W := coordField e g D.chart.parent A P B
  have hread : Q p = (ambientConfig q, ambientConfig V) :=
    graphRead_eq_commonRead D e p hs hR hgR hp
  obtain ⟨hQ, hfield⟩ := graphRead_deriv_field e hg D.chart.parent A
    (Bg.Harmonics.plane_skew α.2) P B p hu hv
  have hderiv := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp p hQ.hasFDerivAt
  change _ = fderiv ℝ (f ∘ Q) p (W p)
  rw [hderiv.fderiv, comp_apply, hfield]
  change _ = fderiv ℝ f (Q p) (physicalField A P B (Q p))
  rw [hread]
  let P' := foldKernel ((liftAux L D.strength).per 0).lift
    ((liftAux L D.strength).per 1).proj
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength))
  change liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
    (fun _ _ => liftPlaneKernel P') (Pi.single α 1) q V = _
  rw [LiftUncut.jointDiv_derivative _ f P' _ q V hf htrace]
  congr 1
  have hgen (y : (liftAux L D.strength).Grp 1) :
      liftGenerator (Pi.single α (1 : ℝ)) y = B y • A := by
    unfold liftGenerator
    rcases α with ⟨Y₀, τ⟩
    by_cases hy : y = Y₀
    · subst y
      change (∑ t : RotPlane n, (Pi.single (Y₀, τ) (1 : ℝ) : _ → ℝ) (Y₀, t) • planeGenerator t) =
        (Pi.single Y₀ (1 : ℝ) : _ → ℝ) Y₀ • planeGenerator τ
      rw [Finset.sum_eq_single τ]
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · intro t _ ht
        rw [Pi.single_eq_of_ne (show (Y₀, t) ≠ (Y₀, τ) from fun h => ht (congrArg Prod.snd h))]
        ext u j
        simp
      · simp
    · change (∑ t : RotPlane n, (Pi.single (Y₀, τ) (1 : ℝ) : _ → ℝ) (y, t) • planeGenerator t) =
        (Pi.single Y₀ (1 : ℝ) : _ → ℝ) y • A
      rw [Pi.single_eq_of_ne hy]
      have hz : (0 : ℝ) • A = 0 := by
        ext u j
        simp
      rw [hz]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Pi.single_eq_of_ne (show (y, t) ≠ (Y₀, τ) from fun h => hy (congrArg Prod.fst h))]
      ext u j
      simp
  apply Prod.ext
  · funext x
    simp only [liftVelocity, physicalField, ambientConfig]
    rw [LiftUncut.generator_pred]
    simp_rw [hgen]
    have he : (∑ y, P' x y • (B y • A)) = P x • A := by
      rw [Finset.sum_eq_single α.1]
      · change P x • ((Pi.single α.1 (1 : ℝ) : _ → ℝ) α.1 • A) = _
        rw [Pi.single_eq_same, one_smul]
      · intro y _ hy
        change P' x y • ((Pi.single α.1 (1 : ℝ) : _ → ℝ) y • A) = _
        rw [Pi.single_eq_of_ne hy, ← mul_smul, mul_zero]
        ext u j
        simp
      · simp
    rw [he, smul_apply]
  · funext y
    simp only [liftVelocity, physicalField, ambientConfig, hgen, smul_apply]

end Step

end
end SigmaModel.LiftSource

