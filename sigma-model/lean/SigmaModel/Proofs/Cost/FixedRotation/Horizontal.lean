module

public import SigmaModel.Proofs.Cost.FixedRotation.Support
public import SigmaModel.Proofs.Cost.FixedRotation.CrossingGradient
public import SigmaModel.Proofs.Cost.FixedRotation.Spatial
public import SigmaModel.Proofs.Lift.Lag.MixedNorm

/-! Horizontal action bounds for L4965–L4988. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostFixedRotation

open Bg FormCalc Bg.MixedNorm
variable {G H : Type} [Fintype H] {n : ℕ}

theorem liftGenerator_sub (a b : LiftLabel G n → ℝ) (x : G) :
    liftGenerator (a-b) x = liftGenerator a x - liftGenerator b x := by
  simp only [liftGenerator, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  exact sub_smul (a (x,τ)) (b (x,τ)) (planeGenerator τ)

theorem liftGenerator_pred (P : G → H → ℝ) (A : LiftLabel H n → ℝ) (x : G) :
    liftGenerator (liftPlaneKernel P *ᵥ A) x =
      ∑ y, P x y • liftGenerator A y := by
  classical
  have h (τ : Bg.RotPlane n) : (liftPlaneKernel P *ᵥ A) (x,τ) =
      ∑ y, P x y * A (y,τ) := by
    simp [liftPlaneKernel, Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [liftGenerator, h]
  calc
    _ = ∑ τ : Bg.RotPlane n, ∑ y, (P x y * A (y,τ)) • planeGenerator τ := by
      apply Finset.sum_congr rfl
      intro τ _
      change (∑ y, P x y * A (y,τ)) • (planeGenerator τ : Amb n →L[ℝ] Amb n) = _
      exact Finset.sum_smul (R := ℝ) (M := Amb n →L[ℝ] Amb n)
        (f := fun y : H => P x y * A (y,τ)) (s := Finset.univ) (x := planeGenerator τ)
    _ = ∑ y, ∑ τ : Bg.RotPlane n, (P x y * A (y,τ)) • planeGenerator τ :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      exact mul_smul _ _ _

theorem pred_action (P : G → H → ℝ) (A : LiftLabel H n → ℝ)
    (x : G) (v : Amb n) :
    liftGenerator (liftPlaneKernel P *ᵥ A) x v =
      Matrix.toEuclideanLin (∑ y, P x y • spinMatrix (liftGenerator A y)) v := by
  rw [liftGenerator_pred, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, rotation_matrix_action, sum_apply, smul_apply]

theorem rotation_action_bound (A : LiftLabel G n → ℝ) (x : G) (q : Sph n) :
    ‖liftGenerator A x q‖ ≤ ‖liftAtSite A x‖ := by
  have h := (LabelBasis.proof Unit n).2.2.2 (spinMatrix (liftGenerator A x)) (q : Amb n)
    (rotation_matrix_skew A x)
  rw [rotation_matrix_action, rotation_matrix_norm, mem_sphere_zero_iff_norm.mp q.property,
    one_pow, mul_one] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Apply the pointwise projection inequality to the scalar-prediction and
lift-correction contributions. -/
theorem horizontal_mixed {Ω : Type} [MeasurableSpace Ω] {G : Type} [Fintype G]
    (μ : Measure Ω) (p : ℝ) (hp : 1 ≤ p)
    (q : Ω → Config G n) (A B : Ω → LiftLabel G n → ℝ)
    (hA : ∀ x, MemLp (fun ω => liftGenerator (A ω) x (q ω x))
      (ENNReal.ofReal p) μ)
    (hB : ∀ x, MemLp (fun ω => liftGenerator (B ω) x (q ω x))
      (ENNReal.ofReal p) μ)
    (hB' : ∀ x, MemLp (fun ω => liftAtSite (B ω) x) (ENNReal.ofReal p) μ)
    (hH : ∀ x, AEStronglyMeasurable (fun ω =>
      liftAtSite (horizontalCoeffs (q ω) (A ω-B ω)) x) μ) :
    squareNorm μ p (fun x ω => liftAtSite (horizontalCoeffs (q ω) (A ω-B ω)) x) ≤
      squareNorm μ p (fun x ω => liftGenerator (A ω) x (q ω x)) +
      squareNorm μ p (fun x ω => liftAtSite (B ω) x) := by
  have he (x : G) (ω : Ω) :
      ‖liftAtSite (horizontalCoeffs (q ω) (A ω-B ω)) x‖ =
      ‖liftGenerator (A ω) x (q ω x) - liftGenerator (B ω) x (q ω x)‖ := by
    rw [horizontal_norm,liftGenerator_sub]
    rfl
  let a (x : G) (ω : Ω) := liftGenerator (A ω) x (q ω x)
  let b (x : G) (ω : Ω) := liftGenerator (B ω) x (q ω x)
  have hh : squareNorm μ p (fun x ω =>
      liftAtSite (horizontalCoeffs (q ω) (A ω-B ω)) x) = squareNorm μ p (a-b) := by
    unfold squareNorm
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    rw [← lpNorm_norm (hH x), ← lpNorm_norm (show AEStronglyMeasurable ((a-b) x) μ
      from ((hA x).sub (hB x)).aestronglyMeasurable)]
    exact congrArg (fun f => lpNorm f (ENNReal.ofReal p) μ) (funext (he x))
  rw [hh]
  refine (LiftLag.squareNorm_add hp a (-b) hA (fun x => (hB x).neg)).trans ?_
  have hneg : squareNorm μ p (-b) = squareNorm μ p b := by
    unfold squareNorm
    simp [lpNorm_neg]
  rw [hneg]
  gcongr
  unfold squareNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro x _
  apply pow_le_pow_left₀ lpNorm_nonneg
  rw [← lpNorm_norm (hB' x).aestronglyMeasurable]
  exact lpNorm_mono_real (hB' x).norm (fun ω => rotation_action_bound (B ω) x (q ω x))

section History

variable {J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "g" => fun _ => ordinaryGrid φ L
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n

theorem site_continuous {Ω : Type} [TopologicalSpace Ω] {G : Type}
    (F : Ω → LiftLabel G n → ℝ) (hF : Continuous F) (x : G) :
    Continuous (fun ω => liftAtSite (F ω) x) := by
  unfold liftAtSite
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun τ => (continuous_apply _).comp hF

theorem action_continuous {Ω : Type} [TopologicalSpace Ω] {G : Type}
    (A : Ω → LiftLabel G n → ℝ) (q : Ω → Config G n)
    (hA : Continuous A) (hq : Continuous q) (x : G) :
    Continuous (fun ω => liftGenerator (A ω) x (q ω x)) := by
  simp only [liftGenerator,sum_apply,smul_apply]
  exact continuous_finsetSum _ fun τ _ =>
    ((continuous_apply _).comp hA).smul ((planeGenerator τ).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply x).comp hq)))

theorem matrix_act_continuous {Ω : Type} [TopologicalSpace Ω] {G H : Type} [Fintype H]
    (P : Matrix (LiftLabel G n) (LiftLabel H n) ℝ)
    (F : Ω → LiftLabel H n → ℝ) (hF : Continuous F) :
    Continuous (fun ω => P *ᵥ F ω) := by
  apply continuous_pi
  intro a
  exact continuous_finsetSum _ fun b _ => continuous_const.mul ((continuous_apply b).comp hF)

/-- Apply the scalar prediction estimate and the weighted edge correction to the
same copied input. The two terms use the same history moment of the original array. -/
theorem defect_estimate (hL : 0 < L) (hc : (X).IsCompatible g J)
    (i h : ℕ) (hk : i+1+h ≤ J) (D : ℕ → LiftStepData n L)
    (F : FutureArray X n J (i+1+h)) (hs : LiftSmoothKernel ((D i).kernel X i))
    (μ : Measure Ξ) [IsFiniteMeasure μ] (p Cp K R Z : ℝ)
    (hp : 2 ≤ p) (_hCp : 0 ≤ Cp) (hK : 0 ≤ K) (hR : 0 < R) (hZ : 0 ≤ Z)
    (P : (X).Grp i → (X).Grp (i+1) → ℝ) (z : (X).Grp i → Ξ → ℝ)
    (hz : ∀ x, MemLp (z x) (ENNReal.ofReal (2*p)) μ)
    (hzB : ∀ x, lpNorm (z x) (ENNReal.ofReal (2*p)) μ ≤ Z)
    (hMass : ∀ y : (X).Grp (i+1), ∑ z : (X).Grp (i+1),
      (1+((X).per (i+1)).dist y z)⁻¹^10 ≤ R)
    (hEdge : ∀ ω x, let A := copyAt g (i+1+h) (F.coeff ω) (i+1)
      ‖liftAtSite (((X).liftHistoryStep D ω i - liftPlaneKernel P) *ᵥ A) x‖ ≤
        K * z x ω * ∑ e : EdgeOf ((X).Grp (i+1)),
          (1+((X).per (i+1)).dist (((X).per i).blockOf (g i) ((X).per (i+1)) x)
            e.1)⁻¹^10 * ‖liftSpatialGrad ((X).per (i+1)).step
                (fun y (_ : Unit) => liftAtSite A y) e ()‖)
    (hpred : let E := (X).liftAncestor g (i+1) h
      let e := (X).liftAncestor g i 1
      let M := fun y ω => spinMatrix (liftGenerator (F.coeff ω) y)
      squareNorm μ p (fun x (ω : Ξ) => Matrix.toEuclideanLin
        (M (E (e x)) ω - ∑ y, P x y • M (E y) ω) (ω ⟨i,by omega⟩ x : Amb n)) ≤
        Cp * squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x)) :
    let A := F.defect D g hk (show i < i+1+h by omega) hs
    squareNorm μ p (fun a ω => (A.horizontal (show i ≤ J by omega)).coeff ω a) ≤
      Real.sqrt (Fintype.card (Bg.RotPlane n)) *
        (Cp + K * Real.sqrt (2*R*((g i).block.card*R)) * Z *
          Real.sqrt 32 * (L : ℝ)^((h : ℝ)/2)) *
        squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x) := by
  intro A
  let C := F.copy g (show i+1 ≤ i+1+h by omega)
  let V := C.liftStep D (show i < J by omega) hs
  let P' (ω : Ξ) := liftPlaneKernel P *ᵥ C.coeff ω
  let S (ω : Ξ) := (F.copy g (show i ≤ i+1+h by omega)).coeff ω - P' ω
  let T (ω : Ξ) := V.coeff ω - P' ω
  let Q (ω : Ξ) : Config ((X).Grp i) n := ω ⟨i,by omega⟩
  have hP' : Continuous P' := matrix_act_continuous _ _ C.continuous
  have hS : Continuous S := (FutureArray.continuous _).sub hP'
  have hT : Continuous T := V.continuous.sub hP'
  have hQ : Continuous Q := continuous_apply _
  have he (ω : Ξ) : A.coeff ω = S ω - T ω := by
    change (F.copy g _).coeff ω - V.coeff ω = _
    dsimp [S,T]
    abel
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hSm x : MemLp (fun ω => liftGenerator (S ω) x (Q ω x)) (ENNReal.ofReal p) μ :=
    (action_continuous S Q hS hQ x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTm x : MemLp (fun ω => liftGenerator (T ω) x (Q ω x)) (ENNReal.ofReal p) μ :=
    (action_continuous T Q hT hQ x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTm' x : MemLp (fun ω => liftAtSite (T ω) x) (ENNReal.ofReal p) μ :=
    (site_continuous T hT x).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh x ω : liftAtSite (horizontalCoeffs (Q ω) (S ω-T ω)) x =
      liftAtSite ((A.horizontal (show i ≤ J by omega)).coeff ω) x := by
    rw [← he, FutureArray.horizontal_eq]
  have hH x : AEStronglyMeasurable (fun ω =>
      liftAtSite (horizontalCoeffs (Q ω) (S ω-T ω)) x) μ := by
    simp_rw [hh]
    exact ((A.horizontal (show i ≤ J by omega)).size_continuous x).aestronglyMeasurable
  have hsplit := horizontal_mixed μ p (by linarith) Q S T hSm hTm hTm' hH
  simp_rw [hh] at hsplit
  have hS' : squareNorm μ p (fun x ω => liftGenerator (S ω) x (Q ω x)) ≤
      Cp * squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x) := by
    refine le_trans (le_of_eq ?_) hpred
    congr 1
    funext x ω
    dsimp only [S,P',FutureArray.copy,Q]
    rw [liftGenerator_sub, sub_apply, pred_action, map_sub, LinearMap.sub_apply]
    have hC (y : (X).Grp (i+1)) : liftGenerator (C.coeff ω) y =
        liftGenerator (F.coeff ω) ((X).liftAncestor g (i+1) h y) := by
      unfold liftGenerator
      apply Finset.sum_congr rfl
      intro τ _
      change copyAt g (i+1+h) (F.coeff ω) (i+1) (y,τ) • _ = _
      rw [copyAt_depth]
    simp_rw [hC, rotation_matrix_action]
    congr 1
    congr 1
    unfold liftGenerator
    apply Finset.sum_congr rfl
    intro τ _
    rw [copyAt_parent hL hc g rfl i h hk, copyAt_depth]
  let dF (e : EdgeOf ((X).Grp (i+1))) (ω : Ξ) :=
    liftSpatialGrad ((X).per (i+1)).step (fun y ω => liftAtSite (C.coeff ω) y) e ω
  have hdF e : MemLp (dF e) (ENNReal.ofReal (2*p)) μ :=
    (C.size_memLp μ (2*p) _).sub (C.size_memLp μ (2*p) _)
  have ht (ω : Ξ) : T ω = ((X).liftHistoryStep D ω i - liftPlaneKernel P) *ᵥ C.coeff ω := by
    dsimp [T,V,FutureArray.liftStep,P']
    rw [Matrix.sub_mulVec,TorusChain.liftHistoryStep,dite_eq_left (show i < J by omega)]
    rfl
  have hb := weighted_correction (μ := μ) (by linarith : 1 ≤ p) hK hR hZ
    (ordinaryGrid_isLawful φ hL) (hc i (by omega)) hMass dF
    (fun x ω => liftAtSite (T ω) x) z hdF (fun x => (hTm' x).aestronglyMeasurable)
    hz hzB (fun x ω => by rw [ht]; exact hEdge ω x)
  have hc' : squareNorm μ (2*p) dF ≤ Real.sqrt 32 * (L : ℝ)^((h : ℝ)/2) *
      squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x) := by
    refine (le_of_eq ?_).trans (copied_gradient hL hc (i+1) h hk μ (2*p)
      (by linarith) (fun x ω => liftAtSite (F.coeff ω) x) (F.size_memLp μ (2*p)))
    congr 1
    funext e ω
    unfold dF liftSpatialGrad
    congr 1 <;> apply WithLp.ofLp_injective 2 <;> funext τ <;> exact copyAt_depth _ _ _ _ _
  have hn := CostCopied.squareNorm_labels μ p (A.horizontal (show i ≤ J by omega)).coeff
    ((A.horizontal (show i ≤ J by omega)).memLp μ p)
  refine hn.trans ?_
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hc' (by positivity))
  calc
    _ ≤ Real.sqrt (Fintype.card (Bg.RotPlane n)) *
        (Cp * squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x) +
          K * Real.sqrt (2*R*((g i).block.card*R)) * Z *
            (Real.sqrt 32 * (L : ℝ)^((h : ℝ)/2) *
              squareNorm μ (2*p) (fun x ω => liftAtSite (F.coeff ω) x))) := by
        gcongr
        exact hsplit.trans (add_le_add hS' hb')
    _ = _ := by ring

end History
end SigmaModel.CostFixedRotation
