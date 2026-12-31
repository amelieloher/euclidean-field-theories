module

public import SigmaModel.Proofs.Lift.JointDivergence.Data
public import SigmaModel.Proofs.Lift.Pushforward.Proof
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Exact chart identity for the joint divergence
LiftJointDivergence, L4050–L4056. Apply the parent-chart pushforward
and transport both the scalar residual and its output-only mean.
-/

public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.Elementwise
namespace SigmaModel.LiftJointDivergenceProof

open Bg Matrix LiftInverseSource LiftUncutSmoothProof
open LiftFlatScore (radius scale siteVector siteVector_apply siteVector_norm siteVector_frame)

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {e : Sph n}
    {α : LiftLabel (LiftFlatScore.Coarse D) n} {c C B : ℝ} {d E : ℕ}

/-- The output-only term of L4054 in the actual parent coordinates. -/
@[expose] def outputTerm (D : LiftStepData n L) (C : ℝ) (J : ℕ)
    (α : LiftLabel (LiftFlatScore.Coarse D) n) (V : Config (LiftFlatScore.Coarse D) n) : ℝ :=
  let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  D.uncutSource V α 0 + liftInverseMean P m (D.chart.perturbation V)
    (fun z => D.uncutSource V α z - D.uncutSource V α 0) J

/-- The Gaussian mean in the prepared common coordinates. -/
@[expose] def Prepared.mean (a : Prepared D e α c C B d E) (J : ℕ)
    (w : D.OutputCoord → ℝ) : ℝ :=
  let P := liftGaussianCov (Real.log D.strength) C (a.H w)
  let m := liftGaussianMean P (a.linear w)
  liftInverseMean P m (fun z => a.W (w,z)) (fun z => a.f (w,z)) J

/-- The scalar residual in the prepared common coordinates. -/
@[expose] def Prepared.residual (a : Prepared D e α c C B d E) (J : ℕ)
    (p : D.CommonCoords) : ℝ :=
  let P := liftGaussianCov (Real.log D.strength) C (a.H p.1)
  let m := liftGaussianMean P (a.linear p.1)
  let score := fun z i => (a.H p.1 *ᵥ z) i + a.linear p.1 i +
    coordDeriv i (fun z => a.W (p.1,z)) z
  a.f p - coordDiv score
    (liftInverseScalar P m (fun z => a.W (p.1,z)) (fun z => a.f (p.1,z)) J) p.2 -
      a.mean J p.1

private theorem frame_orthogonal_at (hready : ChartReady D)
    (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
    let V := D.chart.outputAt e w
    let R := D.chart.commonFrame e V
    Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
  intro V R
  have hg := (ready_scales hready).2
  have hdom := outputDomain_of_norm D.chart e
    (hw.trans (pow_le_pow_right₀ hready.hs (by omega : 45 ≤ 60))) hg
  have hor := commonFrame_orthogonal D.chart e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hdom _))
  have hR : Rᵀ * R = 1 := by
    convert hor.1 using 1
    ext i j
    simp [Matrix.one_apply]
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

/-- The prepared slice and the parent slice describe the same inverse data. -/
private theorem Prepared.frame_data (a : Prepared D e α c C B d E)
    (hready : ChartReady D) (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
    let V := D.chart.outputAt e w
    let R := D.chart.commonFrame e V
    let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
    let m := liftGaussianMean P (D.chart.drift V)
    let f := fun z => D.uncutSource V α z - D.uncutSource V α 0
    Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
    a.H w = Rᵀ * D.chart.precision V * R ∧
    a.linear w = Rᵀ *ᵥ D.chart.drift V ∧
    liftGaussianCov (Real.log D.strength) C (a.H w) = Rᵀ * P * R ∧
    liftGaussianMean (liftGaussianCov (Real.log D.strength) C (a.H w)) (a.linear w) =
      Rᵀ *ᵥ m ∧
    (fun z => a.W (w,z)) = (D.chart.perturbation V) ∘ (fun z => R *ᵥ z) ∧
    (fun z => a.f (w,z)) = f ∘ (fun z => R *ᵥ z) := by
  intro V R P m f
  have horth : Rᵀ * R = 1 ∧ R * Rᵀ = 1 := frame_orthogonal_at (e := e) hready w hw
  obtain ⟨hR,hR'⟩ := horth
  have hH : a.H w = Rᵀ * D.chart.precision V * R := a.H_eq w hw
  have hl : a.linear w = Rᵀ *ᵥ D.chart.drift V := a.linear_eq w hw
  have hP : liftGaussianCov (Real.log D.strength) C (a.H w) = Rᵀ * P * R := by
    rw [hH]
    exact covariance_conjugate _ C _ R hR hR'
  have hm : liftGaussianMean (liftGaussianCov (Real.log D.strength) C (a.H w))
      (a.linear w) = Rᵀ *ᵥ m := by
    rw [hP,hl,liftGaussianMean]
    simp only [m, liftGaussianMean, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hR', Matrix.mul_one]
  refine ⟨hR,hR',hH,hl,hP,hm,funext fun z => ?_,funext fun z => ?_⟩
  · rw [a.W_eq w hw]
    rfl
  · rw [a.f_eq w hw]
    simp [commonUncentered, V, R, f, Matrix.mulVec_zero]

/-- The actual output term agrees with its common-frame expression. -/
theorem Prepared.output_eq (a : Prepared D e α c C B d E)
    (hready : ChartReady D) (hc : 0 < c) (hcC : c ≤ C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (J : ℕ) (w : D.OutputCoord → ℝ) (hw : w ∈ OutputBox D) :
    outputTerm D C J α (D.chart.outputAt e w) =
      commonUncentered D e α (w,0) + a.mean J w := by
  let V := D.chart.outputAt e w
  let R := D.chart.commonFrame e V
  let P := liftGaussianCov (Real.log D.strength) C (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let f := fun z => D.uncutSource V α z - D.uncutSource V α 0
  obtain ⟨hR,hR',_,_,hP',hm',hW',hf'⟩ := a.frame_data hready w hw
  have hP : P.PosDef := (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hmean := inverseMean_transport P Rᵀ m hP (by simpa using hR')
    (by simpa using hR) (D.chart.perturbation V) f
    (a.parent_W_poly w hw) (a.parent_f_poly w hw) J
  simp only [Matrix.transpose_transpose] at hmean
  unfold outputTerm Prepared.mean
  change D.uncutSource V α 0 + liftInverseMean P m (D.chart.perturbation V) f J =
    commonUncentered D e α (w,0) + _
  dsimp only
  rw [hm',hP',hW',hf',hmean]
  simp [commonUncentered,V,Matrix.mulVec_zero]

private theorem rotated_box (hready : ChartReady D) (hn : (n : ℝ) ≤ Real.log D.strength)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    let V := D.chart.outputAt e p.1
    ∀ x, ‖(WithLp.toLp 2 (fun j : Fin n =>
      (D.chart.commonFrame e V *ᵥ p.2) (x,j)) : Amb n)‖ ≤ Real.log D.strength ^ 58 := by
  intro V x
  have hw : p.1 ∈ OutputBox D := hp.1
  have hz : ‖p.2‖ ≤ Real.log D.strength ^ 55 := by
    have h := hp.2
    change ‖p.2‖ ≤ Real.log D.strength ^ (55 : ℝ) at h
    rw [show (55 : ℝ) = ((55 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hdom := outputDomain_of_norm D.chart e
    (hw.trans (pow_le_pow_right₀ hready.hs (by omega : 45 ≤ 60))) (ready_scales hready).2
  have hV : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) :=
    lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hdom _)
  have he : (WithLp.toLp 2 (fun j : Fin n =>
      (D.chart.commonFrame e V *ᵥ p.2) (x,j)) : Amb n) =
      siteVector x (D.chart.commonFrame e V *ᵥ p.2) := by
    ext j
    simp [siteVector_apply]
  rw [he,siteVector_frame,(ShortestRotation.proof n e (V (D.chart.parent x)) hV).1]
  calc
    _ ≤ n * ‖p.2‖ := ((siteVector x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (siteVector_norm x) (norm_nonneg _))
    _ ≤ Real.log D.strength * Real.log D.strength ^ 55 :=
      mul_le_mul hn hz (norm_nonneg _) (zero_le_one.trans hready.hs)
    _ = Real.log D.strength ^ 56 := by ring
    _ ≤ _ := pow_le_pow_right₀ hready.hs (by omega)

/-- On the comparison box the prepared residual is exactly the joint divergence
minus the output term in the statement. -/
theorem Prepared.residual_eq (a : Prepared D e α c C B d E)
    (hready : ChartReady D) (hn : (n : ℝ) ≤ Real.log D.strength)
    (hc : 0 < c) (hcC : c ≤ C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d' : ℕ → ℕ) (Cjet : ℕ → ℝ)
    (hlocal : D.IsLocal φ A F σpoly Bpoly d' Cjet)
    (J : ℕ) (hJ : D.order = J) (hC : D.upper = C)
    (p : D.CommonCoords) (hp : p ∈ D.commonBox 55) :
    a.residual J p =
      (let v := D.commonRead e p
       liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
         D.uncut (Pi.single α 1) v.1 v.2 - outputTerm D C J α v.2) := by
  let s := Real.log D.strength
  let V := D.chart.outputAt e p.1
  let R := D.chart.commonFrame e V
  let H := D.chart.precision V
  let l := D.chart.drift V
  let P := liftGaussianCov s C H
  let m := liftGaussianMean P l
  let W := D.chart.perturbation V
  let f := fun z => D.uncutSource V α z - D.uncutSource V α 0
  let z := R *ᵥ p.2
  have hw : p.1 ∈ OutputBox D := hp.1
  obtain ⟨hR,hR',hH,hl,hP',hm',hW',hf'⟩ := a.frame_data hready p.1 hw
  have hP : P.PosDef := (LiftGaussian.proof c C hc hcC H s (hspec V)).1
  have hz : Rᵀ *ᵥ z = p.2 := by
    change Rᵀ *ᵥ (R *ᵥ p.2) = p.2
    change Rᵀ * R = 1 at hR
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hres := residual_transport P H Rᵀ m l hP (by simpa using hR')
    (by simpa using hR) W f (a.parent_W_poly p.1 hw) (a.parent_f_poly p.1 hw) J z
  simp only [Matrix.transpose_transpose] at hres
  change f (R *ᵥ (Rᵀ *ᵥ z)) -
    coordDiv (fun y i => ((Rᵀ * H * R) *ᵥ y) i + (Rᵀ *ᵥ l) i +
      coordDeriv i (W ∘ fun y => R *ᵥ y) y)
      (liftInverseScalar (Rᵀ * P * R) (Rᵀ *ᵥ m)
        (W ∘ fun y => R *ᵥ y) (f ∘ fun y => R *ᵥ y) J) (Rᵀ *ᵥ z) -
      liftInverseMean (Rᵀ * P * R) (Rᵀ *ᵥ m)
        (W ∘ fun y => R *ᵥ y) (f ∘ fun y => R *ᵥ y) J =
    f z - coordDiv (fun y i => (H *ᵥ y) i + l i + coordDeriv i W y)
      (liftInverseScalar P m W f J) z - liftInverseMean P m W f J at hres
  rw [hz, ← hH, ← hl, ← hP', ← hm', ← hW', ← hf'] at hres
  have hfz : a.f p = f z := by
    have h := congrFun hf' p.2
    simpa [Function.comp_def, f, z] using h
  have hres' : a.residual J p =
      f z - coordDiv (fun y i => (H *ᵥ y) i + l i + coordDeriv i W y)
        (liftInverseScalar P m W f J) z - liftInverseMean P m W f J := by
    unfold Prepared.residual Prepared.mean
    rw [hfz]
    exact hres
  have hb : Real.exp 1 < D.strength := by
    rw [← Real.exp_log hready.positive]
    exact Real.exp_lt_exp.mpr (by linarith [hready.log_ge])
  have hsmall : 2 * spinNoise D.strength * s ^ 60 < 1 / 2 := by
    have h := (ready_scales hready).1
    have hsc : 0 ≤ scale D := by unfold scale spinNoise radius; positivity
    rw [abs_of_nonneg hsc] at h
    simpa [scale, radius, s, mul_comm, mul_left_comm, mul_assoc] using h
  have hbox := rotated_box (e := e) hready hn p hp
  have hpush := LiftJointPushforward.proof D φ A F σpoly Bpoly d' Cjet hlocal hb
    hsmall V (by rw [hC]; exact hP) α z hbox
  change liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
    D.uncut (Pi.single α 1) (D.chart.read V z) V =
      D.uncutSource V α z -
        coordDiv (fun y i => (H *ᵥ y) i + l i + coordDeriv i W y)
          (liftInverseScalar (liftGaussianCov s D.upper H)
            (liftGaussianMean (liftGaussianCov s D.upper H) l) W f D.order) z at hpush
  rw [hC,hJ] at hpush
  rw [hres']
  change _ = liftJointDiv _ D.uncut _ (D.chart.read V z) V - outputTerm D C J α V
  rw [hpush]
  unfold outputTerm
  change _ = D.uncutSource V α z - _ -
    (D.uncutSource V α 0 + liftInverseMean P m W f J)
  dsimp [f]
  ring

end

end SigmaModel.LiftJointDivergenceProof
