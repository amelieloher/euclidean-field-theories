module

public import SigmaModel.Statements.Lift.Expansion
public import SigmaModel.Proofs.Lift.Pushforward.CoordinateScore
public import SigmaModel.Proofs.Lift.Pushforward.ProjectedInverse
public import SigmaModel.Proofs.Lift.UncutEquivariance.Source
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# LiftJointPushforward

The exact pushforward in e.lift.joint, L4050, with the graph-chart area term of L3877
and the horizontal rotation generator of L4009–L4014.
-/

public section

open scoped Matrix RealInnerProductSpace
open Matrix
namespace SigmaModel

namespace LiftPushforward

open Bg Classical

noncomputable section

private theorem chart_scale {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (hb : Real.exp 1 < D.strength)
    (hs : 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1 / 2) :
    ChartScale D := by
  have hb0 := (Real.exp_pos 1).trans hb
  exact ⟨(Real.lt_log_iff_exp_lt hb0).mpr hb, inv_pos.mpr (Real.sqrt_pos.mpr hb0), hs⟩

private theorem log_two_le {X Y : Type} {n : ℕ}
    (D : LiftChart X Y n) (hb : 0 < D.strength) (S : ChartScale D) :
    2 ≤ scale D := by
  by_contra! hl
  have h₁ := Real.exp_lt_exp.mpr hl
  rw [show scale D = Real.log D.strength from rfl, Real.exp_log hb,
    show (2 : ℝ) = 1+1 by norm_num, Real.exp_add] at h₁
  have hb9 : D.strength < 9 := by
    have h := Real.exp_one_lt_three
    nlinarith [Real.exp_pos 1]
  have hsq := Real.sq_sqrt hb.le
  have hs : Real.sqrt D.strength < 3 := by nlinarith [Real.sqrt_nonneg D.strength]
  have hp : 1 ≤ scale D ^ 60 := one_le_pow₀ S.log_pos.le
  have hg := S.noise_pos
  have hh : 2 * noise D ≤ 2 * noise D * scale D ^ 60 := by
    exact le_mul_of_one_le_right (by positivity) hp
  have hn := hh.trans_lt S.small
  have hx : noise D * Real.sqrt D.strength = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hb).ne'
  nlinarith [mul_pos hg (sub_pos.mpr hs)]

/-- The smooth extension of the local joint action, valid as soon as there is a rotation plane. -/
private theorem action_extension {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ} {Bpoly : ℝ}
    (hn : 2 ≤ n) (hg : D.grid.IsRegular A)
    (hform : IsForm F D.form) (hcoef : CoefBound (D.rules.poly D.level) σpoly Bpoly)
    (hrem : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hs : 3 ≤ 1 + Real.log D.strength) (hb : 1 ≤ D.strength) :
    ∃ f : (LiftUncut.Fine D → Amb n) × (LiftUncut.Coarse D → Amb n) → ℝ,
      ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V := by
  obtain ⟨U, hU, htrace⟩ := LiftUncut.action_extension D hform hcoef hrem hs hb
  let X := liftAux L D.strength
  let K := LocDerivative.ambientTransition (n := n) X D.grid D.strength 0
  have hK := LocDerivative.ambientTransition_smooth X BlockKernel.proof
    hn hg (show 0 < D.strength by linarith) 0
  have hpos (p : (X.Grp 1 → Amb n) × (X.Grp 0 → Amb n)) : 0 < K p := by
    apply Finset.prod_pos
    intro Y _
    exact LocDerivative.blockKernel_pos (by omega : 0 < n) hg D.strength _ _
  let f (p : (LiftUncut.Fine D → Amb n) × (LiftUncut.Coarse D → Amb n)) :=
    U p.1 - Real.log (K (p.2, p.1))
  refine ⟨f, (hU.comp contDiff_fst).sub
    ((hK.comp (contDiff_snd.prodMk contDiff_fst)).log fun p => (hpos (p.2, p.1)).ne'), ?_⟩
  intro q V
  change U (ambientConfig q) - Real.log (K (ambientConfig V, ambientConfig q)) = _
  rw [htrace]
  change _ = D.chart.action q + -Real.log (K (ambientConfig V, ambientConfig q))
  ring

private theorem basis_const_add {X : Type} {n : ℕ} (a : LiftLabel X n)
    (c : ℝ) (F : Config X n → ℝ) (q : Config X n) :
    liftBasisDeriv a (fun q => c + F q) q = liftBasisDeriv a F q := by
  unfold liftBasisDeriv locWordDeriv
  change iteratedFDeriv ℝ 1 _ _ _ = iteratedFDeriv ℝ 1 _ _ _
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_const_add]

private theorem basis_const {X : Type} {n : ℕ} (a : LiftLabel X n)
    (c : ℝ) (q : Config X n) :
    liftBasisDeriv a (fun _ => c) q = 0 := by
  apply LocScore.wordDeriv_singleton
  exact hasDerivAt_const _ _

private theorem joint_split {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (V : Config (LiftUncut.Coarse D) n) (α : LiftLabel (LiftUncut.Coarse D) n)
    (w : ParentField D.chart V) (hw : ∀ q x,
      D.uncutCorrection q V x α = correction D.chart V w q x)
    (z : D.InputCoord → ℝ) :
    liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
      D.uncut (Pi.single α 1) (D.chart.read V z) V =
      D.uncutSource V α z +
        liftDiv (fun q => D.chart.action q + D.chart.cost q V)
          (correction D.chart V w) (D.chart.read V z) := by
  let q := D.chart.read V z
  let S := fun q V => D.chart.action q + D.chart.cost q V
  let c (a : LiftLabel (LiftUncut.Fine D) n) := D.chartPrediction q V a α
  have hcol (q' : Config (LiftUncut.Fine D) n) (a : LiftLabel (LiftUncut.Fine D) n) :
      (D.uncut q' V *ᵥ Pi.single α 1) a = c a + correction D.chart V w q' a := by
    simp [LiftStepData.uncut, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, hw, c,
      LiftStepData.chartPrediction]
  have hpred (q' : Config (LiftUncut.Fine D) n) (a : LiftLabel (LiftUncut.Fine D) n) :
      (D.chartPrediction q' V *ᵥ Pi.single α 1) a = c a := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, c, LiftStepData.chartPrediction]
  change liftJointDiv S D.uncut (Pi.single α 1) q V =
    liftJointDiv S D.chartPrediction (Pi.single α 1) q V +
      liftDiv (fun q => S q V) (correction D.chart V w) q
  unfold liftJointDiv liftDiv
  simp_rw [hcol, hpred, basis_const_add, basis_const, sub_zero, add_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem prove {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ)
    (hlocal : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hb : Real.exp 1 < D.strength)
    (hsmall : 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1 / 2)
    (V : Config (LiftUncut.Coarse D) n)
    (hP : (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef)
    (α : LiftLabel (LiftUncut.Coarse D) n) (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖(WithLp.toLp 2 (fun j : Fin n => z (x,j)) : Amb n)‖ ≤
      Real.log D.strength ^ 58) :
    liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
      D.uncut (Pi.single α 1) (D.chart.read V z) V =
    D.uncutSource V α z - coordDiv
      (fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
        coordDeriv i (D.chart.perturbation V) y)
      (liftInverseScalar (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V))
        (liftGaussianMean (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V))
          (D.chart.drift V)) (D.chart.perturbation V)
        (fun y => D.uncutSource V α y - D.uncutSource V α 0) D.order) z := by
  let S := chart_scale D.chart hb hsmall
  have hb0 : 0 < D.strength := (Real.exp_pos 1).trans hb
  have hn : 2 ≤ n := by
    have h := α.2.property
    have h₁ := α.2.val.1.isLt
    have h₂ := α.2.val.2.isLt
    omega
  have hs : 3 ≤ 1 + Real.log D.strength := by
    have h := log_two_le D.chart hb0 S
    change 2 ≤ Real.log D.strength at h
    linarith
  have hb1 : 1 ≤ D.strength := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hb.le
  obtain ⟨_, hg, hF, _, hcoef, _, hrem, _⟩ := hlocal
  obtain ⟨U, hU, htrace⟩ := action_extension D hn hg hF hcoef hrem hs hb1
  have hsmall' : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1 := by
    rw [← pow_mul]
    norm_num
    linarith
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let W := D.chart.perturbation V
  let f := fun y => D.uncutSource V α y - D.uncutSource V α 0
  have hW : HasPolynomialJets W :=
    LiftUncut.perturbation_jets D.chart V S.noise_pos.le S.log_pos.le hsmall' U hU htrace
  have hf : HasPolynomialJets f :=
    LiftUncut.source_jets D V (Pi.single α 1) S.noise_pos.le S.log_pos.le hsmall' U hU htrace
  have hfp : ∀ y, f (D.chart.tangent V *ᵥ y) = f y := by
    intro y
    simp only [f, LiftStepData.uncutSource, read_projected]
  obtain ⟨hw₁, hw₂, hw₃⟩ := inverse_projected (D.chart.tangent V) P
    (tangent_symm D.chart V) (tangent_idem D.chart V) (covariance_commutes D.chart V D.upper)
    hP m hW hf (perturbation_projected D.chart V) hfp D.order
  let w : ParentField D.chart V :=
    ⟨liftInverseScalar P m W f D.order, hw₁, hw₂, hw₃⟩
  have hcol (q : Config (LiftUncut.Fine D) n) (x : LiftLabel (LiftUncut.Fine D) n) :
      D.uncutCorrection q V x α = correction D.chart V w q x := rfl
  have hz' (x : LiftUncut.Fine D) :
      ‖spinChartProject (pole D.chart V x) z x‖ < scale D.chart ^ 60 := by
    apply (project_norm_le D.chart V z x).trans_lt
    have h : LiftFlatScore.siteVector x z = (WithLp.toLp 2 (fun j => z (x,j)) : Amb n) := by
      ext j
      exact LiftFlatScore.siteVector_apply x z j
    rw [h]
    exact (hz x).trans_lt (pow_lt_pow_right₀ S.log_pos (by norm_num))
  rw [joint_split D V α w hcol z, correction_divergence D.chart V S w z hz'
    (precision_symmetric D.chart V (kinetic_symmetric D S hF))
    (hW.1.differentiable (by simp) z) (fun q => U (q, ambientConfig V))
    ((hU.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))
    (fun q => htrace q V)]
  rw [sub_eq_add_neg]
  congr 3
  funext y i
  congr 2

end
end LiftPushforward

theorem LiftJointPushforward.proof : LiftJointPushforward.Stmt := by
  intro n L _ D φ A F σpoly Bpoly d Cjet hlocal hb
  dsimp only
  intro hs V hP α z hz
  exact LiftPushforward.prove D φ A F σpoly Bpoly d Cjet hlocal hb hs V hP α z hz

end SigmaModel
