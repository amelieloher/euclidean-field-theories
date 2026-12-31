module

public import SigmaModel.Proofs.Exp.WeightLaw.ChartPackage
public import SigmaModel.Proofs.Exp.WeightLaw.MeanComparison
public import SigmaModel.Proofs.Exp.WeightLaw.StepMarginalUniform
public import SigmaModel.Proofs.Exp.WeightLaw.RotationBounds

/-! Inner law continuity in common reference coordinates (L7080–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase DensityTransferBound GaussianCoordinates Filter Bg MeasureTheory
open scoped Matrix Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The fixed geometry includes all sites and the draw/fixed sets, and the other geometric
quantities used in the mean estimates. -/
structure SameGeometry {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (X₀ : StepOn ℝ n G G') : Prop where
  grid : X.g = X₀.g
  fine : X.T = X₀.T
  coarse : X.T' = X₀.T'
  blocks : X.M = X₀.M
  small : X.u = X₀.u
  cutoff : X.Kc = X₀.Kc

/-- Regularity and the scale bounds required for the inner law estimate. -/
structure InnerScales {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G') (g₀ g₁ : ℝ) : Prop where
  grid : ∃ A₀, X.g.IsRegular A₀
  coarse : X.T.IsCoarse X.g X.T'
  positive : 0 < X.u'
  rotation : X.u' ≤ 1/8
  small₀ : 0 ≤ 3*X.Kc*X.u
  small : 3*X.Kc*X.u ≤ 1/8
  eps₀ : g₀ ≤ X.eps
  eps₁ : X.eps ≤ g₁

/-- The entries of the marginal covariance, stated once so that no caller unfolds them. -/
private theorem marginalCov_entry {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (B : Finset G') (m : Finset (Mark G G')) (I : Finset G) (hI : I ⊆ X.free B m) (i j : I) :
    marginalCov X B m I hI i j = X.covK B m i j := by
  delta marginalCov
  exact rfl

private theorem marginalCov_entry_replaced {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
    (B : Finset G') (m : Finset (Mark G G')) (I : Finset G) (hI : I ⊆ X.free B m) (i j : I) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    marginalCov Y B m I hI i j = Y.covK B m i j := by
  intro Y
  delta marginalCov
  exact rfl

/-- The finite-parameter inner integral at fixed draw and fixed-spin data. -/
theorem inner_law_uniform (X₀ : StepOn ℝ n G G') (C : Finset (StepLabel G G'))
    (j : ℕ) (K γ g₀ g₁ J M : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hJ : 0 ≤ J) (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 < N ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G')
      (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
        X.T,X.T',X.F,X.K⟩
      let B := X₀.selections.support C
      let m := StepOn.patternOf C
      let I := X₀.free B m
      SameGeometry X X₀ → InnerScales X g₀ g₁ → X.S.c₀ = Y.S.c₀ →
      ∀ e : ℝ, 0 ≤ e → e ≤ 1 → LawComparison X Y B m I K γ e →
      TestPackage X C M →
      ∀ (choice : G' → Option Lattice), (∀ y k, choice y = some k → k ∈ X.g.block) →
      ∀ (V : Config G' n) (η : Config (X.fixed B m) n) (A : Fin j → G' → Skew n),
      X.GoodOutput C V →
      (∀ o, PointJet 8 (fun z => (rotateSpins A z V o : Amb n)) 0 J) →
      (∀ o, PointJet 8 (fun z =>
        (frameRotation A z o).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0 J) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, PointJet 8
        (fun y => stepTest X B m η I V A (fun W => X.integrand B C W choice) y
          (heldRead (stepPoles X I V) (heldSites (physicalSites X B C) I)
            (stepFrames X I A y) v)) z D) →
      (∀ v, jetNorm 8
        (fun y => stepTest X B m η I V A (fun W => X.integrand B C W choice) y
          (heldRead (stepPoles X I V) (heldSites (physicalSites X B C) I)
            (stepFrames X I A y) v)) 0 ≤ Real.exp 1*M) →
      let f := fun z =>
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (X.sample B m (rotateSpins A z V) η Z) ∂X.noise n B m) -
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (Y.sample B m (rotateSpins A z V) η Z) ∂Y.noise n B m)
      ContDiffAt ℝ 8 f 0 ∧ jetNorm 8 f 0 ≤ N*e := by
  classical
  let B := X₀.selections.support C
  let m := StepOn.patternOf C
  let I := X₀.free B m
  obtain ⟨L,hL,hMean⟩ := mean_comparison X₀ B m j K J (zero_le_one.trans hK) hJ
  obtain ⟨D,hD,hMarg⟩ := step_marginal_uniform (n := n) (G' := G') 8 j I γ K J L
    g₀ g₁ (Real.exp 1*M) hγ hγ₁ hK hJ hL.le hg₀ hg₁ (by positivity)
  let R := max 1 L
  let N := D*R
  refine ⟨N,by dsimp [N,R]; positivity,?_⟩
  intro 𝕜 _ X O' S' a' Y B' m' I' hgeo hsc hc e he he' hLaw hTest choice hchoice V η A
    hGood hV hFrame hDom hBase f
  have hB : X.selections.support C = B := by
    exact selection_support_eq_of_scales X X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks C
  change LawComparison X Y B m I K γ e at hLaw
  have hI : I ⊆ X.free B m := hLaw.free.symm ▸ Finset.Subset.rfl
  have hI₀ : physicalSites X B C ⊆ I :=
    (physical_subset_read X B C).trans ((read_subset_free X B C).trans
      (le_of_eq hLaw.free))
  have hdep (W : Config G' n) :
      DependsOn (X.integrand B C W choice) ((I ∪ X.fixed B m : Finset G) : Set G) := by
    rw [← hLaw.free,free_fixed_union,← hB]
    exact hTest.input choice hchoice W
  have hΨ : Measurable (fun p : Config G' n × Config G n => X.integrand B C p.1 choice p.2) := by
    rw [← hB]
    exact hTest.measurable choice
  have hCap (W : Config G' n) (q : Config G n)
      (h : X.integrand B C W choice q ≠ 0) :
      ∀ x ∈ physicalSites X B C, X.turnSq W q x ≤ (3*X.Kc*X.u)^2 := by
    rw [← hB] at h ⊢
    exact hTest.cap choice W q h
  have hM' := hMean 𝕜 X hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks hgeo.small hgeo.cutoff
    O' S' a' e γ he he' hsc.grid hsc.coarse hc hLaw V A η hV
  have hRe : e ≤ R*e := le_mul_of_one_le_left he (le_max_left _ _)
  obtain ⟨hs,hbound⟩ := hMarg 𝕜 X O' S' a' B m η (physicalSites X B C) V A hI₀ hI (R*e)
    (fun W => X.integrand B C W choice) hsc.eps₀ hsc.eps₁ (by positivity)
    hsc.small₀ hsc.small hLaw.pos hLaw.pos' (hLaw.psd hI) (hLaw.psd' hI)
    (fun i j => (congrArg abs (marginalCov_entry X B m I hI i j)).trans_le
      ((Real.norm_eq_abs _).symm.trans_le (hLaw.cov i j)))
    (fun i j => (congrArg abs (marginalCov_entry_replaced X O' S' a' B m I hI i j)).trans_le
      ((Real.norm_eq_abs _).symm.trans_le (hLaw.cov' i j)))
    (fun i j => (congrArg₂ (fun a b => |a-b|) (marginalCov_entry X B m I hI i j)
      (marginalCov_entry_replaced X O' S' a' B m I hI i j)).trans_le
      ((Real.norm_eq_abs _).symm.trans_le ((hLaw.cov_diff i j).trans hRe)))
    (fun i => hFrame _) (fun i => (hM' i).1) (fun i => (hM' i).2.1)
    (fun i => (hM' i).2.2.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) he))
    hdep hΨ hCap (step_frames_near X (physicalSites X B C) I V A) hDom hBase
  exact ⟨hs,hbound.trans_eq (by dsimp [N]; ring)⟩

end SigmaModel.WeightLaw


