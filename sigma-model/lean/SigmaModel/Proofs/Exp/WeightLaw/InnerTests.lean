module

public import SigmaModel.Proofs.Exp.WeightLaw.InnerLaw
public import SigmaModel.Proofs.Exp.WeightLaw.OuterLaw
public import SigmaModel.Proofs.Exp.IntegralBase.Guard

/-! Mixed inner law estimates as rotation jets on the output support (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase MeasureTheory Filter DensityTransferBound
open scoped Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The full output graph stays good in a neighbourhood of every rotation origin. -/
theorem good_germ {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (V : Config G' n) (hGood : X.GoodOutput C V)
    (j : ℕ) (A : Fin j → G' → Skew n) :
    ∀ᶠ z in nhds (0 : Fin j → ℝ), X.GoodOutput C (rotateSpins A z V) := by
  classical
  have h (l : StepLabel G G') (hl : l ∈ C) : ∀ᶠ z in nhds (0 : Fin j → ℝ),
      ∀ f ∈ X.T'.bondsIn (X.supp l), Sum.inr (Sum.inr f) ∉ StepOn.patternOf C →
        ‖X.T'.diff (rotateSpins A z V) f‖ < 4*X.u' := by
    apply (Filter.eventually_all_finset _).mpr
    intro f hf
    by_cases hm : Sum.inr (Sum.inr f) ∉ StepOn.patternOf C
    · have hcont : ContinuousAt (fun z => ‖X.T'.diff (rotateSpins A z V) f‖) 0 := by
        unfold Periods.diff
        simp only [← frameRotation_spin]
        exact ((frameRotation_smooth A _ _ (r := 1)).continuous.continuousAt.sub
          (frameRotation_smooth A _ _ (r := 1)).continuous.continuousAt).norm
      filter_upwards [hcont.eventually_lt continuousAt_const (by
        simpa only [rotate_zero] using hGood l hl f hf hm)] with z hz _
      exact hz
    · exact Filter.Eventually.of_forall fun _ hh => (hm hh).elim
  exact (Filter.eventually_all_finset C).mpr h

/-- A bounded test may be given a larger uniform budget. -/
theorem TestPackage.mono {𝕜 : Type} [RCLike 𝕜] {X : StepOn 𝕜 n G G'}
    {C : Finset (StepLabel G G')} {M N : ℝ} (h : TestPackage X C M) (hle : M ≤ N) :
    TestPackage X C N :=
  ⟨h.nonneg.trans hle,h.output,h.input,h.measurable,h.cap,
    fun A hA V hV q => (h.value A hA V hV q).trans hle,h.smooth,
    fun hn A hA V hV q j D hj hd k hk => (h.jets hn A hA V hV q j D hj hd k hk).trans hle⟩

/-- The law integral reads the output on the finite support, including its mean and test. -/
theorem inner_output_local {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
    (C : Finset (StepLabel G G')) (M : ℝ) (hTest : TestPackage X C M)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (B : Finset G')
    (hB : X.selections.support C = B) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    let m := StepOn.patternOf C
    ∀ (choice : G' → Option Lattice), (∀ y k, choice y = some k → k ∈ X.g.block) →
      ∀ η : Config (X.fixed B m) n,
      DependsOn (fun W =>
        (∫ Z, X.integrand B C W choice (X.sample B m W η Z) ∂X.noise n B m) -
        ∫ Z, X.integrand B C W choice (Y.sample B m W η Z) ∂Y.noise n B m) (B : Set G') := by
  subst B
  intro Y m choice hchoice η W W' hWW'
  let B := X.selections.support C
  have he (Z : StepOn 𝕜 n G G') (hs : Z.g = X.g) (ht : Z.T = X.T)
      (ht' : Z.T' = X.T') (hsite : Z.sites B = X.sites B)
      (η' : Config (Z.fixed B m) n) :
      (∫ z, X.integrand B C W choice (Z.sample B m W η' z) ∂Z.noise n B m) =
      ∫ z, X.integrand B C W' choice (Z.sample B m W' η' z) ∂Z.noise n B m := by
    apply integral_congr_ae
    filter_upwards [] with z
    have he := hTest.output choice (Z.sample B m W η' z) hWW'
    change X.integrand B C W choice (Z.sample B m W η' z) =
      X.integrand B C W' choice (Z.sample B m W η' z) at he
    rw [he]
    apply hTest.input _ hchoice W'
    intro x hx
    exact (sample_on_region Z (hs.symm ▸ hg) (by rw [hs,ht,ht']; exact hc) B m
      W W' (fun y hy => (hWW' y hy).symm) η' z x (hsite.symm ▸ hx)).symm
  exact congrArg₂ (· - ·) (he X rfl rfl rfl rfl η) (he Y rfl rfl rfl rfl η)

end SigmaModel.WeightLaw

