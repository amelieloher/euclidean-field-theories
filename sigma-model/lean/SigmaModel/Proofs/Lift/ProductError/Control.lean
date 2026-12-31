module

public import SigmaModel.Proofs.Lift.ProductError.Scales
public import SigmaModel.Proofs.Lift.OffsetZeros.Zeros
public import SigmaModel.Proofs.Lift.Equivariance.Closed.LiftOneEquivariance
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! The one-step hypotheses for the product error of L4289, on a common prefix
and a single family of kernels. -/

public section

namespace SigmaModel.LiftProductError

private theorem local_mono {n L : ℕ} {D : LiftStepData n L}
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σ : ℕ → ℕ → ℝ}
    {B B' : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (h : D.IsLocal φ A F σ B d Cjet) (hB : B ≤ B') :
    D.IsLocal φ A F σ B' d Cjet := by
  obtain ⟨hg, hr, hf, hc, hpoly, hrest⟩ := h
  refine ⟨hg, hr, hf, hc, ?_, hrest⟩
  intro p hp
  exact ⟨(hpoly p hp).1, fun s => ((hpoly p hp).2 s).trans hB⟩

structure KernelControls {n L : ℕ} [NeZero L] (X : TorusChain) (D : ℕ → LiftStepData n L)
    (φ : ℝ → ℝ) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β ρ H₀ : ℝ) (m : ℕ) : Prop where
  smooth : ∀ j < m, LiftSmoothKernel ((D j).kernel X j)
  major : ∀ j < m, LiftStepMajorized X (ordinaryGrid φ L) j ((D j).kernel X j) ρ H₀
  zeros : ∀ j < m, LiftOffsetCancels X g b β j ((D j).kernel X j)

theorem controls (hGradient : LiftGradient.Stmt) (hSmooth : LiftOneSmooth.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) :
    ∃ Lu : ℕ, ∀ L [NeZero L], 2 ≤ L → Lu ≤ L →
      ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σ → (∀ p ∈ polyOrders, 0 < σ p.1 p.2) →
      0 < c → c ≤ C →
      ∃ ρ H₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < H₀ ∧
      ∀ Jorder (Cjet : ℕ → ℝ), ∃ u : ℝ,
      ∀ (X : TorusChain) (J m : ℕ) (b B : ℕ → ℝ) (β T : ℝ)
        (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
        (D : ℕ → LiftStepData n L),
        u ≤ T → m < J → X.IsCompatible K.grid J →
        (∀ j < J, (K.grid j).IsRegular A ∧ 0 < b j) →
        ScaleBounds X b B J m T →
        LiftProductFamily D K φ A F σ C_L d c C Jorder m Cjet b κ Cfree →
        KernelControls X D φ K.grid b β ρ H₀ m := by
  obtain ⟨Lu, major⟩ := hGradient n hn φ A F
  refine ⟨Lu, ?_⟩
  intro L _ hL hLu K C_L σ d c C hreg hσ hc hC
  obtain ⟨ρ, H₀, hρ, hρ', hH₀, major⟩ := major L hL hLu σ (max C_L 1)
    d c C hσ (zero_lt_one.trans_le (le_max_right _ _)) hc hC
  refine ⟨ρ, H₀, hρ, hρ', hH₀, ?_⟩
  intro Jorder Cjet
  obtain ⟨bu, hbu, major⟩ := major Jorder Cjet
  obtain ⟨_, smooth⟩ := hSmooth n hn L hL φ A F σ C_L d c C 2 hc hC (by norm_num) 0
  obtain ⟨_, bs, _, hbs, smooth⟩ := smooth Jorder Cjet
  obtain ⟨bv, hbv, equiv⟩ := LiftOneEquivariance.proof n hn L hL φ A F σ C_L d Cjet Jorder
  let u := max bu (max bs bv)
  refine ⟨u, ?_⟩
  intro X J m b B β T κ Cfree D hU hmJ hcomp hsteps hsc family
  have hpatch (j : ℕ) (hj : j < m) : LiftPatchPeriod (D j) X j := by
    have hh := (family j hj).1
    refine ⟨by rw [LiftStepData.grid, hh.1, hh.2.1]; exact hcomp j (hj.trans hmJ), ?_⟩
    rw [hh.2.2.1]
    exact hsc.period j hj.le
  have hstr (j : ℕ) (hj : j < m) : u ≤ (D j).strength := by
    rw [(family j hj).1.2.2.1]
    exact hU.trans (hsc.strength j hj.le)
  have hsmooth (j : ℕ) (hj : j < m) : LiftSmoothKernel ((D j).kernel X j) := by
    obtain ⟨hm, ho, hu, hl, hs⟩ := family j hj
    exact (smooth (D j) ((le_max_left ..).trans ((le_max_right ..).trans (hstr j hj)))
      ho hl hu hs
      (by rw [hm.2.2.1, hm.2.2.2.1]; linarith [(hsc.ratio j hj).1])
      (by rw [hm.2.2.1, hm.2.2.2.1]; exact (hsc.ratio j hj).2) X j (hpatch j hj)).1
  refine ⟨hsmooth, ?_, ?_⟩
  · intro j hj
    obtain ⟨hm, ho, hu, hl, hs⟩ := family j hj
    have h := major (D j) ((le_max_left ..).trans (hstr j hj)) ho hu
      (local_mono hl (le_max_left _ _)) hs
      (by rw [hm.2.2.1, hm.2.2.2.1]; exact (hsc.ratio j hj).1)
      (by rw [hm.2.2.1, hm.2.2.2.1]; exact (hsc.ratio j hj).2) X j (hpatch j hj)
    rw [hl.1] at h
    exact h
  · intro j hj
    obtain ⟨_, ho, hu, hl, hs⟩ := family j hj
    have hcv V : (liftGaussianCov (Real.log (D j).strength) (D j).upper
        ((D j).chart.precision V)).PosDef := by
      rw [hu]
      exact (LiftGaussian.proof c C hc hC _ _ (hs V)).1
    have hequiv := equiv (D j)
      ((le_max_right ..).trans ((le_max_right ..).trans (hstr j hj)))
      ho hl hcv X j (hpatch j hj)
    exact LiftOffsetZeros.proof n hn K.grid A b β J X hcomp hsteps j (hj.trans hmJ)
      ((D j).kernel X j) (hsmooth j hj) (fun q V => (hequiv q V).1)
      (fun q V => (hequiv q V).2)

end SigmaModel.LiftProductError
