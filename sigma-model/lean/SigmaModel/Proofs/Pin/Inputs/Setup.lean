module

public import SigmaModel.Proofs.Pin.Inputs.Fibre
public import SigmaModel.Statements.Pin.Assembly
public import SigmaModel.Proofs.Lift.ProductError.Control
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Gluing.PredictionFold

/-! Common smoothness, range and copying thresholds, L4578 and L4699. -/

public section

namespace SigmaModel.PinInputs

open LiftProductError
open scoped Matrix

variable {n L J : ℕ} [NeZero L]

structure KernelData (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (φ : ℝ → ℝ) (ρ H₀ : ℝ) : Prop extends SmoothData (X := X) R k where
  grid_eq : R.grid = fun _ => ordinaryGrid φ L
  match_grid : ∀ i < k.val, (R.lift i).grid = R.grid i
  match_strength : ∀ i < k.val, (R.lift i).strength = R.strength i
  range : ∀ i < k.val, ∀ x Y,
    Real.log (R.lift i).strength ^ 18 < X.liftParentDist (R.lift i).grid i x.1 Y.1 →
      ∀ q V, (R.lift i).kernel X i q V x Y = 0
  log_large : ∀ i < k.val, (L : ℝ) ≤ Real.log (R.lift i).strength
  pred_range : ∀ i < k.val, ∀ x Y,
    Real.log (R.lift i).strength ^ 6 < X.liftParentDist (R.lift i).grid i x Y →
      foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred (R.lift i).grid (R.lift i).covariance (Real.log (R.lift i).strength))
        x Y = 0
  major : ∀ i < k.val, LiftStepMajorized X (ordinaryGrid φ L) i ((R.lift i).kernel X i) ρ H₀

theorem kernel_data (hPatch : PinPatchTensor.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) :
    ∃ Lu : ℕ, ∀ L [NeZero L], 2 ≤ L → Lu ≤ L →
      ∀ (K : StepRules) (C_L : ℝ) (σ : ℕ → ℕ → ℝ) (d : ℕ → ℕ) (c C : ℝ),
      LocRegularRules K φ L A C_L σ → (∀ p ∈ polyOrders, 0 < σ p.1 p.2) →
      0 < c → c ≤ C →
      ∃ ρ H₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < H₀ ∧
      ∀ Jorder J' (Cjet : ℕ → ℝ), ∃ u : ℝ,
      ∀ (X : TorusChain) (J m : ℕ) (b B : ℕ → ℝ) (β T transport : ℝ)
        (κ : ℕ → Lattice → ℝ) (Cfree : ℕ → Lattice → Lattice → ℝ)
        (D : ℕ → LiftStepData n L),
        0 < transport → u ≤ T → m < J → X.IsCompatible K.grid J →
        (∀ j < J, (K.grid j).IsRegular A ∧ 0 < b j) →
        ScaleBounds X b B J m T →
        LiftProductFamily D K φ A F σ C_L d c C Jorder m Cjet b κ Cfree →
        ∀ k : Fin (J+1), k.val ≤ m →
          KernelData ⟨K.grid,b,β,D,J',transport⟩ X k φ ρ H₀ := by
  obtain ⟨Lu,control⟩ := controls LiftGradient.proof LiftOneSmooth.proof n hn φ A F
  refine ⟨Lu, ?_⟩
  intro L _ hL hLu K CL σ d c C hRules hσ hc hC
  obtain ⟨ρ,H₀,hρ,hρ',hH₀,control⟩ := control L hL hLu K CL σ d c C hRules hσ hc hC
  refine ⟨ρ,H₀,hρ,hρ',hH₀,?_⟩
  intro Jorder J' Cjet
  obtain ⟨bu,control⟩ := control Jorder Cjet
  obtain ⟨bp,hbp,patch⟩ := hPatch n L hn hL φ A F σ (max CL 1) d c C
    (zero_lt_one.trans_le (le_max_right _ _)) hc hC Jorder J' Cjet
  obtain ⟨br,hbr,range⟩ := LiftOneRange.proof n hn L hL φ A F σ CL d Cjet Jorder
  let u := max bu (max bp (max br (Real.exp L)))
  refine ⟨u,?_⟩
  intro X J m b B β T transport κ Cfree D htr hU hmJ hcomp hsteps hsc family k hk
  have hctrl := control X J m b B β T κ Cfree D
    ((le_max_left _ _).trans hU) hmJ hcomp hsteps hsc family
  have hpatch (j : ℕ) (hj : j < m) : LiftPatchPeriod (D j) X j := by
    have hh := (family j hj).1
    refine ⟨by rw [LiftStepData.grid, hh.1, hh.2.1]; exact hcomp j (hj.trans hmJ), ?_⟩
    rw [hh.2.2.1]
    exact hsc.period j hj.le
  have hstr (j : ℕ) (hj : j < m) : u ≤ (D j).strength := by
    rw [(family j hj).1.2.2.1]
    exact hU.trans (hsc.strength j hj.le)
  have hp (j : ℕ) (hj : j < m) : PinPatchCoefficients (D j) J' X j := by
    obtain ⟨hm,ho,hu,hl,hs⟩ := family j hj
    exact patch (D j) ((le_max_left ..).trans ((le_max_right ..).trans (hstr j hj)))
      ho hu (hl.mono_poly (le_max_left _ _)) hs X j (hpatch j hj)
      (by rw [hm.2.2.1, hm.2.2.2.1]; exact (hsc.ratio j hj).1)
      (by rw [hm.2.2.1, hm.2.2.2.1]; exact (hsc.ratio j hj).2)
  have hlog (j : ℕ) (hj : j < m) : (L : ℝ) ≤ Real.log (D j).strength := by
    apply (Real.le_log_iff_exp_le (by
      exact (Real.exp_pos 1).trans_le (hbp.le.trans
        ((le_max_left ..).trans ((le_max_right ..).trans (hstr j hj)))))).mpr
    exact (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (hstr j hj)))
  refine ⟨⟨hn,hcomp,⟨A,hsteps⟩,htr, ?_, ?_, ?_⟩,hRules.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hbp).trans_le
        ((le_max_left ..).trans ((le_max_right ..).trans (hstr i (hi.trans_le hk))))
  · exact fun i hi => hctrl.smooth i (hi.trans_le hk)
  · exact fun i hi => hp i (hi.trans_le hk)
  · intro i hi
    have hm := (family i (hi.trans_le hk)).1
    simp only [LiftStepData.grid, hm.1, hm.2.1]
  · intro i hi
    exact (family i (hi.trans_le hk)).1.2.2.1
  · intro i hi x Y hx q V
    have hi' := hi.trans_le hk
    obtain ⟨hm,ho,hu,hl,hs⟩ := family i hi'
    have hcv V : (liftGaussianCov (Real.log (D i).strength) (D i).upper
        ((D i).chart.precision V)).PosDef := by
      rw [hu]
      exact (LiftGaussian.proof c C hc hC _ _ (hs V)).1
    exact (range (D i) ((le_max_left ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (hstr i hi')))) ho hl hcv X i (hpatch i hi') x Y).1 hx q V
  · exact fun i hi => hlog i (hi.trans_le hk)
  · intro i hi x Y hfar
    have hi' := hi.trans_le hk
    have hg := (family i hi').2.2.2.1.1
    have hg' : (D i).grid.IsLawful := by
      rw [hg]
      exact ordinaryGrid_isLawful φ (by omega)
    apply LiftGluingProof.truncated_fold_zero X _ i hg' _ _ _ x Y hfar
    rw [hg]
    change (L : ℝ) ≤ Real.log (D i).strength ^ 6
    have hl := hlog i hi'
    have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
    exact hl.trans (le_self_pow₀ (by linarith) (by decide))
  · exact fun i hi => hctrl.major i (hi.trans_le hk)

end SigmaModel.PinInputs
