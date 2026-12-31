module

public import SigmaModel.Proofs.Step.Long.Envelope
public import SigmaModel.Proofs.Step.Long.Integrated
public import SigmaModel.Proofs.Step.Long.Integral
public import SigmaModel.Proofs.Step.Long.PathInputs
public import SigmaModel.Proofs.Step.Long.RowMoment
public import SigmaModel.Proofs.Step.Long.Inputs
public import SigmaModel.Proofs.Step.Long.Scale
public import SigmaModel.Proofs.Step.OrbitDomination.Proof
public import SigmaModel.Proofs.Exp.TransferBound.Windows
public import SigmaModel.Proofs.Exp.TransferSmooth.Positive
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.LargeStep.Scales

/-! MovedLong (L1871–L1883, with L1818–L1823).
The prediction row is bounded in the old anchored rotation units. The
exceptional noise envelope loses powers of the window and strength, which
are absorbed at the large-step threshold. -/

public section

namespace SigmaModel

open MeasureTheory MovedLongAux
open scoped Matrix

/-- The long moved-term estimate using the open prediction and scale inputs. -/
private theorem movedLongCore (hPred : Prediction.Stmt) (hFar : FarPrediction.Stmt)
    (hMargins : Margins.Stmt) (hLarge : LargeStep.Stmt) : MovedLong.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨aP, BP, Lp, haP, hBP, hpred⟩ := hPred Cl.A Cl.F
  obtain ⟨C64, hC64, hm64⟩ := predictor_moment_uniform haP 64
  let B := C64 * BP
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨P, hP, hpaths⟩ := parent_prediction_paths n B hB
  obtain ⟨Cg, Cb, hCg, hCb, henv⟩ := integrand_envelopes n P hP
  obtain ⟨Cd, hCd, hsize⟩ := sizes n
  obtain ⟨F, hF, hint⟩ := integrated_envelopes n Cb Cd (zero_le_one.trans hCb) hCd
  obtain ⟨Cgeom, hCgeom, hgeom⟩ := region_diameter
  let D₀ := Cgeom + 1
  have hD₀ : 1 ≤ D₀ := by dsimp [D₀]; linarith
  let C₁ := 9 * (Cg + 1)
  refine ⟨C₁, 2039234, by dsimp [C₁]; linarith, ?_⟩
  have hn' : 2 ≤ n := by omega
  have hCov := DensityTransferBound.covariance_scales_uniform PrecisionAt.proof hLarge n Cl hn hCl
  have hsteps := ForDiskSteps.and hn' (retain hn' (hFar n Cl hn hCl))
    (ForDiskSteps.and hn' (retain hn' (hMargins n Cl hn hCl))
      (retain hn' hCov) retain_mono retain_mono)
    retain_mono (IsMonotoneForDiskSteps.and retain_mono retain_mono)
  obtain ⟨m, L₀, P₀, hsteps⟩ := hsteps
  let s := m + 20000
  obtain ⟨P₁, hlarge⟩ := hLarge n s Cl hn
  refine ⟨m, max 2 (max L₀ Lp), max P₀ P₁, ?_⟩
  intro L hL σ a
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLp : Lp ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨W₀, hW₀, hsteps⟩ := hsteps L hL₀ σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hsteps⟩ := hsteps W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hsteps⟩ := hsteps Kc hKc
  let J := max (F K) (max (5 * (L : ℝ)) (max (4 * D₀ ^ 8) (4 * K * D₀ ^ 56)))
  have hJ : 1 ≤ J := (hF K).trans (le_max_left _ _)
  refine ⟨K, hK, fun Pc hPc => ?_⟩
  obtain ⟨H₀, hsteps⟩ := hsteps Pc ((le_max_left _ _).trans hPc)
  obtain ⟨H₁, hlarge⟩ := hlarge Pc ((le_max_right _ _).trans hPc) L hL₂ J hJ
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hData 𝕜 _ G G' _ _ X r δ κ hX hReg => ?_⟩
  subst X₀
  have hLargeX := hlarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X.toStepData hData
  obtain ⟨⟨mF, hmF, KF, hKF, hKFK, hfar⟩, ⟨mM, hmM, KM, hKM, hKMK, hmargin⟩,
    ⟨mC, hmC, KC, hKC, hKCK, hnormal, heps, hu, huu', hu'u, hp, hscale, hu'₀, _, hcap, hcov⟩⟩ :=
    hsteps H ((le_max_left _ _).trans hH) k hk X.toStepData hData 𝕜 G G' X r δ κ rfl hReg
  obtain ⟨ε, κform, Ccov, hS, hO, _⟩ := hData.kernels
  have hg := hO.grid
  have hco := hReg.coarse
  have hside : Lp ≤ X.g.side := by rcases hData.side with h | h <;> omega
  have hsideNat : X.g.side ≤ 5 * L := by rcases hData.side with h | h <;> omega
  have hside' : (X.g.side : ℝ) ≤ 5 * L := by exact_mod_cast hsideNat
  have hMside : (X.g.side : ℝ) ≤ X.M :=
    hside'.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hLargeX.range.1)
  have hMside' : X.g.side ≤ X.M := by exact_mod_cast hMside
  have hM : 1 ≤ X.M := (Nat.succ_le_iff.mpr hg.lawful.side_pos).trans hMside'
  have hbig := hnormal.big
  have hM' : (X.M : ℝ) ≤ X.big := by unfold StepData.big; linarith
  have hKc' : 1 ≤ X.Kc := hData.scaleK.symm ▸ hK₀.trans hKc
  have hKc₀ : 0 < X.Kc := zero_lt_one.trans_le hKc'
  have heps' : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnormal.strength)
  have hu' : X.u ≤ 1 / 4 := by linarith
  have hscale' : X.eps * X.p ≤ 2 * X.u := hLargeX.window.1
  have hinv : (X.u ^ 2 / 4)⁻¹ ≤ 16 * X.b := by
    have h := (Tools.strength_window_sq hLargeX).1
    have hp' : 1 ≤ X.p ^ 2 := one_le_pow₀ hp
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [h, hp']
  let ρ := KF * X.big ^ mF * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / KF))
  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    positivity [show 0 ≤ KF from zero_le_one.trans hKF,
      show 0 ≤ X.big from zero_le_one.trans hbig]
  let D := D₀ * X.big
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hD₀ hbig
  have hD8 : X.u' * D ^ 8 ≤ 1 := by
    have hsmall := Tools.big_pow_mul_u (zero_le_one.trans hJ)
      (by dsimp [s]; omega : 8 + 1 ≤ s) hLargeX
    have hJ8 : 4 * D₀ ^ 8 ≤ J :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    dsimp only [D]
    rw [mul_pow]
    nlinarith only [hsmall, hu'u,
      mul_le_mul_of_nonneg_right hJ8 (show 0 ≤ X.big ^ 8 * X.u by positivity),
      mul_le_mul_of_nonneg_right hu'u (show 0 ≤ D₀ ^ 8 * X.big ^ 8 by positivity)]
  have hD56 : ρ * D ^ 56 ≤ X.u :=
    scaled_error hLargeX hmF (by dsimp [s]; omega) hKF hKFK hD₀
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hu'
  have hPredVal := hpred X.g hg hside κform Ccov hO.form hO.cov
  have hrow (y : G) :
      Summable (fun Y => Real.exp (aP * (X.g.centreDist (X.T.lift y) Y / X.g.side)) *
        |X.O.pred (X.T.lift y) Y|) ∧
      (∑' Y, Real.exp (aP * (X.g.centreDist (X.T.lift y) Y / X.g.side)) *
        |X.O.pred (X.T.lift y) Y|) ≤ BP := by
    have h := (hPredVal.1 [] (by simp)).1 (X.T.lift y)
    simpa only [hO.step.2.1, latticeDiff, List.length_nil, pow_zero, div_one, Real.norm_eq_abs]
      using h
  have hsum (y : G) (j : ℕ) : Summable fun Y => |X.ker.pred y Y| *
      (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ)) ^ j := by
    obtain ⟨C, _, h⟩ := predictor_moment_uniform haP j
    exact (h hg.lawful y _ rfl (hrow y).1 (hrow y).2).1
  have hmoment (y : G) (j : ℕ) (hj : j ≤ 64) :
      (∑' Y, |X.ker.pred y Y| *
        (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ)) ^ j) ≤ B := by
    have h := (hm64 (T := X.T) (T' := X.T') hg.lawful y
      (X.T.blockOf X.g X.T' y) rfl (hrow y).1 (hrow y).2).2
    exact ((hsum y j).tsum_le_tsum (fun Y => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hj)
      (abs_nonneg _)) (hsum y 64)).trans h
  intro x Q E f N hf
  have hx : x ∈ Q := hf.supp.2.1 hf.supp.1
  let Hload := 1 + (X.T.load X.M Q : ℝ)
  have hHload : 1 ≤ Hload := by dsimp [Hload]; linarith [Nat.cast_nonneg (α := ℝ) (X.T.load X.M Q)]
  have hsizeX := hsize X x Q E hg.lawful hco hM hMside' hbig hM' hx hf.supp.2.1
  have hN : 0 ≤ N := by
    let e : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    exact (norm_nonneg _).trans (Tools.jetLe_value hf.bound.2 hu (fun _ => e)
      (by intro e _; simp [Periods.diff, hu]))
  let C := (Cg + 1) * Hload ^ 2039234 * N
  have h := smoothLe_of_integral_bounds X x Q E f C (r := r) (fun V hV m A => by
    apply integral_derivatives X x Q E f V m A
    exact OrbitDomination.moved_domination X x Q hg hco hu (mul_pos hKc₀ hu)
      hcap E f N hf V m A) ?_
  · have hC : ((r + 1 : ℕ) : ℝ) * C ≤ C₁ * Hload ^ 2039234 * N := by
      have hr : (r + 1 : ℕ) ≤ 9 := by have := hReg.order; omega
      dsimp only [C, C₁]
      calc
        _ ≤ 9 * ((Cg + 1) * Hload ^ 2039234 * N) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
        _ = _ := by
          generalize Hload ^ 2039234 = T
          ac_rfl
    exact ⟨h.1, h.2.1, Tools.jetLe_mono h.2.2 hC⟩
  · intro V hV j hj A hA
    let U := fun z => rotateSpins A z V
    have hU₀ : U 0 = V := ExpLogTuples.rotate_zero A V
    obtain ⟨Crot, hCrot, hrot⟩ := FarPrediction.rotated_spin_bound n 8
    have hU (y : G') : ContDiff ℝ 8 (fun z => (U z y : Amb n)) := (hrot A V y).1
    have hmargin' := margin_on_region X x Q V K KM hg.lawful hco hMside hKM hKMK
      (zero_le_one.trans hp) hV hmargin
    have hτ : 0 ≤ X.p / (K * (n + 1 : ℕ)) :=
      div_nonneg (zero_le_one.trans hp) (by positivity)
    have hPath (y : OrbitDomination.angleSites X x Q) :=
      hpaths X x y Q V j A D Hload ρ hg.lawful hco hu huu' hu'u hD hHload hρ
        (hj.trans hReg.order) ?_ hD8 hD56 (hsum y) (hmoment y) ?_ hA
    · have hmu (y : OrbitDomination.angleSites X x Q) :
          ‖X.mu (meanState X x Q V) y‖ < 1 := by
        have hY := (Finset.mem_filter.mp y.property).2
        have hy : (y : G) ∈ X.sites {X.T.blockOf X.g X.T' y} :=
          (Tools.step_mem_sites_iff X hg.lawful hco _ _).mpr (Finset.mem_singleton_self _)
        exact mean_small_of_margin X x Q V y hu hKc₀ hcap
          ((hmargin' 0 (by simpa using hτ) _ hY).2 y hy)
      have henv' := henv X x Q E f N U 0 K hg hco hM hMside' hbig hM'
        hu hu' hKc' hcap heps heps' hscale' hp hnormal.strength hinv hK hReg.order hf hU
        (fun y => ⟨by simpa only [hU₀] using hmu y, (hPath y).1, (hPath y).2⟩)
        (by simpa only [hU₀] using hmargin')
      let I := X.free (X.regionOf x Q) ∅ × Fin n
      let cov : Matrix I I ℝ := Matrix.kronecker (X.matC (X.regionOf x Q) ∅) 1
      have hcovX := hcov (X.regionOf x Q) ∅
      have hmat := TransferSmooth.matC_posDef X (X.regionOf x Q) ∅
        (inv_pos.mpr (zero_lt_one.trans_le hKC)) hcovX.2
      have hCovPos : cov.PosSemidef := hmat.posSemidef.kronecker Matrix.PosSemidef.one
      have hdiag (i : I) : cov i i ≤ K := by
        change X.covK (X.regionOf x Q) ∅ i.1 i.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 i.2 ≤ K
        rw [Matrix.one_apply_eq, mul_one]
        exact (le_abs_self _).trans ((hcovX.1 _ _).trans hKCK)
      have hdiff := integral_derivatives X x Q E f V j A (r := r)
        (OrbitDomination.moved_domination X x Q (r := r) hg hco hu (mul_pos hKc₀ hu) hcap
          E f N hf V j A)
      have hI := ((hdiff.2.2 j hj).1).norm
      change (∫ Z, ‖iteratedFDeriv ℝ j
        (fun t => X.movedIntegrand x Q E f (U t) Z) 0‖ ∂Bg.gaussianCoords 0 cov) ≤ C
      exact hint cov K X.toStepData Hload N Cg J s hK (le_max_left _ _)
        (by dsimp [s]; omega) hLargeX hHload hN (zero_le_one.trans hCg) hCovPos hdiag
        hsizeX.2 _ hI (fun Z => (henv' Z j hj).1) (fun Z hZ => (henv' Z j hj).2 hZ)
    · have h := hgeom X x Q hg.lawful hco hM hx _ (angle_parent X x Q hg.lawful hco y)
      dsimp [D, D₀]
      have h₁ := mul_le_mul_of_nonneg_right hM' (zero_le_one.trans hCgeom)
      nlinarith only [h, mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ Hload from zero_le_one.trans hHload),
        one_le_mul_of_one_le_of_one_le hbig hHload]
    · let Y := X.T.blockOf X.g X.T' y
      have hwin := angle_window X x Q hg.lawful hco hMside y
      have hgood := angle_good X x Q V hg.lawful hco hMside y hV
      have hy : (y : G) ∈ X.sites {Y} :=
        (Tools.step_mem_sites_iff X hg.lawful hco _ _).mpr (Finset.mem_singleton_self _)
      have hY :=
        (hfar (meanState X x Q V) Y hwin hgood (OrbitDomination.near_empty X _ _) y hy).2
      simp only [predicted_meanState_change] at hY
      simpa only [meanState, Y, ρ] using hY

/-- The remaining open input is the common large-scale inequalities. -/
theorem MovedLong.proof_of (hScales : LargeScales.Stmt) : MovedLong.Stmt := by
  have hLarge := LargeStep.proof_of hScales
  have hFar := FarPrediction.proof_of Prediction.proof hLarge
  have hCentre := CentreChords.proof_of Prediction.proof hFar hLarge
  exact movedLongCore Prediction.proof hFar (Margins.proof_of hScales hCentre) hLarge

end SigmaModel

