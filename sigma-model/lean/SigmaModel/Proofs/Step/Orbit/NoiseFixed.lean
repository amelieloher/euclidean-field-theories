module

public import SigmaModel.Proofs.Step.Orbit.HighGeometry
public import SigmaModel.Proofs.Step.Orbit.FarAngle
public import SigmaModel.Proofs.Step.Orbit.RelativeFields
public import SigmaModel.Proofs.Step.Orbit.NoiseKeyBudget
public import SigmaModel.Proofs.Step.Orbit.NoiseIntegral
public import SigmaModel.Proofs.Step.Orbit.NoiseDimension
public import SigmaModel.Defs.Step.OrbitAtZero
public import SigmaModel.Proofs.Step.Orbit.HighScale
public import SigmaModel.Proofs.Step.Orbit.HighIntegral
public import SigmaModel.Proofs.Step.Orbit.InteriorRegion
public import SigmaModel.Proofs.Step.Orbit.TurnLoad
public import SigmaModel.Proofs.Step.Long.Envelope
public import SigmaModel.Proofs.Step.Long.PathInputs
public import SigmaModel.Proofs.Step.Long.RowMoment
public import SigmaModel.Proofs.Step.Long.Inputs
public import SigmaModel.Proofs.Exp.TransferBound.Windows
public import SigmaModel.Proofs.Exp.TransferSmooth.Positive
public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Exp.LargeStep.Scales

/-! Uniform Gaussian removal for a short orbit at either admitted differentiability
order (L1842–L1857). -/

public section

namespace SigmaModel.Orbit

open MeasureTheory MovedLongAux OrbitSupport OrbitDomination ObsLoads
open scoped Matrix

theorem noise_fixed (r₀ : ℕ) (hr₀ : r₀ ≤ 8) (hr₄ : 4 ≤ r₀) (hFar : FarPrediction.Stmt)
    (hMargins : Margins.Stmt) (hLarge : LargeStep.Stmt) :
    ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
      ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
        r = r₀ → ∀ j ≤ r, j ≤ 3 →
          Periods.plane.SmoothLe j X₀.u' (X₀.g.index x)
            (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)))
            (fun V => let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
              X.movedOrbit x Q E f V - X.orbitAtZero x Q E f V)
            (C / (X₀.g.side : ℝ) ^ 4 * N) := by
  classical
  intro n Cl hn hCl
  obtain ⟨aP, BP, Lp, haP, hBP, hpred⟩ := Prediction.proof Cl.A Cl.F
  obtain ⟨C64, hC64, hm64⟩ := predictor_moment_uniform haP 64
  let B := C64 * BP
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Caxis, Cclose, Crel, hCa, hCc, hCr, hfields⟩ :=
    short_relative_fields n r₀ hr₀ aP BP B haP hBP hB
  obtain ⟨δs, C, Ks, hδs, hC, hKs, hnoise⟩ := noise_key_budget n r₀ hr₄ hr₀
  obtain ⟨Cm, hCm, hmom⟩ := gaussian_sup_moment 1
  obtain ⟨Cdim, hCdim, hdimension⟩ := noise_dimension n
  obtain ⟨P, hP, hpaths⟩ := parent_prediction_paths n B hB
  obtain ⟨Cg, Cb, hCg, hCb, henv⟩ := integrand_envelopes n P hP
  obtain ⟨Cd, hCd, hsize⟩ := sizes n
  obtain ⟨Cgeom, hCgeom, hgeom⟩ := LoadSize.proof
  let Lbase := max 2 (max Lp (max ⌈Caxis⌉₊ ⌈(8 * (20 + 4 * Cgeom)) ^ 2⌉₊))
  refine ⟨32 * (2 * C + 1), by positivity, ?_⟩
  have hn' : 2 ≤ n := by omega
  have hCov := DensityTransferBound.covariance_scales_uniform PrecisionAt.proof hLarge n Cl hn hCl
  have hsteps := ForDiskSteps.and hn' (retain hn' (hFar n Cl hn hCl))
    (ForDiskSteps.and hn' (retain hn' (hMargins n Cl hn hCl))
      (retain hn' hCov) retain_mono retain_mono)
    retain_mono (IsMonotoneForDiskSteps.and retain_mono retain_mono)
  obtain ⟨m, L₀, P₀, hsteps⟩ := hsteps
  let s := m + 20000
  obtain ⟨P₁, hlarge⟩ := hLarge n s Cl hn
  refine ⟨m, max Lbase L₀, max P₀ P₁, ?_⟩
  intro L hL σ a
  have hLb : Lbase ≤ L := (le_max_left _ _).trans hL
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hLb
  have hLp : Lp ≤ L := ((le_max_left _ _).trans (le_max_right 2 _)).trans hLb
  have hLCa : Caxis ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hLb)))
  have hLgeom : (8 * (20 + 4 * Cgeom)) ^ 2 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hLb)))
  obtain ⟨W₀, hW₀, hsteps⟩ := hsteps L ((le_max_right _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hsteps⟩ := hsteps W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, hsteps⟩ := hsteps Kc hKc
  let Le : ℝ := 5 * L
  let Hmax := 1 + Le
  let a₀ := min (Caxis / Le) Le⁻¹
  have hLe : 1 ≤ Le := by dsimp [Le]; exact_mod_cast (by omega : 1 ≤ 5 * L)
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀' : a₀ ≤ Le⁻¹ := min_le_right _ _
  have ha₁ : a₀ ≤ 1 := ha₀'.trans (inv_le_one_of_one_le₀ hLe)
  obtain ⟨Js, hJs, hscales⟩ := high_scale_budget m r₀ K Cclose Crel Kc Ks δs a₀
    (1 + Cgeom * Le) hK hCc hCr (hK₀.trans hKc) hKs hδs ha₀ ha₁
  obtain ⟨Jt, hJt, htail⟩ := small_exception_integral n 96 192 4 3528
    (2 * Cb * Hmax ^ 2032176) (Cd * Hmax ^ 2) K (Le⁻¹ ^ 4)
    (by positivity) (one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ (by
      dsimp [Hmax]; linarith only [hLe]))) hK (by positivity)
  let Dm := Cm * (Cdim * Hmax ^ 2) * (1 + √K)
  have hDm : 0 ≤ Dm := by dsimp [Dm]; positivity
  obtain ⟨Jm, hJm, hscaleM⟩ := Tools.eventually_cutoff_small 4
    (2 * (n + 1 : ℕ) * Dm * Le ^ 4) (by positivity)
  let J := Js + Jt + Jm + Le + 15
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [hJs, hJt, hJm, hLe]
  refine ⟨K, hK, fun Pc hPc => ?_⟩
  obtain ⟨H₀, hsteps⟩ := hsteps Pc ((le_max_left _ _).trans hPc)
  obtain ⟨H₁, hlarge⟩ := hlarge Pc ((le_max_right _ _).trans hPc) L hL₂ J hJ
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hData hu 𝕜 _ r hr x Q E f N hf hload _ hrEq => ?_⟩
  subst r
  let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
  have hLargeX := hlarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hData
  have hside : L ≤ X₀.g.side := by rcases hData.side with h | h <;> omega
  have hside' : (X₀.g.side : ℝ) ≤ Le := by
    dsimp [Le]
    rcases hData.side with h | h <;> rw [h] <;> push_cast <;>
      linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hMside : (X₀.g.side : ℝ) ≤ X₀.M := hside'.trans
    ((by dsimp [J]; linarith only [hJs, hJt, hJm] : Le ≤ J).trans hLargeX.range.1)
  have hMside' : X₀.g.side ≤ X₀.M := by exact_mod_cast hMside
  obtain ⟨ε, κform, Ccov, hS, hO, _⟩ := hData.kernels
  have hg := hO.grid
  have hM : 1 ≤ X₀.M := hg.lawful.side_pos.trans_le hMside'
  have hReg := onPlane_zero_regular (𝕜 := 𝕜) (n := n) X₀ hr₀ hM K true
  have hco := hReg.coarse
  obtain ⟨⟨mF, hmF, KF, hKF, hKFK, hfar⟩, ⟨mM, hmM, KM, hKM, hKMK, hmargin⟩,
    ⟨mC, hmC, KC, hKC, hKCK, hnormal, heps, _, huu', hu'u, hp, hscale, hu'₀, _, hcap, hcov⟩⟩ :=
    hsteps H ((le_max_left _ _).trans hH) k hk X₀ hData 𝕜 Lattice Lattice X r₀ 0 0 rfl hReg
  have hbig := hnormal.big
  have hp₀ : 1 ≤ X₀.p := hp
  have hM' : (X₀.M : ℝ) ≤ X₀.big := by unfold StepData.big; linarith only [hp₀]
  have hM'' : (X₀.M' : ℝ) ≤ X₀.big :=
    (by exact_mod_cast hLargeX.ratioM.1 : (X₀.M' : ℝ) ≤ X₀.M).trans hM'
  have hKc' : 1 ≤ X.Kc := hData.scaleK.symm ▸ hK₀.trans hKc
  have hKc₀ : 0 < X.Kc := zero_lt_one.trans_le hKc'
  have heps' : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnormal.strength)
  have hu' : X.u ≤ 1 / 4 := by linarith only [huu', hu'₀]
  have hinv : (X.u ^ 2 / 4)⁻¹ ≤ 16 * X.b := by
    have h := (Tools.strength_window_sq hLargeX).1
    change X.p ^ 2 / 4 ≤ X.b * X.u ^ 2 at h
    have hp' : 1 ≤ X.p ^ 2 := one_le_pow₀ hp
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [h, hp']
  let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
  let d := 3 * X.big
  let aa := Caxis / X₀.g.side
  let S := (Cclose + X.Kc) * X.big ^ 8 * X.u
  have haa : a₀ ≤ aa := (min_le_left _ _).trans (div_le_div_of_nonneg_left hCa.le
    (by exact_mod_cast hg.lawful.side_pos) hside')
  have haa' : a₀ ^ r₀ ≤ aa ^ r₀ := pow_le_pow_left₀ ha₀.le haa _
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  obtain ⟨hd8, hρd, hS, hsmall, hrel, hfine⟩ := hscales J
    (by dsimp [J]; linarith only [hJt, hJm, hLe])
    X₀ s (by dsimp [s]; omega) hLargeX hData.scaleK
  rw [← hData.scaleK] at hS hsmall
  have hsmall' : Ks * S ^ 2 / X₀.u ≤ Le⁻¹ ^ 4 := by
    apply (div_le_iff₀ hu).mpr
    have hh := (pow_le_pow_of_le_one ha₀.le ha₁ hr₄).trans
      (pow_le_pow_left₀ ha₀.le ha₀' 4)
    change Ks * S ^ 2 ≤ Le⁻¹ ^ 4 * X₀.u
    change Ks * S ^ 2 ≤ X₀.u * a₀ ^ r₀ / 4 at hsmall
    calc
      _ ≤ X₀.u * a₀ ^ r₀ / 4 := hsmall
      _ ≤ X₀.u * Le⁻¹ ^ 4 / 4 := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ X₀.u * Le⁻¹ ^ 4 by positivity]
  have hrel' : Crel * d ^ 64 * (X₀.u' ^ 2 + ρ) ≤ X₀.u * aa ^ r₀ / 8 :=
    hrel.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haa' hu.le)
      (by norm_num))
  have hd : 1 ≤ d := by dsimp [d]; linarith only [hbig]
  have hmomentScale := (hscaleM J (by dsimp [J]; linarith only [hJs, hJt, hLe]) X₀
    (Tools.isLarge_mono hLargeX (by dsimp [s]; omega : 5 ≤ s) hJ le_rfl)).2.2.1
  have hρ56 : ρ * d ^ 56 ≤ X.u :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by omega)) hρ).trans hρd
  have hPredVal := hpred X₀.g hg (hLp.trans hside) κform Ccov hO.form hO.cov
  have hrow (ds : List (Fin 2)) (hds : ds.length ≤ 3) (y : Lattice) : _ :=
    (hPredVal.1 ds hds).1 y
  have hrowfin (ds : List (Fin 2)) (hds : ds.length ≤ 3) (y : Lattice) (T : Finset Lattice) :
      ∑ Y ∈ T, Real.exp (aP * (X₀.g.centreDist y Y / X₀.g.side)) *
        |latticeDiff ds (fun y => X₀.O.pred y Y) y| ≤ BP / (X₀.g.side : ℝ) ^ ds.length := by
    simpa only [hO.step.2.1, Real.norm_eq_abs] using
      ((hrow ds hds y).1.sum_le_tsum T (fun Y _ => by positivity)).trans (hrow ds hds y).2
  have hrow0 (y : Lattice) :
      Summable (fun Y => Real.exp (aP * (X₀.g.centreDist y Y / X₀.g.side)) *
        |X₀.O.pred y Y|) ∧
      (∑' Y, Real.exp (aP * (X₀.g.centreDist y Y / X₀.g.side)) * |X₀.O.pred y Y|) ≤ BP := by
    simpa only [hO.step.2.1, latticeDiff, List.length_nil, pow_zero, div_one, Real.norm_eq_abs]
      using hrow [] (by simp) y
  have hker : X.ker.pred = X₀.O.pred := by simp [X, StepOn.ker, StepData.cutO,
    StepData.onPlane, StepData.onTorus, StepOps.fold_plane, StepOps.cut]
  have hsum (y : Lattice) (j : ℕ) : Summable fun Y => |X.ker.pred y Y| *
      (1 + (Periods.plane.graphDist Y (X₀.g.index y) : ℝ)) ^ j := by
    obtain ⟨C', _, h⟩ := predictor_moment_uniform haP j
    exact (h (T := Periods.plane) (T' := Periods.plane) hg.lawful y _ rfl
      (hrow0 y).1 (hrow0 y).2).1
  have hmoment (y : Lattice) (j : ℕ) (hj : j ≤ 64) :
      (∑' Y, |X.ker.pred y Y| * (1 + (Periods.plane.graphDist Y (X₀.g.index y) : ℝ)) ^ j) ≤ B := by
    have h := (hm64 (T := Periods.plane) (T' := Periods.plane) hg.lawful y _ rfl
      (hrow0 y).1 (hrow0 y).2).2
    exact ((hsum y j).tsum_le_tsum (fun Y => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hj)
      (abs_nonneg _)) (hsum y 64)).trans h
  have hx : x ∈ Q := hf.supp.2.1 hf.supp.1
  have hdiam := (hgeom Lattice Periods.plane X₀.M Q hM).2.2.2.2 x hx
  have hsideCast : (L : ℝ) ≤ X₀.g.side := by exact_mod_cast hside
  have hsideGeom := hLgeom.trans hsideCast
  have hsideCa := hLCa.trans hsideCast
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩)
      (by intro b _; simp [Periods.diff, hu]))
  obtain ⟨Crot, hCrot, hrot⟩ := FarPrediction.rotated_spin_bound n 8
  have hsmooth (V : Config Lattice n) (m : ℕ) (A : Fin m → Lattice → Skew n) :=
    noise_orbit_smooth X₀ x Q E f N V A hg hu (mul_pos hKc₀ hu) hcap hf
      (fun y => (hrot A V y).1.of_le (by exact_mod_cast hr₀))
  intro jmax hjmax hjmax₃
  refine ⟨fun V _ m A => (hsmooth V m A).of_le (by exact_mod_cast hjmax), ?_⟩
  refine ⟨fun _ => 8 * (2 * C + 1) / (X₀.g.side : ℝ) ^ 4 * N, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj : (jmax + 1 : ℕ) ≤ 4 := by omega
    calc
      _ ≤ 4 * (8 * (2 * C + 1) / (X₀.g.side : ℝ) ^ 4 * N) := by
        gcongr
        exact_mod_cast hj
      _ = _ := by ring
  intro j hj V hV A hA
  have hj₃ : j ≤ 3 := hj.trans hjmax₃
  have hjr : j ≤ r₀ := hj.trans hjmax
  let U := fun z => rotateSpins A z V
  have hU₀ : U 0 = V := ExpLogTuples.rotate_zero A V
  have hU (y : Lattice) := (hrot A V y).1
  have hsingle (γ : Bool × Bool × Bool) :
      let Qγ := Q.image (turnAt γ x)
      let Eγ := E.image (turnEdgeAt γ x)
      let fγ := fun q => f fun y => q (turnAt γ x y)
      let F := fun z => X.moved x Qγ Eγ fγ Set.univ (U z) -
        X.movedIntegrand x Qγ Eγ fγ (U z) 0
      ContDiffAt ℝ r₀ F 0 ∧
      ‖iteratedFDeriv ℝ j F 0 (fun i => Pi.single i 1)‖ ≤
        (2 * C + 1) / (X₀.g.side : ℝ) ^ 4 * N := by
    intro Qγ Eγ fγ F
    have hfγ := turn_term hf γ
    obtain ⟨hVγ, hLγ, hregion, hd'⟩ :=
      short_key_geometry (𝕜 := 𝕜) X₀ x Q V γ hg.lawful hM
        ((by dsimp [J]; linarith only [hJs, hJt, hJm, hLe] : (15 : ℝ) ≤ J).trans hLargeX.range.2)
        hLargeX.ratioM.2 hM'' hCgeom hside' hdiam hsideGeom hload hV
    let Hload := 1 + (Periods.plane.load X₀.M Qγ : ℝ)
    have hHload : 1 ≤ Hload := by
      dsimp [Hload]
      linarith only [Nat.cast_nonneg (α := ℝ) (Periods.plane.load X₀.M Qγ)]
    have hHmax : Hload ≤ Hmax := by dsimp [Hload, Hmax]; linarith only [hLγ]
    have hρle : KF * X.big ^ mF * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / KF)) ≤ ρ := by
      dsimp [ρ]
      have hexp : Real.exp (-(X.M : ℝ) / KF) ≤ Real.exp (-(X.M : ℝ) / K) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith only [hKF]) hKFK
      exact mul_le_mul (mul_le_mul hKFK (pow_le_pow_right₀ hbig hmF) (by positivity)
        (by positivity)) (add_le_add le_rfl hexp) (by positivity) (by positivity)
    have hfar' := far_angle X x Qγ V _ ρ hρle hg.lawful hco hMside hVγ hfar
    have hmarg := margin_on_region X x Qγ V K KM hg.lawful hco hMside hKM hKMK
      (zero_le_one.trans hp) hVγ hmargin
    have hτ : 0 ≤ X.p / (K * (n + 1 : ℕ)) := by positivity
    have hzero := angle_turn_margin X x Qγ V 0 hg.lawful hco
      (fun Y hY => (hmarg 0 (by simpa using hτ) Y hY).2)
    have hPath (y : angleSites X x Qγ) :=
      hpaths X x y Qγ V j A d Hload ρ hg.lawful hco hu huu' hu'u hd hHload hρ
        (hjr.trans hr₀) ((hd' y).trans (le_mul_of_one_le_right (by positivity) hHload))
        hd8 hρ56 (hsum y) (hmoment y) (hfar' y) hA
    have hmu (y : angleSites X x Qγ) : ‖X.mu (meanState X x Qγ (U 0)) y‖ < 1 := by
      rw [hU₀]
      exact mean_small_of_margin X x Qγ V y hu hKc₀ hcap (hzero y)
    have henv' := henv X x Qγ Eγ fγ N U 0 K hg hco hM hMside' hbig hM'
      hu hu' hKc' hcap heps heps' hLargeX.window.1 hp hnormal.strength hinv hK hr₀ hfγ hU
      (fun y => ⟨hmu y, (hPath y).1, (hPath y).2⟩) (by simpa only [hU₀] using hmarg)
    have hfine' (y : Lattice) (hy : y ∈ Periods.plane.sites Eγ) :
        X.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 ≤ 1 := by
      have hdy := (hgeom Lattice Periods.plane X₀.M Qγ hM).2.2.2.2 x
        (hfγ.supp.2.1 hfγ.supp.1) y (hfγ.supp.2.1 hy)
      rw [graphDist_symm] at hdy
      have h' : (Periods.plane.graphDist y x : ℝ) ≤ Cgeom * X₀.big * Le :=
        hdy.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM' hCgeom.le) hLγ
          (Nat.cast_nonneg _) (by positivity))
      have hbig₀ : 1 ≤ X₀.big := hbig
      have hbound : 1 + (Periods.plane.graphDist y x : ℝ) ≤ (1 + Cgeom * Le) * X₀.big := by
        nlinarith only [h', hbig₀]
      change X₀.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 ≤ 1
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound 8)
        hu.le).trans hfine
    let I := X.free (X.regionOf x Qγ) ∅ × Fin n
    let cov : Matrix I I ℝ := Matrix.kronecker (X.matC (X.regionOf x Qγ) ∅) 1
    have hcovX := hcov (X.regionOf x Qγ) ∅
    have hmat := TransferSmooth.matC_posDef X (X.regionOf x Qγ) ∅
      (inv_pos.mpr (zero_lt_one.trans_le hKC)) hcovX.2
    have hCovPos : cov.PosSemidef := hmat.posSemidef.kronecker Matrix.PosSemidef.one
    have hdiag (i : I) : cov i i ≤ K := by
      change X.covK (X.regionOf x Qγ) ∅ i.1 i.1 *
        (1 : Matrix (Fin n) (Fin n) ℝ) i.2 i.2 ≤ K
      rw [Matrix.one_apply_eq, mul_one]
      exact (le_abs_self _).trans ((hcovX.1 _ _).trans hKCK)
    have hsizeX := hsize X x Qγ Eγ hg.lawful hco hM hMside' hbig hM'
      (hfγ.supp.2.1 hfγ.supp.1) hfγ.supp.2.1
    have hdim : 1 + (Fintype.card I : ℝ) ≤ Cd * Hmax ^ 2 * X.big ^ 4 := by
      calc
        _ ≤ Cd * X.big ^ 4 * Hload ^ 2 := hsizeX.2
        _ ≤ Cd * X.big ^ 4 * Hmax ^ 2 := by gcongr
        _ = _ := by ring
    have hRel := hfields X₀ x Qγ Eγ fγ N ρ j A V hg hbig hM'' hu huu' hu'u hKc₀ hcap
      hρ hsideCa hd8 hρd hrel' hjr hfγ hV hA hrowfin
      (by simpa only [hker] using hsum) (by simpa only [hker] using hmoment)
      (fun y => by
        have hh := hfar' y
        change PolynomialJetAt Periods.plane (X₀.g.index y) 8 X₀.u'
          (fun U => (X.predicted (meanState X x Qγ U) y : Amb n) -
            ∑' Y, X.ker.pred y Y • (U Y : Amb n)) V ρ at hh
        rw [hker] at hh
        exact hh) hregion hfine' hzero
    have hdim' : 1 + (Fintype.card I : ℝ) ≤ Cdim * (X.M : ℝ) ^ 4 * Hmax ^ 2 := by
      have h := hdimension X x Qγ hg.lawful hco hM hMside' (hfγ.supp.2.1 hfγ.supp.1)
      change 1 + (Fintype.card I : ℝ) ≤ Cdim * (X.M : ℝ) ^ 4 * Hload ^ 2 at h
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hHload])
        hHmax _) (by positivity))
    have hMmom : (∫ Z : I → ℝ, 1 + ‖Z‖ ∂Bg.gaussianCoords 0 cov) ≤ Dm * (X.M : ℝ) ^ 4 := by
      have h := (hmom cov K hCovPos (by positivity) hdiag).2
      simp only [pow_one] at h
      calc
        _ ≤ Cm * (1 + (Fintype.card I : ℝ)) * (1 + √K) := h
        _ ≤ Cm * (Cdim * (X.M : ℝ) ^ 4 * Hmax ^ 2) * (1 + √K) := by gcongr
        _ = _ := by dsimp [Dm]; ring
    have hcoef : X.eps * (n + 1 : ℕ) / X.u * (Dm * (X.M : ℝ) ^ 4) ≤ Le⁻¹ ^ 4 := by
      refine noise_first_moment_absorb X.eps X.u X.p (n + 1 : ℕ) (Dm * (X.M : ℝ) ^ 4)
        Le hu (zero_lt_one.trans_le hp) (by positivity) (by positivity) (by positivity)
        hLargeX.window.1 ?_
      change 2 * (n + 1 : ℕ) * (Dm * (X₀.M : ℝ) ^ 4) * Le ^ 4 ≤ X₀.p
      calc
        _ = 2 * (n + 1 : ℕ) * Dm * Le ^ 4 * (X₀.M : ℝ) ^ 4 := by ring
        _ ≤ _ := hmomentScale
    have hInt := hnoise X x Qγ Eγ fγ N S aa K (Le⁻¹ ^ 4) Cb Hload Hmax
      (Dm * (X.M : ℝ) ^ 4) j A V (V (X₀.g.index x)) hg hco hu (hu'.trans (by norm_num))
      hKc₀ hcap heps (zero_le_one.trans hp) hLargeX.window.1 hK hRel.1 hS
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hLe)) _)
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hLe)) (inv_le_one_of_one_le₀ hLe)) hsmall'
      (div_nonneg hCa.le (Nat.cast_nonneg _))
      ((div_le_one (by exact_mod_cast hg.lawful.side_pos)).mpr hsideCa)
      hfγ hjr hj₃ hN (zero_le_one.trans hCb) (zero_le_one.trans hbig)
      (zero_le_one.trans hnormal.strength)
      hHload hHmax hU (fun y => by
        have hh := (hRel.2.1 y).2.2
        change ‖X.mu (meanState X x Qγ (U 0)) y‖ < 1 at hh
        rwa [hU₀] at hh)
      (fun y => ⟨(hRel.2.1 y).1, (hRel.2.1 y).2.1⟩) hRel.2.2 hmarg
      (fun Z => (henv' Z j hjr).1)
      (fun g hg henv'' => htail J (by dsimp [J]; linarith only [hJs, hJm, hLe]) X₀ s
        (by dsimp [s]; omega) (by dsimp [s]; omega) hLargeX cov hCovPos hdiag hdim N g hN hg henv'')
      hMmom hcoef
    refine ⟨hInt.1, hInt.2.trans ?_⟩
    have hi : Le⁻¹ ≤ (X₀.g.side : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hg.lawful.side_pos) hside'
    calc
      _ ≤ (2 * C + 1) * N * Le⁻¹ ^ 4 := by
        exact le_rfl
      _ ≤ (2 * C + 1) * N * (X₀.g.side : ℝ)⁻¹ ^ 4 := by gcongr
      _ = _ := by rw [inv_pow]; ring
  change ‖iteratedFDeriv ℝ j (fun z => X.movedOrbit x Q E f (U z) -
    X.orbitAtZero x Q E f (U z)) 0 (fun i => Pi.single i 1)‖ ≤ _
  rw [noise_orbit_eq_sum,
    iteratedFDeriv_sum_apply (fun γ hγ => (hsingle γ).1.of_le (by exact_mod_cast hjr))]
  let L' := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Fin j → ℝ) 𝕜)
    (fun i => Pi.single i 1)
  change ‖L' (∑ γ ∈ X.sym, _)‖ ≤ _
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _γ ∈ X.sym, (2 * C + 1) / (X₀.g.side : ℝ) ^ 4 * N :=
      Finset.sum_le_sum fun γ _ => (hsingle γ).2
    _ ≤ 8 * ((2 * C + 1) / (X₀.g.side : ℝ) ^ 4 * N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (X.sym.card_le_univ.trans_eq (by decide))
    _ = _ := by ring

end SigmaModel.Orbit
