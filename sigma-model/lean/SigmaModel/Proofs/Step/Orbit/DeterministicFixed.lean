module

public import SigmaModel.Proofs.Step.Orbit.HighGeometry
public import SigmaModel.Proofs.Step.Orbit.FarAngle
public import SigmaModel.Proofs.Step.Orbit.RelativeFields
public import SigmaModel.Proofs.Step.Orbit.DeterministicKey
public import SigmaModel.Proofs.Step.Orbit.FarRow
public import SigmaModel.Proofs.Step.Orbit.FarSeparation
public import SigmaModel.Proofs.Step.Orbit.DeterministicReadout
public import SigmaModel.Proofs.Step.Orbit.NearField
public import SigmaModel.Proofs.Step.Orbit.AlignedZero
public import SigmaModel.Proofs.Step.Orbit.IntegrandSmooth
public import SigmaModel.Proofs.Step.Orbit.PredictionComparison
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

/-! The uniform deterministic short-orbit estimate from the finite predictor arrays
and their square-averaged Hessian cancellation (L1836–L1840, L1859–L1864). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter MovedLongAux OrbitSupport OrbitDomination ObsLoads
open scoped Topology
open scoped Matrix

theorem deterministic_fixed (r₀ : ℕ) (hr₀ : r₀ ≤ 8) (hr₄ : 4 ≤ r₀) (hFar : FarPrediction.Stmt)
    (hMargins : Margins.Stmt) (hLarge : LargeStep.Stmt) :
    ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid → ∃ C : ℝ, 0 < C ∧
      ForShortOrbit n Cl fun {𝕜} _ X₀ r x Q E f N =>
        r = r₀ → ∀ j ≤ r, j ≤ 3 →
          Periods.plane.SmoothLe j X₀.u' (X₀.g.index x)
            (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X₀.g.index x)))
            ((X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩).orbitAtZero x Q E f)
            (C / (X₀.g.side : ℝ) ^ 4 * N) := by
  classical
  intro n Cl hn hCl
  obtain ⟨aP, BP, Lp, haP, hBP, hpred⟩ := Prediction.proof Cl.A Cl.F
  obtain ⟨C64, hC64, hm64⟩ := predictor_moment_uniform haP 64
  let B := C64 * BP
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨Caxis, Cclose, Crel, hCa, hCc, hCr, hfields⟩ :=
    short_relative_fields n r₀ hr₀ aP BP B haP hBP hB
  obtain ⟨δs, Ks, hδs, hKs, hkey⟩ := deterministic_key_array n r₀
  obtain ⟨Cn, hCn, hnear⟩ := near_field_jet n
  obtain ⟨Cf, hCf, htail⟩ := far_row_jets n aP BP haP hBP
  obtain ⟨C, hC, hdet⟩ := deterministic_readout n r₀ hr₄ aP BP (2 * Cn) haP hBP (by positivity)
  obtain ⟨Cgeom, hCgeom, hgeom⟩ := LoadSize.proof
  let Lbase := max 2 (max Lp (max ⌈Caxis⌉₊ ⌈(8 * (20 + 4 * Cgeom)) ^ 2⌉₊))
  refine ⟨4 * C, by positivity, ?_⟩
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
  let a₀ := min (Caxis / Le) Le⁻¹
  have hLe : 1 ≤ Le := by dsimp [Le]; exact_mod_cast (by omega : 1 ≤ 5 * L)
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₀' : a₀ ≤ Le⁻¹ := min_le_right _ _
  have ha₁ : a₀ ≤ 1 := ha₀'.trans (inv_le_one_of_one_le₀ hLe)
  obtain ⟨Js, hJs, hscales⟩ := high_scale_budget m r₀ K Cclose Crel Kc Ks δs a₀
    (1 + Cgeom * Le) hK hCc hCr (hK₀.trans hKc) hKs hδs ha₀ ha₁
  obtain ⟨Jb, hJb, hscaleB⟩ := Tools.eventually_scale_error (m + 64)
    (8 ^ 8 * 3 ^ 64 * K) K⁻¹ (Le⁻¹ ^ 3 / 8) (by positivity) (by positivity) (by positivity)
  obtain ⟨Jt, hJt, hscaleT⟩ := Tools.eventually_scale_error 0 Cf (aP / 128)
    (Le⁻¹ ^ 3 / 8) hCf.le (by positivity) (by positivity)
  let J := Js + Jb + Jt + Le + 128
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [hJs, hJb, hJb, hJt, hLe]
  refine ⟨K, hK, fun Pc hPc => ?_⟩
  obtain ⟨H₀, hsteps⟩ := hsteps Pc ((le_max_left _ _).trans hPc)
  obtain ⟨H₁, hlarge⟩ := hlarge Pc ((le_max_right _ _).trans hPc) L hL₂ J hJ
  refine ⟨max H₀ H₁, fun H hH k hk X₀ hData hu 𝕜 _ r hr x Q E f N hf hload htest hrEq => ?_⟩
  subst r
  let X := X₀.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩
  have hLargeX := hlarge H ((le_max_right _ _).trans hH) σ a W Kc k hk X₀ hData
  have hside : L ≤ X₀.g.side := by rcases hData.side with h | h <;> omega
  have hside' : (X₀.g.side : ℝ) ≤ Le := by
    dsimp [Le]
    rcases hData.side with h | h <;> rw [h] <;> push_cast <;>
      linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hMside : (X₀.g.side : ℝ) ≤ X₀.M := hside'.trans
    ((by dsimp [J]; linarith only [hJs, hJb, hJt] : Le ≤ J).trans hLargeX.range.1)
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
  have hu' : X.u ≤ 1 / 4 := by linarith only [huu', hu'₀]
  let ρ := K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))
  let d := 3 * X.big
  let aa := Caxis / X₀.g.side
  let S := (Cclose + X.Kc) * X.big ^ 8 * X.u
  have haa : a₀ ≤ aa := (min_le_left _ _).trans (div_le_div_of_nonneg_left hCa.le
    (by exact_mod_cast hg.lawful.side_pos) hside')
  have haa' : a₀ ^ r₀ ≤ aa ^ r₀ := pow_le_pow_left₀ ha₀.le haa _
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  obtain ⟨hd8, hρd, hS, hsmall, hrel, hfine⟩ := hscales J
    (by dsimp [J]; linarith only [hJb, hJt, hLe])
    X₀ s (by dsimp [s]; omega) hLargeX hData.scaleK
  rw [← hData.scaleK] at hS hsmall
  have hsmall' : Ks * S ^ 2 / X₀.u ≤ Le⁻¹ ^ 3 / 4 := by
    apply (div_le_iff₀ hu).mpr
    have hh := (pow_le_pow_of_le_one ha₀.le ha₁ (show 3 ≤ r₀ by omega)).trans
      (pow_le_pow_left₀ ha₀.le ha₀' 3)
    change Ks * S ^ 2 ≤ X₀.u * a₀ ^ r₀ / 4 at hsmall
    calc
      _ ≤ X₀.u * a₀ ^ r₀ / 4 := hsmall
      _ ≤ X₀.u * Le⁻¹ ^ 3 / 4 := by gcongr
      _ = _ := by ring
  have hrel' : Crel * d ^ 64 * (X₀.u' ^ 2 + ρ) ≤ X₀.u * aa ^ r₀ / 8 :=
    hrel.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left haa' hu.le)
      (by norm_num))
  have hd : 1 ≤ d := by dsimp [d]; linarith only [hbig]
  let Berr := (8 : ℝ) ^ 8 * d ^ 64 * ρ
  let Terr := Cf * Real.exp (-(aP / 2) * ((X₀.M : ℝ) / 64))
  have hBerr : 0 ≤ Berr := by dsimp [Berr]; positivity
  have hTerr : 0 ≤ Terr := by dsimp [Terr]; positivity
  have hBerr' : Berr ≤ Le⁻¹ ^ 3 / 8 * X₀.u := by
    have h := hscaleB J (by dsimp [J]; linarith only [hJs, hJb, hJt, hLe]) X₀
      (Tools.isLarge_mono hLargeX (by dsimp [s]; omega : m + 64 + 1 ≤ s) hJ le_rfl)
    dsimp [Berr, d, ρ]
    rw [mul_pow]
    rw [pow_add] at h
    calc
      _ = 8 ^ 8 * 3 ^ 64 * K * (X₀.big ^ m * X₀.big ^ 64) *
          (X₀.u ^ 2 + Real.exp (-K⁻¹ * X₀.M)) := by
        change 8 ^ 8 * (3 ^ 64 * X₀.big ^ 64) *
          (K * X₀.big ^ m * (X₀.u ^ 2 + Real.exp (-(X₀.M : ℝ) / K))) = _
        rw [show -(X₀.M : ℝ) / K = -K⁻¹ * X₀.M by rw [div_eq_mul_inv]; ring]
        ring
      _ ≤ _ := h
  have hTerr' : Terr ≤ Le⁻¹ ^ 3 / 8 * X₀.u := by
    have h := hscaleT J (by dsimp [J]; linarith only [hJs, hJb, hLe]) X₀
      (Tools.isLarge_mono hLargeX (by dsimp [s]; omega : 1 ≤ s) hJ le_rfl)
    dsimp [Terr]
    rw [show -(aP / 2) * ((X₀.M : ℝ) / 64) = -(aP / 128) * X₀.M by ring]
    refine le_trans ?_ h
    simp only [pow_zero, mul_one]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  have herrors : Ks * S ^ 2 / X.u + 2 * (Berr + Terr) / X.u ≤ Le⁻¹ ^ 3 := by
    have h : 2 * (Berr + Terr) / X₀.u ≤ Le⁻¹ ^ 3 / 2 := (div_le_iff₀ hu).mpr (by
      linarith only [hBerr', hTerr'])
    change Ks * S ^ 2 / X₀.u + 2 * (Berr + Terr) / X₀.u ≤ Le⁻¹ ^ 3
    linarith only [hsmall', h, show 0 ≤ Le⁻¹ ^ 3 by positivity]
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
  have hsym : X.sym = turnCodes ∨ X.sym = Finset.univ := hData.sym.symm
  have hM128 : (128 : ℝ) ≤ X₀.M :=
    ((by dsimp [J]; linarith only [hJs, hJb, hJt, hLe] : (128 : ℝ) ≤ J).trans
      hLargeX.range.1)
  obtain ⟨Crot, hCrot, hrot⟩ := FarPrediction.rotated_spin_bound n 8
  have hsmooth (V : Config Lattice n) (m : ℕ) (A : Fin m → Lattice → Skew n) :
      ContDiffAt ℝ r₀ (fun z => X.orbitAtZero x Q E f (rotateSpins A z V)) 0 := by
    change ContDiffAt ℝ r₀ (fun z => ∑ γ ∈ X.sym, X.movedIntegrand x
      (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
      (fun q => f fun y => q (turnAt γ x y)) (rotateSpins A z V) 0) 0
    apply ContDiffAt.sum
    intro γ _
    exact (movedIntegrand_smooth X x _ hg hco hu (mul_pos hKc₀ hu) hcap _ _ N
      (turn_term hf γ) _ (fun y => (hrot A V y).1.of_le (by exact_mod_cast hr₀)) 0).contDiffAt
  intro jmax hjmax hjmax₃
  refine ⟨fun V _ m A => (hsmooth V m A).of_le (by exact_mod_cast hjmax), ?_⟩
  refine ⟨fun _ => C / (X₀.g.side : ℝ) ^ 4 * N, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj : (jmax + 1 : ℕ) ≤ 4 := by omega
    calc
      _ ≤ 4 * (C / (X₀.g.side : ℝ) ^ 4 * N) := by
        gcongr
        exact_mod_cast hj
      _ = _ := by ring
  intro j hj V hV A hA
  have hj₃ : j ≤ 3 := hj.trans hjmax₃
  have hjr : j ≤ r₀ := hj.trans hjmax
  let U := fun z => rotateSpins A z V
  have hU₀ : U 0 = V := ExpLogTuples.rotate_zero A V
  have hU (y : Lattice) := (hrot A V y).1
  let I := Periods.plane.sites E
  let w (y : Lattice) := min 1 (X.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8)
  let Snear := Periods.plane.ball (X₀.M' - 1) 0
  let e₀ := V (X₀.g.index x)
  let v := fun Y t => tang (e₀ : Amb n) (U t (X₀.g.index x + Y) : Amb n)
  let t := (X₀.g.side : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr (by exact_mod_cast hg.lawful.side_pos)
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hg.lawful.side_pos)
  have hti : Le⁻¹ ≤ t := inv_anti₀ (by exact_mod_cast hg.lawful.side_pos) hside'
  have hfine₀ (i : I) : w i = X.u * (1 + (Periods.plane.graphDist i x : ℝ)) ^ 8 := by
    apply min_eq_right
    have hdy := hdiam i (hf.supp.2.1 i.property)
    rw [graphDist_symm] at hdy
    have hload' : (Periods.plane.load X₀.M Q : ℝ) ≤ Le :=
      hload.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg.lawful.side_pos)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by simpa only [Real.rpow_one] using hside'))
    have h' : (Periods.plane.graphDist i x : ℝ) ≤ Cgeom * X₀.big * Le :=
      hdy.trans (mul_le_mul (mul_le_mul_of_nonneg_left hM' hCgeom.le) hload'
        (Nat.cast_nonneg _) (by positivity))
    have hbound : 1 + (Periods.plane.graphDist i x : ℝ) ≤ (1 + Cgeom * Le) * X₀.big := by
      have hbig₀ : 1 ≤ X₀.big := hbig
      nlinarith only [h', hbig₀]
    change X₀.u * (1 + (Periods.plane.graphDist i x : ℝ)) ^ 8 ≤ 1
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound 8) hu.le).trans hfine
  have hv (Y : Lattice) (hY : Y ∈ Snear) :
      LiftFlatScore.JetAt 3 (v Y) 0 (2 * Cn * X.u * (1 + euclNorm Y) ^ 8) := by
    have hM'pos : 1 ≤ X₀.M' := by
      exact_mod_cast (show (1 : ℝ) ≤ X₀.M' by linarith [hLargeX.ratioM.2])
    have hcast : ((X₀.M' - 1 : ℕ) : ℝ) = X₀.M' - 1 := by
      rw [Nat.cast_sub hM'pos, Nat.cast_one]
    have hYn : euclNorm Y ≤ (X₀.M' : ℝ) - 1 := by
      have h := (Tools.mem_plane_ball 0 Y ((X₀.M' - 1 : ℕ) : ℝ)).mp
        (by simpa [Snear, Periods.ball, Periods.plane] using hY)
      simpa only [sub_zero, hcast] using h
    have hsmall : 256 * X.u' * (1 + euclNorm Y) ^ 8 ≤ 1 := by
      have hh : 2 * (1 + euclNorm Y) ≤ d := by
        change 2 * (1 + euclNorm Y) ≤ 3 * X₀.big
        have hbig₀ : 1 ≤ X₀.big := hbig
        linarith only [hYn, hM'', hbig₀]
      calc
        _ = X.u' * (2 * (1 + euclNorm Y)) ^ 8 := by ring
        _ ≤ X.u' * d ^ 8 := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (mul_nonneg (by norm_num) (add_nonneg zero_le_one (Real.sqrt_nonneg _))) hh _)
            (hu.trans_le huu').le
        _ ≤ 1 := hd8
    refine (hnear (X₀.g.index x) X₀.M' j 3 X.u' (hu.trans_le huu').le
      (hjr.trans hr₀) (by decide) V A hV hA Y hYn hsmall).mono ?_
    nlinarith only [mul_le_mul_of_nonneg_right hu'u
      (show 0 ≤ Cn * (1 + euclNorm Y) ^ 8 by positivity)]
  let z (γ : Bool × Bool × Bool) (t : Fin j → ℝ) (i : I) :=
    let q := fun y => movedSample X x (Q.image (turnAt γ x)) (U t) 0 (turnAt γ x y)
    (w i)⁻¹ • tang (e₀ : Amb n) (poleRotation (q x) e₀ (q i : Amb n))
  let total := fun γ t (i : I) =>
    (w i)⁻¹ • ∑ Y ∈ Snear, predArray X₀.g X₀.O.pred x (turnAt γ x i - x) Y • v Y t
  have hkey' (γ : Bool × Bool × Bool) :
      LiftFlatScore.JetAt r₀ (fun t => z γ t - total γ t) 0
        (Ks * S ^ 2 / X.u + 2 * (Berr + Terr) / X.u) ∧
      ((fun t => X.movedIntegrand x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
        (fun q => f fun y => q (turnAt γ x y)) (U t) 0) =ᶠ[𝓝 0] fun t =>
          f (anchoredChart I e₀ w (z γ t))) ∧
      (∀ i : I, ‖w i • tang (e₀ : Amb n) (z γ 0 i)‖ ≤ 1 / 2) ∧
      ∀ k, ∀ hk : k ∈ E,
        let i : I := ⟨k.1, graph_start_mem Periods.plane E k hk⟩
        let i' : I := ⟨Periods.plane.tip k, graph_tip_mem Periods.plane E k hk⟩
        ‖w i' • tang (e₀ : Amb n) (z γ 0 i') - w i • tang (e₀ : Amb n) (z γ 0 i)‖ ≤ X.u / 2 := by
    let Qγ := Q.image (turnAt γ x)
    let Eγ := E.image (turnEdgeAt γ x)
    let fγ := fun (q : Config Lattice n) => f fun y => q (turnAt γ x y)
    have hfγ := turn_term hf γ
    obtain ⟨hVγ, hLγ, hregion, hd'⟩ :=
      short_key_geometry (𝕜 := 𝕜) X₀ x Q V γ hg.lawful hM
        ((by dsimp [J]; linarith only [hJs, hJb, hJt, hLe] : (15 : ℝ) ≤ J).trans hLargeX.range.2)
        hLargeX.ratioM.2 hM'' hCgeom hside' hdiam hsideGeom hload hV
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
    have hfine' (y : Lattice) (hy : y ∈ Periods.plane.sites Eγ) :
        X.u * (1 + (Periods.plane.graphDist y x : ℝ)) ^ 8 ≤ 1 := by
      rw [turn_sites] at hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hh := turnAt_graphDist γ x i x
      rw [turnAt_self] at hh
      rw [hh]
      exact (hfine₀ ⟨i, hi⟩).symm.trans_le (min_le_left _ _)
    have hfar'' (y : angleSites X x Qγ) : PolynomialJetAt Periods.plane (X₀.g.index y) 8 X₀.u'
        (fun U => (X.predicted (meanState X x Qγ U) y : Amb n) -
          ∑' Y, X₀.O.pred y Y • (U Y : Amb n)) V ρ := by
      have hh := hfar' y
      change PolynomialJetAt Periods.plane (X₀.g.index y) 8 X₀.u'
        (fun U => (X.predicted (meanState X x Qγ U) y : Amb n) -
          ∑' Y, X.ker.pred y Y • (U Y : Amb n)) V ρ at hh
      rw [hker] at hh
      exact hh
    have hRel := hfields X₀ x Qγ Eγ fγ N ρ j A V hg hbig hM'' hu huu' hu'u hKc₀ hcap
      hρ hsideCa hd8 hρd hrel' hjr hfγ hV hA hrowfin
      (by simpa only [hker] using hsum) (by simpa only [hker] using hmoment)
      hfar'' hregion hfine' hzero
    have hmem (y : Lattice) (hy : y ∈ insert x (I.image (turnAt γ x))) :
        y ∈ angleSites X x Qγ := by
      apply site_mem_angle X x Qγ hg.lawful hco
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hfγ.supp.2.1 hfγ.supp.1
      · exact hfγ.supp.2.1 (by rw [turn_sites]; exact hy)
    have herr (y : Lattice) (hy : y ∈ insert x (I.image (turnAt γ x))) :
        LiftFlatScore.JetAt r₀ (fun t => (X.predicted (meanState X x Qγ (U t)) y : Amb n) -
          ∑' Y, X₀.O.pred y Y • (U t Y : Amb n)) 0 Berr := by
      have h := prediction_comparison_budget Periods.plane (X₀.g.index x) (X₀.g.index y)
        X₀.u' d ρ A V _ (hu.trans_le huu').le hd hρ (hjr.trans hr₀)
        (hd' ⟨y, hmem y hy⟩) hA (hfar'' ⟨y, hmem y hy⟩)
      exact ⟨h.smooth.of_le (by exact_mod_cast hr₀), fun k hk => h.norm_le k (hk.trans hr₀)⟩
    have hfarSep := short_far_separation (𝕜 := 𝕜) (n := n) X₀ hg.lawful x Q hM128
      hLargeX.ratioM.2 hCgeom hdiam hsideGeom hload γ
    have htail' (y : Lattice) (hy : y ∈ insert x (I.image (turnAt γ x))) :
        LiftFlatScore.JetAt r₀ (fun t => ∑' Y,
          (if Y ∈ Snear.image (fun z => X₀.g.index x + z) then 0 else X₀.O.pred y Y) •
            (U t Y : Amb n)) 0 Terr := by
      have h := htail X₀.g hg.lawful X₀.O.pred
        (Snear.image (fun z => X₀.g.index x + z)) (X₀.g.index x) y d X.u'
        ((X₀.M : ℝ) / 64) j A V (hu.trans_le huu').le (by positivity) hd hd8 (hjr.trans hr₀)
        (hd' ⟨y, hmem y hy⟩) (hrow0 y).1 (hrow0 y).2 (hfarSep ⟨y, hmem y hy⟩) hA
      exact ⟨h.smooth.of_le (by exact_mod_cast hr₀), fun k hk => h.norm_le k (hk.trans hr₀)⟩
    exact hkey X₀ x Q E f N S Berr Terr j V A γ Snear hg hu (hu'.trans (by norm_num))
      hKc₀ hcap hS hBerr hTerr hf hU (fun y => (hRel.2.1 y).2.2)
      (fun y => ⟨(hRel.2.1 y).1, (hRel.2.1 y).2.1⟩)
      (by
        change ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Qγ),
          (∀ b : EdgeOf Lattice, endWeight X.g X.T X.T' b Y ≠ 0 →
            ‖X.T.diff (movedSample X x Qγ (U 0) 0) b‖ < X.u / 8) ∧
          ∀ y ∈ X.sites {Y}, X.turnSq (U 0) (movedSample X x Qγ (U 0) 0) y <
            (X.Kc * X.u / 2) ^ 2
        rw [hU₀]
        exact hmarg 0 (by simpa using hτ))
      (fun y => by simpa only [hker, pow_zero, mul_one] using hsum y 0) herr htail'
  have herror (γ : Bool × Bool × Bool) :
      LiftFlatScore.JetAt 3 (fun s => z γ s - total γ s) 0 (t ^ 3) := by
    have h := (hkey' γ).1
    exact ⟨h.smooth.of_le (by exact_mod_cast (show 3 ≤ r₀ by omega)), fun k hk =>
      (h.norm_le k (by omega)).trans (herrors.trans (pow_le_pow_left₀ (by positivity) hti 3))⟩
  have hjet : LiftFlatScore.JetAt 3 (fun t => X.orbitAtZero x Q E f (U t)) 0 (C * N * t ^ 4) :=
    hdet X₀.g X₀.O.pred x Q E f e₀ X.u N Snear v X.sym hg.lawful hu hf hrowfin hv hsym
      (aligned_test_zero hn' x Q E f X.u N hf (fun e v h => (htest e v h).1) e₀)
      (fun v h μ => (htest _ _ h).2 μ) z
      (fun γ t => X.movedIntegrand x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
        (fun q => f fun y => q (turnAt γ x y)) (U t) 0)
      hfine₀ herror (fun γ => (hkey' γ).2.1)
      (fun γ => (hkey' γ).2.2.1) (fun γ => (hkey' γ).2.2.2)
  change ‖iteratedFDeriv ℝ j (fun z => X.orbitAtZero x Q E f (U z)) 0
    (fun i => Pi.single i 1)‖ ≤ _
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hv' : (∏ i : Fin j, ‖(Pi.single i (1 : ℝ) : Fin j → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin j, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
          by_cases hik : k = i <;> simp [hik]
      _ = 1 := by simp
  exact ((mul_le_of_le_one_right (norm_nonneg _) hv').trans (hjet.norm_le j hj₃)).trans_eq
    (by dsimp [t]; rw [inv_pow]; ring)

end SigmaModel.Orbit
