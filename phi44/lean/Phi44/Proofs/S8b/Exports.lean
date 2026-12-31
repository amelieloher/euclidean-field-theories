module

public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Interp
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S8b.Exports.CoordinateSetup
import Phi44.Proofs.S8b.Exports.FlowForces
import Phi44.Proofs.S8b.Exports.PredictionFlow
import Phi44.Proofs.S8b.Exports.StoppedRates
import Phi44.Proofs.S8b.Exports.ReferenceSymbol
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.TransportRow
import Phi44.Proofs.S8b.Exports.WickBound
import Phi44.Proofs.S8b.Exports.LinearResponse
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.Scale

/-! Proposition 8.22, moments, forces and prediction in the stopped flow,
paper lines 2585–2691. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix

private theorem exports_window_at_step {b Q M : ℕ} [NeZero b] [NeZero Q]
    {j : ℕ} (hj : j + 1 ≤ M) {mass g t K W ν r gm : ℝ} {a : AdmConstants}
    (h : InWindow b j (levelSide Q b M j) a t K W g 0
      (flowEnergy b Q M mass g j) ν r gm) :
    InWindow b j (b * levelSide Q b M (j + 1)) a t K W g 0
      (stepEnergy b Q M mass g j) ν r gm := by
  let e := levelSide_succ Q b M j hj
  rw [stepEnergy_eq b Q M mass g j hj]
  have htransport {N P : ℕ} [NeZero N] [NeZero P] (e' : N = P) (H : TorusField N → ℝ)
      (h' : InWindow b j N a t K W g 0 H ν r gm) :
      InWindow b j P a t K W g 0 (transportEnergy e' H) ν r gm := by
    subst P
    exact h'
  exact htransport e _ h

private theorem exports_real_variance_inverse {b N : ℕ} [NeZero b] [NeZero N]
    (ha : GaussianReference.alias.Stmt) (hb : 3 ≤ b) (ho : Odd b) (hn : Even N)
    (m : ℕ) {ν t B V gm : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hB : 0 ≤ B) (hgm : gm ∈ Icc (0 : ℝ) 1) (j : TorusSite N)
    (h : ‖(V : ℂ)⁻¹ - (convSymbol (refCov b m N ν t) j)⁻¹‖ ≤ B * gm ^ 2) :
    V⁻¹ ≤ 3072 * 17 + B := by
  let W := (convSymbol (refCov b m N ν t) j).re
  let δ := omegaSymbol (torusMomentum j) + t
  obtain ⟨he, _, _, hLow, _⟩ := exports_reference_symbol ha hb ho hn m hν ht j
  have hδ : 0 < δ := add_pos_of_nonneg_of_pos
    ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm j ^ 2).trans (exports_omega_bounds j).1) ht.1
  have hu : W⁻¹ ≤ 3072 * δ := by
    have hh := inv_anti₀ (div_pos (by norm_num : (0 : ℝ) < 1 / 3072) hδ) hLow
    change W⁻¹ ≤ ((1 / 3072 : ℝ) / δ)⁻¹ at hh
    rwa [inv_div, div_div_eq_mul_div, div_one, mul_comm] at hh
  have hReal := (Complex.re_le_norm ((V : ℂ)⁻¹ - (convSymbol (refCov b m N ν t) j)⁻¹)).trans h
  rw [he, ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hReal
  have hδ' : δ ≤ 17 := by
    dsimp only [δ]
    linarith only [(exports_omega_bounds j).2.2, ht.2]
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hgm.1 hgm.2) hB
  change V⁻¹ - W⁻¹ ≤ _ at hReal
  linarith only [hReal, hu, hδ', hh]

private theorem exports_eventually_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc (0 : ℝ) A := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hA)] with r h₀ h₁
  exact ⟨h₀, (show r < A from h₁).le⟩

private theorem exports_growth_bound_mono {N : ℕ} [NeZero N] {A B r ρ : ℝ}
    (hA : 0 ≤ A) (hle : A ≤ B) (hr : r ≤ ρ) (φ : TorusField N) (xs : Fin 3 → TorusSite N) :
    A * ((N : ℝ) ^ 2)⁻¹ * envGrowth ρ 1 xs φ ≤
      B * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs φ := by
  have hEnv : envGrowth ρ 1 xs φ ≤ envGrowth r 1 xs φ :=
    envGrowth_antitone_rate hr (fun _ => by norm_num) xs φ
  have hEnv₀ : 0 ≤ envGrowth ρ 1 xs φ := by
    unfold envGrowth
    exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
  have hN := inv_nonneg.mpr (sq_nonneg (N : ℝ))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hle hN) hEnv hEnv₀ (mul_nonneg (hA.trans hle) hN)

/-- Proposition 8.22 from the stopped-flow estimates and the conditional laws. -/
public theorem flowExports_of (h1 : Phi44.LevelMoments.Stmt) (h2 : Phi44.OddObservable.Stmt)
    (h3 : Phi44.OddObservableStep.Stmt) (h4 : Phi44.EnergyExpansion.Stmt)
    (h5 : Phi44.TunedMass.Stmt) (_h6 : Phi44.ReferenceSymbols.Stmt)
    (h7 : Phi44.GaussianReference.Stmt) (h8 : Phi44.GaussianReference.alias.Stmt)
    (h9 : Phi44.InfraredBound.Stmt) (h10 : Phi44.BrascampLieb.Stmt)
    (h11 : Phi44.BoundsAtEveryField.Stmt) (h12 : Phi44.LevelLawChain.Stmt)
    (h13 : Phi44.ObservationPosterior.Stmt) (h14 : Phi44.FirstObservationPosterior.site.Stmt)
    (h15 : Phi44.FlowDomain.Stmt) (h16 : Phi44.WavePredictionIntegrable.Stmt)
    (h17 : Phi44.InterpolatedStep.Stmt) (h18 : Phi44.PerturbationCumulants.Stmt)
    (_h19 : Phi44.JContraction.partI.Stmt) : Phi44.FlowExports.Stmt := by
  obtain ⟨cBL, hcBL, hBL⟩ := h11
  obtain ⟨rW, hrW, Kw, hKw, hWick⟩ := exports_wickCube_third_bound h7
  obtain ⟨R, hR, hRow⟩ := exports_condMean_row_bound h7
  have hResp := exports_wave_step_third_bound h17 h18
  obtain ⟨ϱ, hTune, hBL, hResp⟩ := (h5.and (hBL.and hResp)).exists
  obtain ⟨κ, hTune, hBL, hResp⟩ := (hTune.and (hBL.and hResp)).exists
  obtain ⟨δ, hTune, hBL, hResp⟩ := (hTune.and (hBL.and hResp)).exists
  obtain ⟨Λ, hTune, hBL, hResp⟩ := (hTune.and (hBL.and hResp)).exists
  have hPos := exports_eventually_small hrW
  obtain ⟨ρ, hρ, hTune, hBL, hResp, hOdd, hStep, hExp⟩ :=
    (hPos.and (hTune.and (hBL.and (hResp.and (h2.and (h3.and h4)))))).exists
  obtain ⟨CG, _, hStep⟩ := hStep
  let K₀ := 2 * max 1 CG
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; linarith only [le_max_left (1 : ℝ) CG]
  have hCGK : CG ≤ K₀ / 2 := by dsimp only [K₀]; linarith only [le_max_right (1 : ℝ) CG]
  refine ⟨K₀, zero_lt_one.trans_le hK₀, ?_⟩
  filter_upwards [exports_eventually_small hρ.1] with rate hRate
  obtain ⟨Cbl, hCbl, hBL⟩ := hBL
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (3 * K₀)
  filter_upwards [h1, hTune, hResp, hOdd, hStep, eventually_ge_atTop (max 3 n₀)]
    with b hMom hTune hResp hOdd hStep hb₀
  intro _ ho
  have hb : 3 ≤ b := (le_max_left _ _).trans hb₀
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hKb : 3 * K₀ ≤ (b : ℝ) ^ 2 := hn₀.trans
    ((Nat.cast_le.mpr ((le_max_right _ _).trans hb₀)).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hbR) (show (0 : ℝ) ≤ b by positivity)]))
  obtain ⟨Cexp, hCexp, hExp⟩ := hExp b hb ho
  have hθI := exports_eventually_small (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hMom ho, hTune ho, hResp ho, hOdd ho, hStep ho, hBL b hb ho, hθI]
    with θ hMom hTune hResp hOdd hStep hBL hθ
  obtain ⟨Λ', hTune, hResp, hBL⟩ := (hTune.and (hResp.and hBL)).exists
  obtain ⟨ς, hTune, hResp, hBL⟩ := (hTune.and (hResp.and hBL)).exists
  obtain ⟨_, _, hBL, _⟩ := hBL
  intro Q _ hQ
  obtain ⟨K, hTune, hK⟩ := ((hTune Q hQ).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨c, hc, Cfit, hCfit, hTune⟩ := hTune
  obtain ⟨Cwave, hCwave, hResp⟩ := hResp Q hQ 1 le_rfl
  filter_upwards [hMom Q hQ, hTune, hOdd Q hQ, hStep Q hQ, eventually_ge_atTop (0 : ℝ)]
    with Cbar hMom hTune hOdd hStep hCbar
  filter_upwards [hMom, hTune, hOdd, hStep, eventually_gt_atTop (0 : ℝ)]
    with K' hMom hTune hOdd hStep hK'
  let a : AdmConstants := ⟨ϱ, ρ, κ * δ, δ, Λ, Λ', ς, θ⟩
  let W := Cfit * K'
  have hW : 0 < W := mul_pos hCfit hK'
  obtain ⟨Cmom, hCmom, hMom⟩ := hMom
  obtain ⟨go, hgo, hOdd⟩ := hOdd
  obtain ⟨gs, hgs, hStep⟩ := hStep
  have hr₂ : ρ / 2 ∈ Ioc (0 : ℝ) (ρ / 2) := ⟨half_pos hρ.1, le_rfl⟩
  obtain ⟨Co, hCo, hOdd⟩ := hOdd _ hr₂ 1 le_rfl
  obtain ⟨Cs, hCs, hStep⟩ := hStep _ hr₂ 1 le_rfl
  have hWickRate : ρ / 2 ≤ rW := by linarith only [hρ.1, hρ.2]
  obtain ⟨B, hB, gf, hgf, hForce⟩ := exports_flow_force_bounds h12 h15 h8 h9 h10 h14 hb ho (cst := a)
    hθ hQ hcBL hCbl hCmom hCo.le hCexp.le hCfit.le hKw.le hW.le hρ.1 hR.le
    (fun hN m ν t hν ht => hRow b _ hb ho hN m ν hν t ht) (fun hN j ν t hν ht => hWick b _ hb ho hN j ν hν t ht _ hWickRate)
    (fun hN j t H ν r gm hc hg hg' hr hr' =>
      let h := hExp θ hθ W hW.le _ hN j t H ν r gm hc hg hg' hr hr'
      ⟨h.1, h.2.1⟩)
    (fun hN j ε H hAdm ν hν t ht A hA hH φ => (hBL _ hN j ε H hAdm ν hν t ht A hA hH φ).1)
  let A := 3072 * 17 + B
  obtain ⟨P, hP, gp, hgp, hPred⟩ := exports_flow_prediction_bounds h15 h16 h13 h12
    (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) h9 h14 hb ho hQ.2.2.1
    hρ.1 hθ.2 hK₀ hKb hCGK hB (A := A) (by dsimp only [A]; positivity) hCmom hCo hCs hCwave hc hCfit
  let C := max Cmom (max B P)
  have hCB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCP : P ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCM : Cmom ≤ C := le_max_left _ _
  let g₀ := min gf (min gp (min go (min gs (min (1 / 2) ((1 + Cbar)⁻¹)))))
  have hg₀ : 0 < g₀ := lt_min hgf (lt_min hgp (lt_min hgo (lt_min hgs (lt_min (by norm_num) (by positivity)))))
  refine ⟨C, hCmom.trans_le hCM, ?_⟩
  filter_upwards [hMom, hTune, hResp K hK W hW, exports_eventually_small hg₀] with g hMom hTune hResp hg
  have hgpos : 0 < g := hg.1
  have hgsmall := (le_min_iff.mp hg.2)
  rcases le_min_iff.mp hgsmall.2 with ⟨hgp', hsmall⟩
  rcases le_min_iff.mp hsmall with ⟨hgo', hsmall⟩
  rcases le_min_iff.mp hsmall with ⟨hgs', hsmall⟩
  rcases le_min_iff.mp hsmall with ⟨hgHalf, hgMass⟩
  have hMassBand : Cbar * g ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hgMass (show 0 ≤ 1 + Cbar by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hh
    linarith only [hh, hgpos]
  intro M s mass hmMass ν r gc hCoord
  have hmMass' := exports_mass_ge s hθ.2 hMassBand hmMass
  obtain ⟨α, β, hα, hβ, hUnique, htuned⟩ := (hTune M s).2 mass hmMass
  obtain ⟨ν', r', gc', hExt, hExtEq⟩ := exports_extend_coordinates (show mass ∈ Ioo α β from ⟨hα, hβ⟩) hUnique hCoord
  obtain ⟨hWin', _, _, _, hFit'⟩ := htuned ν' r' gc' hExt
  obtain ⟨hProb, hSProb, hMoments⟩ := hMom M s mass hmMass
  have hWin (m : ℕ) (hm : m ≤ s.n) : InWindow b m (levelSide Q b M m) a (s.sched m) K W g 0
        (flowEnergy b Q M mass g m) (ν m mass) (r m mass) (gc m mass) := by
    obtain ⟨eν, er, eg⟩ := hExtEq m hm
    simpa only [eν, er, eg] using (hWin' m hm).2.2.2 mass ⟨hα, hβ⟩
  have hFit (m : ℕ) (hm : m ≤ s.n) := hFit' m hm
  have hFitH (m : ℕ) (hm : m ≤ s.n) (x y : TorusSite (levelSide Q b M m)) :
      |hessian (flowEnergy b Q M mass g m) 0 x y -
        (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m))⁻¹ x y| ≤
          Cfit * gc m mass * env ρ 1 ![x, y] := by
    obtain ⟨eν, _, eg⟩ := hExtEq m hm
    simpa only [eν, eg] using (hFit m hm).2.1 x y
  have hOddLocal (m : ℕ) (hm : m ≤ s.n) (j : TorusSite (levelSide Q b M m)) (kf : ℝ) (F : TorusField (levelSide Q b M m) → ℂ)
      (hF : IsOddObservable j (ρ / 2) 1 kf F) :=
    ((hOdd g ⟨hgpos, hgo'⟩ M s mass hmMass m hm).2 j kf F hF).2.2
  obtain ⟨hLev, hBare⟩ := hForce g hgpos hgsmall.1 M s mass hmMass' ν r gc hMoments hWin hFitH hOddLocal
  have hgWin (m : ℕ) (hm : m ≤ s.n) : 0 < gc m mass ∧ gc m mass ≤ 2 * g :=
    ⟨(hWin m hm).2.2.2.2.1, (hWin m hm).2.2.2.2.2.1⟩
  have hSched (m : ℕ) (hm : m ≤ s.n) : s.sched m ∈ Ioc (0 : ℝ) 1 :=
    ⟨(hWin m hm).2.2.1.1.1.1, (hWin m hm).2.2.1.1.1.2.trans hθ.2⟩
  have hPredLev (m : ℕ) (hm : m ≤ s.n) (j : TorusSite (levelSide Q b M m)) :
      let μ := levelLaw b Q M mass g m
      let Y := wave j
      MemLp Y 2 μ ∧ 0 < (sqNorm μ Y).toReal ∧ (sqNorm μ Y).toReal⁻¹ ≤ A ∧
        (sqNorm μ (perpPart μ Y (generator (flowEnergy b Q M mass g m) Y))).toReal ≤
          (B * gc m mass) ^ 2 := by
    have hh := hLev m hm j
    have hfin : sqNorm (levelLaw b Q M mass g m) (wave j) ≠ ⊤ := by
      rw [exports_sqNorm_eq_lpNorm_sq hh.1]
      exact ENNReal.ofReal_ne_top
    exact ⟨hh.1, ENNReal.toReal_pos hh.2.1.ne' hfin,
      exports_real_variance_inverse h8 hb ho (hQ.2.2.1.mul_right _) m (hWin m hm).2.2.1.2.1
        (hSched m hm) hB.le ⟨(hgWin m hm).1.le, (hgWin m hm).2.trans (by linarith only [hgHalf])⟩ j hh.2.2.2.1,
      hh.2.2.2.2.2⟩
  have hPredSpin (p : TorusSite (levelSide Q b M 0)) :
      let X := (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
      0 < X ∧ X⁻¹ ≤ B * (omegaSymbol (torusMomentum p) + s.sched 0) := by
    have hh := hBare p
    have hfin : sqNorm (spinLaw b Q M mass g) (wave p) ≠ ⊤ := by
      rw [exports_sqNorm_eq_lpNorm_sq hh.1]
      exact ENNReal.ofReal_ne_top
    exact ⟨ENNReal.toReal_pos hh.2.1.ne' hfin, hh.2.2.2⟩
  have hPrediction := hPred g hgpos hgp' M s mass hmMass' (fun m => gc m mass) hMoments
    (fun m hm => by
      have hh := (hFit m hm).2.2.2
      rw [(hExtEq m hm).2.2] at hh
      exact ⟨(hgWin m hm).1, (hgWin m hm).2, hh.1, hh.2.1⟩)
    (fun m hm => by
      have hh := ((hFit m hm.le).2.2.2.2.2.2 hm).1
      rwa [(hExtEq (m + 1) (by omega)).2.2, (hExtEq m hm.le).2.2] at hh)
    (fun m hm => (hWin m hm).2.1.2.1)
    hPredLev hPredSpin hOddLocal
    (fun m hm j kf F hF hF₀ => by
      have h := hStep g ⟨hgpos, hgs'⟩ M s mass hmMass m hm j kf F hF hF₀
      exact ⟨h.2.1, h.2.2.2 rfl rfl ν r gc hCoord⟩)
    (fun m hm j => by
      have hwin := exports_window_at_step (show m + 1 ≤ M by have := s.n_le; omega) (hWin m hm.le)
      exact ⟨hwin.2.1.2.1, hResp M s m hm _ _ _ _ 0 le_rfl (by simpa only [one_mul] using (hgWin m hm.le).1.le) hwin j⟩)
  intro m hm
  have hMom' : SubGaussianMoments b Q M C mass g s.n := fun q hq =>
    let h := hMoments q hq
    ⟨fun j hj x => (h.1 j hj x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg q))),
      fun x => (h.2 x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg q)))⟩
  have ht₀ : s.sched 0 = s.θ' / ((b : ℝ) ^ s.n) ^ 2 := by
    apply (eq_div_iff (by positivity)).mpr
    rw [mul_comm, ← exports_sched_eq_scale, s.sched_n]
  refine ⟨hProb, hSProb, hMom', ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hY, hYpos, hZ, hInv, hW, _⟩ := hLev m hm j
    exact ⟨hY, hYpos,
      hZ.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hCB (sq_nonneg _)) 2)),
      hInv.trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg _)),
      hW.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hB.le hCB 2))⟩
  · intro p
    obtain ⟨hX, hXpos, hF, hInv⟩ := hBare p
    rw [← ht₀]
    exact ⟨hX, hXpos, hF.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hCB hgpos.le) 2)), hInv.trans (mul_le_mul_of_nonneg_right hCB
        (add_nonneg ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm p ^ 2).trans (exports_omega_bounds p).1)
          (s.sched_pos 0).le))⟩
  · intro p
    obtain ⟨hF, hU, hNear, hFar⟩ := hPrediction m hm p
    refine ⟨hF, hU, ?_, ?_⟩
    · intro hp
      exact (hNear hp).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [(hgWin m hm).1.le])
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP (by positivity)) (hgWin m hm).1.le) 2))
    · intro hp hi
      let i := momentumLevel b (momNorm p)
      let D := gc i mass * (K₀ / b) ^ (m - i) * Real.sqrt (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
      have hD₀ : 0 ≤ D := by dsimp only [D]; positivity [(hgWin i (hi.trans hm)).1.le]
      have hle : P * D ≤ C * D := mul_le_mul_of_nonneg_right hCP hD₀
      obtain ⟨hU₀, hGrad, hDeriv⟩ := hFar hp hi
      refine ⟨hU₀.trans ?_, hGrad.trans ?_, fun φ xs => (hDeriv φ xs).trans ?_⟩
      · apply ENNReal.ofReal_le_ofReal
        simpa only [D, mul_assoc] using pow_le_pow_left₀ (mul_nonneg hP.le hD₀) hle 2
      · apply ENNReal.ofReal_le_ofReal
        simpa only [D, mul_assoc] using pow_le_pow_left₀ (mul_nonneg hP.le hD₀) hle 2
      · have hrate : rate / 2 ≤ ρ / 2 := div_le_div_of_nonneg_right hRate.2 (by norm_num)
        simpa only [D, mul_assoc] using exports_growth_bound_mono (mul_nonneg hP.le hD₀) hle hrate φ xs

end Phi44.Proofs
