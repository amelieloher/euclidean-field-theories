module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8b.OddObservables
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S7.RefPlaneWave
import Phi44.Proofs.S8b.Exports.LevelEstimates
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.TerminalVariance
import Phi44.Proofs.S8b.Exports.SpinBase
import Phi44.Proofs.S8b.Exports.SpinVariance
import Phi44.Proofs.S8b.Exports.SpinForceEstimate
import Phi44.Proofs.S8b.Exports.CovarianceAverage
import Phi44.Proofs.S8b.Exports.ReferenceSymbol

/-!
# Force and susceptibility estimates along the stopped flow

Assemble the level and spin estimates of Proposition 8.22 (S4),
paper lines 2608–2664.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal Matrix ContDiff

/-- Uniform force and inverse variance estimates from the local data
of the tuned flow. -/
public theorem exports_flow_force_bounds
    (hChain : LevelLawChain.Stmt) (hD : FlowDomain.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hIR : InfraredBound.Stmt) (hBL : BrascampLieb.Stmt) (hs : FirstObservationPosterior.site.Stmt)
    {b Q : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (ho : Odd b)
    {cst : AdmConstants} (hθ : cst.θ ∈ Set.Ioc (0 : ℝ) 1) (hQ : IsDepthRatio b cst.θ Q)
    {c C Cmom Codd Cexp Cfit Kw K K' : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hMom : 0 < Cmom) (hOdd : 0 ≤ Codd)
    (hExp : 0 ≤ Cexp) (hFit : 0 ≤ Cfit) (hKw : 0 ≤ Kw) (hK' : 0 ≤ K')
    (hr : 0 < cst.ϱ') {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ {N : ℕ} [NeZero N], Even N → ∀ m ν t, ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      t ∈ Set.Ioc (0 : ℝ) 1 → ∀ x : TorusSite (b ^ (m - 0) * N),
      ∑ y, |condMean b 0 m N ν t x y| ≤ R * ((b : ℝ) ^ m)⁻¹)
    (hWick : ∀ {N : ℕ} [NeZero N], Even N → ∀ m ν t, ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      t ∈ Set.Ioc (0 : ℝ) 1 → ∀ j φ xs, ‖derivEntryC 3 (wickCube b m N ν t j) φ xs‖ ≤
        Kw * ((N : ℝ) ^ 2)⁻¹ * envGrowth (cst.ϱ' / 2) 1 xs φ)
    (hExpand : ∀ {N : ℕ} [NeZero N], Even N → ∀ m t H ν r gm,
      IsCoords b m N cst.θ t H ν r gm → 0 < gm → gm ≤ 1 →
      RemainderLE b m N cst.ϱ' cst.θ t H ν r gm (K' * gm ^ 2) → |r| ≤ K' * gm ^ 2 →
      (refCov b m N ν t).PosDef ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound cst.ϱ' k (expandRemainder b m N ν t gm H) (Cexp * K' * gm ^ 2))
    (hConvex : ∀ {N : ℕ} [NeZero N], Even N → ∀ m ε H,
      IsAdmissible cst b m N ε H →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) cst.θ, ∀ a : ℝ, 0 ≤ a →
      (∀ x y, |hessian H 0 x y - (refCov b m N ν t)⁻¹ x y| ≤ a * env cst.ϱ' 1 ![x, y]) →
      ∀ φ, FormLE
        (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
          (C * a) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) (hessian H φ)) :
    ∃ B > (0 : ℝ), ∃ g₀ > (0 : ℝ), ∀ (g : ℝ), 0 < g → g ≤ g₀ →
    ∀ (M : ℕ) (s : Stop b cst.θ M) (mass : ℝ), -60 ≤ mass →
    ∀ ν r gc : ℕ → ℝ → ℝ, SubGaussianMoments b Q M Cmom mass g s.n →
    (∀ m ≤ s.n, InWindow b m (levelSide Q b M m) cst (s.sched m) K K' g 0
      (flowEnergy b Q M mass g m) (ν m mass) (r m mass) (gc m mass)) →
    (∀ m ≤ s.n, ∀ x y, |hessian (flowEnergy b Q M mass g m) 0 x y -
        (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m))⁻¹ x y| ≤
          Cfit * gc m mass * env cst.ϱ' 1 ![x, y]) →
    (∀ m ≤ s.n, ∀ j KF F, IsOddObservable j (cst.ϱ' / 2) 1 KF F →
      MemLp F 2 (levelLaw b Q M mass g m) ∧
      sqNorm (levelLaw b Q M mass g m) (perpPart (levelLaw b Q M mass g m) (wave j) F) ≤
        ENNReal.ofReal ((Codd * KF) ^ 2)) →
    (∀ m ≤ s.n, ∀ j : TorusSite (levelSide Q b M m),
      let μ := levelLaw b Q M mass g m
      let H := flowEnergy b Q M mass g m
      let Y := wave j
      let gm := gc m mass
      MemLp Y 2 μ ∧ 0 < sqNorm μ Y ∧
      sqNorm μ (perpPart μ Y (fun φ => generator H Y φ +
        ((ν m mass ^ 2 * gm : ℝ) : ℂ) * wickCube b m (levelSide Q b M m) (ν m mass) (s.sched m) j φ)) ≤
        ENNReal.ofReal ((B * gm ^ 2) ^ 2) ∧
      ‖(((sqNorm μ Y).toReal)⁻¹ : ℂ) -
        (convSymbol (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m)) j)⁻¹‖ ≤ B * gm ^ 2 ∧
      sqNorm μ (perpPart μ Y (wickCube b m (levelSide Q b M m) (ν m mass) (s.sched m) j)) ≤ ENNReal.ofReal (B ^ 2) ∧
      (sqNorm μ (perpPart μ Y (generator H Y))).toReal ≤ (B * gm) ^ 2) ∧
    (∀ p : TorusSite (levelSide Q b M 0),
      let μ := spinLaw b Q M mass g
      let X := wave p
      MemLp X 2 μ ∧ 0 < sqNorm μ X ∧
      sqNorm μ (perpPart μ X (generator (gibbsEnergy (levelSide Q b M 0) mass g) X)) ≤
        ENNReal.ofReal ((B * g) ^ 2) ∧
      ((sqNorm μ X).toReal)⁻¹ ≤ B * (omegaSymbol (torusMomentum p) + s.sched 0)) := by
  let k := c * (cst.θ / (b : ℝ) ^ 2) / 2
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hk : 0 < k := by dsimp only [k]; exact half_pos (mul_pos hc (div_pos hθ.1 (sq_pos_of_pos hb₀)))
  let hp := gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave
  obtain ⟨Blev, hBlev, glev, hglev, hLev⟩ :=
    exports_retained_level_estimates hr hMom hOdd (mul_nonneg hExp hK') hKw hR
      (show 0 ≤ k⁻¹ + 3 by positivity) (show 0 ≤ 49 * Real.pi ^ 2 / 4 by positivity)
  obtain ⟨Bspin, hBspin, hSpin⟩ := exports_spin_force_estimate hD hChain hs
  let A := max 3072 (max Blev 200)
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 3072).trans_le (le_max_left _ _)
  let ε := min 1 ((15 * A).sqrt)⁻¹
  have hε : 0 < ε := lt_min (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hsmall : A * (2 * ε ^ 2 + ε ^ 2) ≤ 1 / 5 := by
    have hh := pow_le_pow_left₀ hε.le (min_le_right (1 : ℝ) ((15 * A).sqrt)⁻¹) 2
    rw [inv_pow, Real.sq_sqrt (by positivity)] at hh
    calc
      _ = (3 * A) * ε ^ 2 := by ring
      _ ≤ (3 * A) * (15 * A)⁻¹ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [hA.ne']; ring
  let Bforce := Real.sqrt (2 * (Cmom * Real.sqrt 6) ^ 6 + 2 * (Codd * Bspin) ^ 2)
  let d := min 1 (4 / Real.pi ^ 2)
  let Bvar := max (A / (d * ε ^ 2))
    ((d * min (cst.θ / (b : ℝ) ^ 2) (ε ^ 2 / (b : ℝ) ^ 2))⁻¹)
  let B := max Blev (max Bforce Bvar)
  let g₀ := min (glev / 2) (min (ε / 2)
    (min (k / (2 * (1 + C * Cfit))) (1 / (2 * Real.sqrt (1 + Blev)))))
  have hg₀ : 0 < g₀ := by
    exact lt_min (half_pos hglev) (lt_min (half_pos hε) (lt_min (div_pos hk (by positivity))
      (div_pos (by norm_num) (by positivity))))
  refine ⟨B, hBlev.trans_le (le_max_left _ _), g₀, hg₀, ?_⟩
  intro g hg hg₀' M s mass hmass ν r gc hMoments hWindow hFitEstimate hOddEstimate
  have hmG (m : ℕ) (hm : m ≤ s.n) : 0 < gc m mass ∧ gc m mass ≤ 2 * g :=
    ⟨(hWindow m hm).2.2.2.2.1, (hWindow m hm).2.2.2.2.2.1⟩
  have hGe (m : ℕ) (hm : m ≤ s.n) : gc m mass ≤ ε := by
    have hh : g ≤ ε / 2 := hg₀'.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (hmG m hm).2.trans (by linarith)
  have hGlev (m : ℕ) (hm : m ≤ s.n) : gc m mass ≤ glev := by
    have hh : g ≤ glev / 2 := hg₀'.trans (min_le_left _ _)
    exact (hmG m hm).2.trans (by linarith)
  have hsmallG (m : ℕ) (hm : m ≤ s.n) : Blev * gc m mass ^ 2 ≤ 1 := by
    have hh : g ≤ 1 / (2 * Real.sqrt (1 + Blev)) := hg₀'.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have HH : gc m mass ≤ (Real.sqrt (1 + Blev))⁻¹ := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (1 + Blev))).mp hh
      rw [← one_div]
      exact (hmG m hm).2.trans ((le_div_iff₀ (by positivity : 0 < Real.sqrt (1 + Blev))).mpr
        (by linarith only [h]))
    have hsq := pow_le_pow_left₀ (hmG m hm).1.le HH 2
    rw [inv_pow, Real.sq_sqrt (by positivity)] at hsq
    calc
      _ ≤ (1 + Blev) * gc m mass ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (1 + Blev) * (1 + Blev)⁻¹ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hgap : k ≤ c * s.sched s.n - C * (Cfit * gc s.n mass) := by
    have hh : g ≤ k / (2 * (1 + C * Cfit)) := hg₀'.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hI := (le_div_iff₀ (by positivity : 0 < 2 * (1 + C * Cfit))).mp hh
    have hJ := mul_le_mul_of_nonneg_left (hmG s.n le_rfl).2 (by positivity : 0 ≤ C * Cfit)
    have hstop := mul_le_mul_of_nonneg_left s.lower hc.le
    rw [Stop.sched_n]
    dsimp only [k] at *
    nlinarith only [hI, hJ, hstop, hg]
  have hReg (m : ℕ) (hm : m ≤ s.n) : IsRegularEnergy (flowEnergy b Q M mass g m) :=
    (hWindow m hm).2.1.2.1
  have ht (m : ℕ) (hm : m ≤ s.n) : s.sched m ∈ Set.Ioc (0 : ℝ) cst.θ :=
    (hWindow m hm).2.2.1.1.1
  have hν (m : ℕ) (hm : m ≤ s.n) : ν m mass ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    (hWindow m hm).2.2.1.2.1
  have hEven (m : ℕ) : Even (levelSide Q b M m) := hQ.2.2.1.mul_right _
  have hTerminal : (sqNorm (levelLaw b Q M mass g s.n) (wave 0)).toReal ≤ k⁻¹ :=
    exports_terminal_wave_bound hBL (hReg s.n le_rfl) hc.le hk hgap
      (hConvex (hEven _) s.n _ _ (hWindow s.n le_rfl).2.1
        _ (hν s.n le_rfl) _ (ht s.n le_rfl) _ (by positivity [(hmG s.n le_rfl).1.le])
        (hFitEstimate s.n le_rfl)) 0
  have hLevels (m : ℕ) (hm : m ≤ s.n) := by
    have hw := hWindow m hm
    have hrm : |r m mass| ≤ K' * gc m mass ^ 2 := by simpa only [add_zero] using hw.2.2.2.2.2.2.2
    obtain ⟨hCov, hExpn⟩ := hExpand (hEven m) m _ _ _ _ _ hw.2.2.1
      (hmG m hm).1 ((hGe m hm).trans hε₁) hw.2.2.2.1 hrm
    have ht' : s.sched m ∈ Set.Ioc (0 : ℝ) 1 := ⟨(ht m hm).1, (ht m hm).2.trans hθ.2⟩
    exact hLev hAlias hb ho (hEven m) m (hν m hm) ht' ⟨(hmG m hm).1, hGlev m hm⟩
      (exports_zero_mode_weight s hQ hm) hCov (hReg m hm) ((hD b Q M mass g hg).2.2.1 m (hm.trans s.n_le))
      (fun x p hh => (hMoments p hh).1 m hm x) (hrow (hEven m) m _ _ (hν m hm) ht')
      (hExpn 2 (by norm_num) (by norm_num)) (hExpn 4 (by norm_num) (by norm_num))
      (hWick (hEven m) m _ _ (hν m hm) ht') (hOddEstimate m hm)
      (exports_zero_wave_stop_bound hChain hp hg hθ.2 s hm hMoments hTerminal).2
      (fun j hj => exports_level_wave_nonzero_bound hChain hp hIR hg ho hb hQ.2.2.1 hm (hm.trans s.n_le) hMoments hj)
  have hsiteLevel (m : ℕ) (hm : m ≤ s.n) (x : TorusSite (levelSide Q b M m)) :
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m) := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact ((hMoments 2 le_rfl).1 m hm x).trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply x).aestronglyMeasurable
  have hsiteSpin (x : TorusSite (levelSide Q b M 0)) :
      MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g) := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact ((hMoments 2 le_rfl).2 x).trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply x).aestronglyMeasurable
  have hRealInv (m : ℕ) (hm : m ≤ s.n) (j : TorusSite (levelSide Q b M m)) :
      let V := (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal
      V⁻¹ ≤ ((convSymbol (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m)) j)⁻¹).re +
        Blev * gc m mass ^ 2 := by
    intro V
    have hh := (hLevels m hm j).2.2.2.1
    have hR := Complex.re_le_norm ((V : ℂ)⁻¹ -
      (convSymbol (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m)) j)⁻¹)
    change ‖(V : ℂ)⁻¹ - (convSymbol (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m)) j)⁻¹‖ ≤ _ at hh
    have hh' := hR.trans hh
    simp only [← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re] at hh'
    linarith only [hh']
  have hBare (p : TorusSite (levelSide Q b M 0)) :
      ((sqNorm (spinLaw b Q M mass g) (wave p)).toReal)⁻¹ ≤ A := by
    have hpos := (hLevels 0 (Nat.zero_le _) p).2.1
    have hLp : MemLp (wave p) 2 (levelLaw b Q M mass g 0) := (hLevels 0 (Nat.zero_le _) p).1
    have hfin : sqNorm (levelLaw b Q M mass g 0) (wave p) ≠ ⊤ := by
      rw [exports_sqNorm_eq_lpNorm_sq hLp]
      exact ENNReal.ofReal_ne_top
    have ht' : s.sched 0 ∈ Set.Ioc (0 : ℝ) 1 := ⟨(ht 0 (Nat.zero_le _)).1, (ht 0 (Nat.zero_le _)).2.trans hθ.2⟩
    obtain ⟨ha, ha'⟩ := exports_reference_zero_inverse_le hAlias hb ho (hEven 0) (hν 0 (Nat.zero_le _)) ht' p
    have hi := hRealInv 0 (Nat.zero_le _) p
    rw [ha, Complex.ofReal_re] at hi
    have hh := exports_spin_uniform_inverse hChain hg hsiteSpin (hsiteLevel 0 (Nat.zero_le _)) p
      (ENNReal.toReal_pos hpos.ne' hfin) (by linarith only [hi, ha', hsmallG 0 (Nat.zero_le _)])
    exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRetained (m : ℕ) (hm : m ≤ s.n) (j : TorusSite (levelSide Q b M m)) :
      let V := (sqNorm (levelLaw b Q M mass g m) (wave j)).toReal
      0 < V ∧ V⁻¹ ≤ A * (omegaSymbol (torusMomentum j) + s.sched m + ε ^ 2) := by
    intro V
    have hp := hLevels m hm j
    have hLp : MemLp (wave j) 2 (levelLaw b Q M mass g m) := hp.1
    refine ⟨ENNReal.toReal_pos hp.2.1.ne' (by rw [exports_sqNorm_eq_lpNorm_sq hLp]; exact ENNReal.ofReal_ne_top), ?_⟩
    have ht' : s.sched m ∈ Set.Ioc (0 : ℝ) 1 := ⟨(ht m hm).1, (ht m hm).2.trans hθ.2⟩
    have h := exports_reference_symbol hAlias hb ho (hEven m) m (hν m hm) ht' j
    have hh := hRealInv m hm j
    rw [h.1, ← Complex.ofReal_inv, Complex.ofReal_re] at hh
    let δ := omegaSymbol (torusMomentum j) + s.sched m
    have hδ : 0 < δ := add_pos_of_nonneg_of_pos
      ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm j ^ 2).trans (exports_omega_bounds j).1) ht'.1
    have hPrec := inv_anti₀ (div_pos (by norm_num : (0 : ℝ) < 1 / 3072) hδ) h.2.2.2.1
    rw [inv_div] at hPrec
    have hA₁ : (3072 : ℝ) ≤ A := le_max_left _ _
    have hA₂ : Blev ≤ A := (le_max_left _ _).trans (le_max_right _ _)
    exact hh.trans (by
      have hI := mul_le_mul_of_nonneg_right hA₁ hδ.le
      have hJ := mul_le_mul hA₂ (pow_le_pow_left₀ (hmG m hm).1.le (hGe m hm) 2) (sq_nonneg _) hA.le
      have hprec : ((convSymbol (refCov b m (levelSide Q b M m) (ν m mass) (s.sched m)) j).re)⁻¹ ≤ 3072 * δ :=
        hPrec.trans_eq (by ring)
      change _ ≤ A * (δ + ε ^ 2)
      nlinarith only [hprec, hI, hJ])
  refine ⟨?_, ?_⟩
  · intro m hm j
    obtain ⟨hY, hp', hM, hI, hW, hG⟩ := hLevels m hm j
    have hb' : Blev ≤ B := le_max_left _ _
    exact ⟨hY, hp', hM.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)) 2)),
      hI.trans (mul_le_mul_of_nonneg_right hb' (sq_nonneg _)),
      hW.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hBlev.le hb' 2)),
      hG.trans (pow_le_pow_left₀ (by positivity [(hmG m hm).1.le])
        (mul_le_mul_of_nonneg_right hb' (hmG m hm).1.le) 2)⟩
  · intro p
    have hXp := (exports_memLp_waves_of_moments (m := 0) (Nat.zero_le s.n) hMoments).2 p
    have hXpos := exports_sqNorm_wave_pos (hD b Q M mass g hg).1 p
    have hF := hSpin hg hmass hMom.le hOdd hMoments p hXp hXpos (fun F hF => (hOddEstimate 0 (Nat.zero_le _) p _ F hF).2)
    have hV := exports_spin_variance_lower hChain hp hIR hg hQ.2.2.1 hA.le hε hε₁ hsmall s hMoments hBare hRetained p
    exact ⟨hXp, hXpos,
      hF.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hg.le) 2)),
      hV.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (add_nonneg ((by positivity : 0 ≤ 4 / Real.pi ^ 2 * momNorm p ^ 2).trans (exports_omega_bounds p).1)
          (s.sched_pos 0).le))⟩

end Phi44.Proofs
