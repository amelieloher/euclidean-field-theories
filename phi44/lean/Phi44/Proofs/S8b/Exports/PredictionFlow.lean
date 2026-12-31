module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Defs.S12.Chain
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Proofs.S8b.Exports.WaveBounds
import Phi44.Proofs.S8b.Exports.PredictionAdvance
import Phi44.Proofs.S8b.Exports.PredictionCoefficientBounds
import Phi44.Proofs.S8b.Exports.PredictionIteration
import Phi44.Proofs.S8b.Exports.PredictionLocal
import Phi44.Proofs.S8b.Exports.StoppedRates
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.GradientNorm
import Phi44.Proofs.S8b.Exports.SiteObservable
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! Prediction at every retained level of a tuned flow,
paper lines 2666–2690. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal ContDiff

private theorem exports_foldMomentum_self {N : ℕ} [NeZero N] (p : TorusSite N) :
    (foldMomentum p : TorusSite N) = p := by
  funext i
  exact ZMod.cast_id N (p i)

private theorem exports_prediction_growth_factor {b : ℕ} [NeZero b]
    {K CG W L B Q S g gm : ℝ} (hCG : CG ≤ K / 2)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (hgm : 0 < gm) (hg : gm ≤ 2 * g)
    (hg' : g ≤ K / (8 * b * (1 + S + W * (L + B * Q)))) :
    CG / b + S * gm + W * gm * (L + B * Q) ≤ 3 * K / (4 * b) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  let a := S + W * (L + B * Q)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hsmall : g ≤ K / (8 * b * (1 + a)) := by simpa only [a, add_assoc] using hg'
  have h := (le_div_iff₀ (by positivity : 0 < 8 * (b : ℝ) * (1 + a))).mp hsmall
  have hg₀ : 0 ≤ g := by linarith only [hg, hgm]
  have ha' : a * gm * (4 * b) ≤ K := by
    calc
      _ ≤ a * (2 * g) * (4 * b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg ha) (by positivity)
      _ ≤ g * (8 * b * (1 + a)) := by nlinarith only [mul_nonneg hg₀ hb.le]
      _ ≤ K := h
  have hD := (le_div_iff₀ (by positivity : 0 < 4 * (b : ℝ))).mpr ha'
  have hG := div_le_div_of_nonneg_right hCG hb.le
  calc
    _ = CG / b + a * gm := by dsimp only [a]; ring
    _ ≤ (K / 2) / b + K / (4 * b) := add_le_add hG hD
    _ = _ := by ring

/-- Assemble the third-derivative and projection estimates in (S5)
using the running couplings and the bounds on the wave variances. -/
public theorem exports_flow_prediction_bounds
    (hD : FlowDomain.Stmt) (hI : WavePredictionIntegrable.Stmt)
    (hObs : ObservationPosterior.Stmt) (hChain : LevelLawChain.Stmt)
    (hpw : GaussianReference.planeWave.Stmt) (hIR : InfraredBound.Stmt)
    (hs : FirstObservationPosterior.site.Stmt)
    {b Q : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q)
    {ρ θ K₀ CG B A Cmom Codd Cstep Cwave c C : ℝ}
    (hρ : 0 < ρ) (hθ : θ ≤ 1) (hK : 1 ≤ K₀) (hKb : 3 * K₀ ≤ (b : ℝ) ^ 2)
    (hCGK : CG ≤ K₀ / 2)
    (hB : 0 < B) (hA : 0 ≤ A) (hMom : 0 < Cmom) (hOdd : 0 < Codd)
    (hSt : 0 < Cstep) (hW : 0 < Cwave) (hc : 0 < c) (hC : 0 < C) :
    ∃ B' > (0 : ℝ), ∃ g₀ > (0 : ℝ), ∀ (g : ℝ), 0 < g → g ≤ g₀ →
    ∀ (M : ℕ) (s : Stop b θ M) (mass : ℝ), -60 ≤ mass →
    ∀ gm : ℕ → ℝ, SubGaussianMoments b Q M Cmom mass g s.n →
    (∀ m ≤ s.n, 0 < gm m ∧ gm m ≤ 2 * g ∧ c / (g⁻¹ + m) ≤ gm m ∧ gm m ≤ C / (g⁻¹ + m)) →
    (∀ m < s.n, |gm (m + 1) / gm m - 1| ≤ C * gm m) →
    (∀ m ≤ s.n, IsRegularEnergy (flowEnergy b Q M mass g m)) →
    (∀ m ≤ s.n, ∀ j : TorusSite (levelSide Q b M m),
      let μ := levelLaw b Q M mass g m
      let Y := wave j
      MemLp Y 2 μ ∧ 0 < (sqNorm μ Y).toReal ∧ (sqNorm μ Y).toReal⁻¹ ≤ A ∧
        (sqNorm μ (perpPart μ Y (generator (flowEnergy b Q M mass g m) Y))).toReal ≤ (B * gm m) ^ 2) →
    (∀ p : TorusSite (levelSide Q b M 0),
      let μ := spinLaw b Q M mass g
      let X := wave p
      0 < (sqNorm μ X).toReal ∧ (sqNorm μ X).toReal⁻¹ ≤ B * (omegaSymbol (torusMomentum p) + s.sched 0)) →
    (∀ m ≤ s.n, ∀ j K F, IsOddObservable j (ρ / 2) 1 K F →
      MemLp F 2 (levelLaw b Q M mass g m) ∧
        sqNorm (levelLaw b Q M mass g m) (perpPart (levelLaw b Q M mass g m) (wave j) F) ≤
          ENNReal.ofReal ((Codd * K) ^ 2)) →
    (∀ m < s.n, ∀ q : TorusSite (b * levelSide Q b M (m + 1)),
      ∀ K F, IsOddObservable q (ρ / 2) 1 K F → fderiv ℝ F 0 = 0 →
      let H := stepEnergy b Q M mass g m
      (∀ φ, Integrable F (conditionalLaw b H φ)) ∧
        IsOddObservable (foldMomentum q : TorusSite (levelSide Q b M (m + 1))) (ρ / 2) 1
          ((CG / b + Cstep * gm m) * K) (condExpStep b H F)) →
    (∀ m < s.n, ∀ q : TorusSite (b * levelSide Q b M (m + 1)),
      let H := stepEnergy b Q M mass g m
      IsRegularEnergy H ∧ ContDiff ℝ ∞ (condExpStep b H (wave q)) ∧
        ∀ φ xs, ‖derivEntryC 3 (condExpStep b H (wave q)) φ xs‖ ≤
          Cwave * gm m * (((b * levelSide Q b M (m + 1) : ℕ) : ℝ) ^ 2)⁻¹ *
            envGrowth (2 * ρ) 1 xs φ) →
    ∀ m ≤ s.n, ∀ p : TorusSite (levelSide Q b M 0),
      let μ := levelLaw b Q M mass g m
      let U := predictionPerp b Q M mass g m p
      MemLp (predict b Q M mass g (wave p) m) 2 μ ∧ ContDiff ℝ 3 U ∧
      (((b : ℝ) ^ m * momNorm p ≤ 2) →
        sqNorm μ U ≤ ENNReal.ofReal ((B' * (b : ℝ) ^ m * gm m) ^ 2)) ∧
      (p ≠ 0 → momentumLevel b (momNorm p) ≤ m →
        let i := momentumLevel b (momNorm p)
        let bound := B' * gm i * (K₀ / b) ^ (m - i) *
          Real.sqrt (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
        sqNorm μ U ≤ ENNReal.ofReal (bound ^ 2) ∧
        sqNormField μ (classicalGrad U) ≤ ENNReal.ofReal (bound ^ 2) ∧
        ∀ φ xs, ‖derivEntryC 3 U φ xs‖ ≤
          bound * ((levelSide Q b M m : ℝ) ^ 2)⁻¹ * envGrowth (ρ / 2) 1 xs φ) := by
  have hK₀ : 0 < K₀ := zero_lt_one.trans_le hK
  obtain ⟨Cbase, hBase, hSeed⟩ := exports_predict_zero_isOddObservable hs
  let E := (2 * Real.exp (6 ^ 2 / (4 * Cmom ^ 2 * Real.exp 1)⁻¹)) ^ (1 / 2 : ℝ)
  let L := coerciveExpMass (ρ / 2) ^ 4 * (3 * E)
  have hL : 0 ≤ L := by dsimp only [L, E]; positivity
  let D := max (Cbase / c) (Real.sqrt (17 * B))
  let T := Cwave * max 32 (4 * Real.pi * A)
  have hD₀ : 0 ≤ D := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hT : 0 ≤ T := mul_nonneg hW.le ((by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _))
  obtain ⟨J, hJ, hIter⟩ := exports_prediction_iterate (show 2 ≤ b by omega) hK hKb hT
    (div_nonneg hC.le hc.le) hD₀
  let M₀ := max 1 (max Codd (4 * L + 2 * B * Codd))
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  let g₀ := min (1 / 2) (min (1 / (4 * C))
    (K₀ / (8 * b * (1 + Cstep + Cwave * (L + B * Codd)))))
  have hg₀ : 0 < g₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨M₀ * J, mul_pos hM₀ hJ, g₀, hg₀, ?_⟩
  intro g hg hg₀' M s mass hmMass gm hMoments hCoupling hAdjacent hReg hLevel hSpin hOdd' hStep hWave m hm p
  let X := (sqNorm (spinLaw b Q M mass g) (wave p)).toReal
  let j (k : ℕ) : TorusSite (levelSide Q b M k) := foldMomentum p
  let F (k : ℕ) := predict b Q M mass g (wave p) k
  let cb (k : ℕ) := l2Inner (levelLaw b Q M mass g k) (wave (j k)) (F k) /
    ((sqNorm (levelLaw b Q M mass g k) (wave (j k))).toReal : ℂ)
  let a := 3 * K₀ / (4 * b)
  let u : ℕ → ℝ := Nat.rec (Cbase * g) fun k w => a * w + Cwave * gm k * ‖cb k‖
  have hu0 : u 0 = Cbase * g := rfl
  have hu' (k : ℕ) : u (k + 1) = a * u k + Cwave * gm k * ‖cb k‖ := rfl
  have hgm (k : ℕ) (hk : k ≤ s.n) : 0 < gm k := (hCoupling k hk).1
  have hu (k : ℕ) (hk : k ≤ s.n) : 0 ≤ u k := by
    induction k with
    | zero => rw [hu0]; positivity
    | succ k ih => rw [hu']; have := ih (by omega); have := (hgm k (by omega)).le; positivity
  have hgHalf : 2 * g ≤ 1 := by linarith only [hg₀'.trans (min_le_left _ _)]
  have hLocal (k : ℕ) (hk : k ≤ s.n) (hF : IsOddObservable (j k) (ρ / 2) 1 (u k) (F k)) :=
    exports_prediction_local (hReg k hk) ((hD b Q M mass g hg).2.2.1 k (hk.trans s.n_le))
      (half_pos hρ) (hu k hk) hMom hOdd.le hB.le (j k) (F k) hF
      (fun x z hz => (hMoments z hz).1 k hk x) (hLevel k hk (j k)).1 (hOdd' k hk (j k))
      ((hLevel k hk (j k)).2.2.2.trans (pow_le_pow_left₀ (by positivity [(hgm k hk).le])
        (mul_le_of_le_one_right hB.le ((hCoupling k hk).2.1.trans hgHalf)) 2))
  have hProp (k : ℕ) (hk : k ≤ s.n) : IsOddObservable (j k) (ρ / 2) 1 (u k) (F k) := by
    induction k with
    | zero => simpa only [j, F, hu0, exports_foldMomentum_self] using hSeed b Q M mass hmMass g hg p (ρ / 2)
    | succ k ih =>
      have hk' : k < s.n := by omega
      have hkM : k + 1 ≤ M := hk.trans s.n_le
      obtain ⟨z, U, hz, hU₀, hU, hcoef, _⟩ := hLocal k hk'.le (ih hk'.le)
      have hW' := hWave k hk' (castSite (levelSide_succ Q b M k hkM) (j k))
      have h := exports_prediction_advance hρ (mul_nonneg hW.le (hgm k hk'.le).le) k hkM p
        z U hz hU hU₀ hW'.1 ((hI b Q M mass g hg p).2 k hkM) (hStep k hk' _ _) hW'.2.1 hW'.2.2
      have hle := exports_prediction_growth_factor (b := b) hCGK hW.le hL hB.le hOdd.le hSt.le
        (hgm k hk'.le) (hCoupling k hk'.le).2.1
        (hg₀'.trans ((min_le_right _ _).trans (min_le_right _ _)))
      apply exports_odd_observable_mono h
      rw [hu']
      have hcoef' : ‖z‖ ≤ ‖cb k‖ + (L + B * Codd) * u k := hcoef
      calc
        _ ≤ ((CG / b + Cstep * gm k) * u k) + (‖cb k‖ + (L + B * Codd) * u k) * (Cwave * gm k) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hcoef' (by positivity [(hgm k hk'.le).le])) _
        _ = (CG / b + Cstep * gm k + Cwave * gm k * (L + B * Codd)) * u k + Cwave * gm k * ‖cb k‖ := by ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hle (hu k hk'.le)) _
  have hcoef (k : ℕ) (hk : k ≤ s.n) :=
    exports_prediction_coefficient_bounds hD hObs hChain hpw hIR hg ho hb (hQ.mul_right _) hk
      (hk.trans s.n_le) hMoments hA p (hLevel k hk (j k)).1 (hOdd' k hk (j k) (u k) (F k) (hProp k hk)).1
      (hLevel k hk (j k)).2.1 (hLevel k hk (j k)).2.2.1
  have hsmall : u 0 ≤ D * gm 0 := by
    have hh := (hCoupling 0 (Nat.zero_le _)).2.2.1
    rw [Nat.cast_zero, add_zero, div_inv_eq_mul] at hh
    calc
      _ = (Cbase / c) * (c * g) := by rw [hu0]; field_simp
      _ ≤ D * gm 0 := mul_le_mul (le_max_left _ _) hh (by positivity) hD₀
  have hstep (k : ℕ) (hk : k < s.n) : gm k / 2 ≤ gm (k + 1) := by
    apply exports_coupling_adjacent (hgm k hk.le) _ (hAdjacent k hk)
    have hsmallg := hg₀'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp hsmallg
    have hgk := mul_le_mul_of_nonneg_left (hCoupling k hk.le).2.1 hC.le
    linarith only [hh, hgk]
  have hmono (k : ℕ) (hk : k ≤ s.n) (l : ℕ) (hl : l ≤ s.n) (hkl : k ≤ l) : gm l ≤ C / c * gm k :=
    exports_coupling_ratio hg hc hC.le hkl (hCoupling k hk).2.2.1 (hCoupling l hl).2.2.2
  have hEarly (k : ℕ) (hk : k < s.n) (hp : (b : ℝ) ^ k * momNorm p ≤ 2) :
      u (k + 1) ≤ a * u k + T * (b : ℝ) ^ k * gm k := by
    have h := (hcoef k hk.le).1 hp
    change ‖cb k‖ ≤ _ at h
    rw [hu']
    refine add_le_add_right ?_ _
    calc
      _ ≤ Cwave * gm k * (32 * (b : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hW.le (hgm k hk.le).le)
      _ = Cwave * 32 * (b : ℝ) ^ k * gm k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hW.le) (by positivity))
        (hgm k hk.le).le
  have hLate (k : ℕ) (hk : k < s.n) (hp : 0 < momNorm p) :
      u (k + 1) ≤ a * u k + T * gm k * Real.sqrt X * (((b : ℝ) ^ k * momNorm p)⁻¹) ^ 2 := by
    have hp' : p ≠ 0 := by
      intro he
      simp [he, momNorm, ZMod.valMinAbs_zero] at hp
    have h := (hcoef k hk.le).2 hp'
    change ‖cb k‖ ≤ _ at h
    rw [hu']
    refine add_le_add_right ?_ _
    calc
      _ ≤ Cwave * gm k * ((4 * Real.pi * A) * Real.sqrt X * (((b : ℝ) ^ k * momNorm p)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hW.le (hgm k hk.le).le)
      _ = Cwave * (4 * Real.pi * A) * gm k * Real.sqrt X * (((b : ℝ) ^ k * momNorm p)⁻¹) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hW.le) (hgm k hk.le).le)
          (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hp0 (h : 0 < momNorm p) : p ≠ 0 := by
    intro he
    simp [he, momNorm, ZMod.valMinAbs_zero] at h
  have hsize (h : 0 < momNorm p) (hi : momentumLevel b (momNorm p) ≤ s.n) :
      (b : ℝ) ^ momentumLevel b (momNorm p) ≤ D * Real.sqrt X :=
    (exports_wavelength_spin_norm s hθ hB.le (hSpin p).1 p (hp0 h) hi (hSpin p).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨hnear, hfar⟩ := hIter s.n (show 0 ≤ momNorm p from Real.sqrt_nonneg _) (Real.sqrt_nonneg X) u gm
    (fun k hk => (hgm k hk).le) hsmall hstep hmono hEarly hLate hsize
  obtain ⟨_, _, _, _, _, _, hF, hSmooth, hNorm, hGrad, hThird⟩ := hLocal m hm (hProp m hm)
  refine ⟨hF, hSmooth.of_le (by simp), ?_, ?_⟩
  · intro hp
    refine hNorm.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [hu m hm]) ?_ 2))
    calc
      _ ≤ M₀ * (J * (b : ℝ) ^ m * gm m) :=
        mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (hnear m hm hp) (hu m hm) hM₀.le
      _ = _ := by ring
  · intro hp hi
    let i := momentumLevel b (momNorm p)
    let w := J * gm i * (K₀ / b) ^ (m - i) * Real.sqrt X
    have hw : u m ≤ w := hfar m hm (momNorm_pos hp) hi
    have hw' : 0 ≤ w := (hu m hm).trans hw
    have hle (z : ℝ) (hz : z ≤ M₀) : z * u m ≤ M₀ * w :=
      mul_le_mul hz hw (hu m hm) hM₀.le
    have he : M₀ * w = M₀ * J * gm i * (K₀ / b) ^ (m - i) * Real.sqrt X := by dsimp only [w]; ring
    refine ⟨hNorm.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [hu m hm])
      ((hle _ ((le_max_left _ _).trans (le_max_right _ _))).trans_eq he) 2)),
      hGrad.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity [hu m hm])
        ((hle _ ((le_max_right _ _).trans (le_max_right _ _))).trans_eq he) 2)), ?_⟩
    intro φ xs
    refine (hThird φ xs).trans ?_
    have hEnv : 0 ≤ envGrowth (ρ / 2) 1 xs φ := by
      unfold envGrowth
      exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
    have hOne : u m = 1 * u m := (one_mul _).symm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((hOne.trans_le (hle _ (le_max_left _ _))).trans_eq he) (by positivity)) hEnv

end Phi44.Proofs
