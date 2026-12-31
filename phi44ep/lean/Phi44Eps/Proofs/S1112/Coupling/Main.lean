module

public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1112.Coupling.Constants
import Phi44Eps.Proofs.S1112.Coupling.Law
import Phi44Eps.Proofs.S1112.Coupling.StarLimit
import Phi44Eps.Proofs.S1112.Innovation.Main
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# The coupling of the observations

Paper `paper/phi44eps.tex`, lines 3957–4056. `ObservationCoupling.Stmt` follows from the rate of Proposition 10.2 and the convergence of the functionals of Lemma 10.3. Both observations are limits of iterates driven by noises on one
probability space; the iterates differ by at most `C_b 𝓔_R` in `L^b`, uniformly in the number of steps (`exists_compare`), and this passes to the limits (`limit_bound`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ObsCoupling

/-- A bound that is uniform in the number of steps passes to the limits. -/
private theorem limit_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : ℝ} (hb : 1 ≤ b) {p : ℕ} (hp : b ≤ p) {X Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z) {A B D : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (h1 : ∀ n, nm P b (fun ω => ‖X (n + 1) ω - X n ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * A)
    (h2 : ∀ n, nm P b (fun ω => ‖X n ω - Y n ω‖ₑ) ≤ D) (h3 : ∀ n, nm P p (fun ω => ‖Y (n + 1) ω - Z ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * B) :
    nm P b (fun ω => ‖limR X ω - Z ω‖ₑ) ≤ D := by
  have hL := measurable_limR hX
  have key (n : ℕ) : nm P b (fun ω => ‖limR X ω - Z ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * (4 * A) + (D + ENNReal.ofReal (3 / 4) ^ n * B) := by
    have e1 := (limR_spec hb hX hA h1).2 (n + 1)
    have e2 : ENNReal.ofReal (3 / 4) ^ (n + 1) * (4 * A) ≤ ENNReal.ofReal (3 / 4) ^ n * (4 * A) :=
      mul_le_mul_left (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.2 (by norm_num)) n.le_succ) _
    have e3 := (nm_le_nm (P := P) (one_pos.trans_le hb) hp ((hY (n + 1)).sub hZ).enorm).trans (h3 n)
    exact nm_tri hb hL (hX (n + 1)) hZ (e1.trans e2) (nm_tri hb (hX (n + 1)) (hY (n + 1)) hZ (h2 (n + 1)) e3)
  have hq : Tendsto (fun n : ℕ => ENNReal.ofReal (3 / 4) ^ n) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.2 (by norm_num))
  have t1 := ENNReal.Tendsto.mul_const (b := 4 * A) hq (.inr (ENNReal.mul_ne_top (by simp) hA))
  have t2 := ENNReal.Tendsto.mul_const (b := B) hq (.inr hB)
  have t3 := t1.add ((tendsto_const_nhds (x := D)).add t2)
  rw [zero_mul, zero_mul, zero_add, add_zero] at t3
  exact ge_of_tendsto' t3 key

private theorem amp_nonneg (h : Space → ℝ) (a : Space) : 0 ≤ c2Amplitude h a :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => div_nonneg (abs_nonneg _) (by positivity)

/-- From `L^b` norms to the integrals of the statement. -/
private theorem lintegral_abs_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : ℝ} (hb : 1 ≤ b) {X : Ω → ℝ} {D : ℝ≥0∞} (hD : D ≠ ⊤) {L : ℝ} (hL : 0 ≤ L) (h : nm P b (fun ω => ‖X ω‖ₑ) ≤ D * ENNReal.ofReal L) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ b) ∂P ≤ ENNReal.ofReal (D.toReal ^ b * L ^ b) := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have h1 := lintegral_rpow_le hb0 h
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (h1.trans_eq ?_)
  · rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hb0.le, ← Real.enorm_eq_ofReal_abs]
  · rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_rpow_of_nonneg (by positivity) hb0.le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.mul_rpow ENNReal.toReal_nonneg hL]

end ObsCoupling

open ObsCoupling

/-- **The coupling of the observations** (`Phi44Eps.ObservationCoupling.Stmt`), from Proposition 10.2 and Lemma 10.3. -/
theorem observationCoupling_of (h1 : Phi44Eps.FixedPointRate.Stmt) (h2 : Phi44Eps.FixedPointLimits.partLipschitz.Stmt) (_h3 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.ObservationCoupling.Stmt := by
  obtain ⟨Ca, c₀, R₀, hCa, hc₀, hR₀, hpar⟩ := exists_params h1 h2
  obtain ⟨K, Cb, hK, hCb, hnoise⟩ := exists_noises
  obtain ⟨C₁, hC₁, hstar⟩ := exists_star_limit
  obtain ⟨C₂, hC₂, hcomp⟩ := exists_compare
  obtain ⟨A, ε₁, hε₁, hmom⟩ := exists_nm_scaled_le
  obtain ⟨ε₂, hε₂, hinn⟩ := observationInnovation
  -- the constants
  let p : ℝ → ℕ := fun b => max 4 ⌈80 * b⌉₊
  let D : ℝ → ℝ≥0∞ := fun b => 4 * (Cb b + C₂ * (1 + ENNReal.ofReal Ca) * (1 + C₂ * K (p b)) ^ 80)
  let E : ℝ → ℝ≥0∞ := fun b => C₁ * K (p b)
  have hD (b : ℝ) : D b ≠ ⊤ := by
    have := hCb b
    have := hK (p b)
    simp only [D]
    finiteness
  have hE (b : ℝ) : E b ≠ ⊤ := ENNReal.mul_ne_top hC₁ (hK _)
  have hp4 (b : ℝ) : 4 ≤ p b := le_max_left _ _
  have hp80 (b : ℝ) : 80 * b ≤ p b := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  refine ⟨fun b => (D b).toReal ^ b + (E b).toReal ^ b, c₀, R₀, hc₀, one_pos.trans_le hR₀, fun c₁ hc Rstar hRs => ?_⟩
  obtain ⟨ε₃, hε₃, hpar⟩ := hpar c₁ hc Rstar hRs
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨e1, e2, e3⟩ : ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃ := by simpa only [lt_min_iff] using hlt
  obtain ⟨hS, hpar⟩ := hpar ε h0 e3
  obtain ⟨Ω, _, P, N, hP, hN, hlat⟩ := hnoise hS.small'
  obtain ⟨η, hη, hamp, hηlim⟩ := hstar hS hN
  refine ⟨Ω, _, P, η, hP, hη, hamp.ae_source (ENNReal.mul_ne_top hC₁ (hK 4)), fun b hb x => ?_, fun g hg R hR => ?_⟩
  · -- the moments of the amplitude
    obtain ⟨W, w1, w2, w3⟩ := hamp x
    have hb0 : 0 < b := one_pos.trans_le hb
    have a1 : nm P b (fun ω => ‖c2Amplitude (η ω) x‖ₑ) ≤ E b * ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, mul_one]
      refine (nm_mono_ae hb0 (w3.mono fun ω hω => ?_)).trans ((nm_le_nm hb0 (by linarith [hp80 b]) w1).trans (w2 _ (hp4 b)))
      rw [Real.enorm_eq_ofReal (amp_nonneg _ _)]
      exact BackPath.c2Amplitude_le hω.2
    have a2 := lintegral_abs_le hb (hE b) zero_le_one a1
    simp only [abs_of_nonneg (amp_nonneg _ _), Real.one_rpow, mul_one] at a2
    exact a2.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (Real.rpow_nonneg ENNReal.toReal_nonneg _)))
  · obtain ⟨hL, hRL, hrate⟩ := hpar g hg R hR
    obtain ⟨N', hN', hNN⟩ := hlat R hL.one_le
    have hR0 : 0 < R := one_pos.trans_le hL.one_le
    set L := lateError c₁ Rstar ε g R with hLd
    have hL0 : 0 ≤ L := (inv_nonneg.2 hR0.le).trans hRL
    -- the moments of the noise on the lattice
    let M : ℝ → ℝ≥0∞ := fun b => Cb b * ENNReal.ofReal R⁻¹ + upM K b
    have hMt (b : ℝ) (_ : 1 ≤ b) : M b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hCb b) ENNReal.ofReal_ne_top, hK _⟩
    have hM (b : ℝ) (hb : 1 ≤ b) : NmLe P b N' (M b) := fun l hl x => by
      have a1 := nmLe_of_amp hN.meas hN.amp hb l hl (scaledSite R x)
      have a2 := nm_tri (Z := fun _ => 0) hb (hN'.meas.pt l x) (hN.meas.pt l (scaledSite R x)) measurable_const (hNN b hb l hl x) (B := upM K b) (by simpa only [sub_zero] using a1)
      simpa only [sub_zero] using a2
    let X : Site → ℕ → Ω → ℝ := fun x n ω => iter (bexp ε) (latB ε g (criticalMass ε g) R) N' n 1 ω x
    have hX (x : Site) (n : ℕ) : Measurable (X x n) := (JM.iter (dm_latB Ω hL) hN'.meas n).pt 1 x
    refine ⟨fun ω x => (R ^ bexp ε)⁻¹ * limR (X x) ω, Measurable.of_eval fun x => (measurable_limR (hX x)).const_mul _, fun Ω' _ P' φ H ch => ?_, fun b hb y => ?_⟩
    · exact map_solution hL ch ENNReal.ofReal_ne_top (hmom ε h0 e1 g hg ch R hL.one_le) hN' hMt hM (hinn ε h0 e2 g hg Ω' P' φ H ch).2
    · have a1 (n : ℕ) := (drift_lat (P := P) hL).nm_iter_sub_le (bexp_pos hS.small.1) (kap_div_le hS.small) hN'.meas (keeps_lat hL hN'.meas hMt hM) hMt hM hb n 1 le_rfl y
      have a2 (n : ℕ) := hcomp hS hL hCa hRL hrate hN hN'.meas hMt hM hb (hp4 b) (hp80 b) (hNN b hb) n 1 le_rfl y
      have a3 (n : ℕ) := hηlim n (p b) (hp4 b) (scaledSite R y)
      have a4 := limit_bound (P := P) hb (p := p b) (by linarith [hp80 b]) (hX y) (Y := fun n ω => iter (bexp ε) (starB ε) N n 1 ω (scaledSite R y)) (fun n => (JM.iter (dm_starB hS) hN.meas n).pt 1 _) (hη _)
        (ENNReal.mul_ne_top (by simp) (hMt b hb)) (hE b) a1 a2 a3
      have a5 : 4 * (Cb b * ENNReal.ofReal R⁻¹ + C₂ * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + C₂ * K (p b)) ^ 80) ≤ D b * ENNReal.ofReal L := by
        calc _ ≤ 4 * (Cb b * ENNReal.ofReal L + C₂ * (1 + ENNReal.ofReal Ca) * ENNReal.ofReal L * (1 + C₂ * K (p b)) ^ 80) := by gcongr
          _ = _ := by simp only [D]; ring
      have a6 := lintegral_abs_le hb (hD b) hL0 (a4.trans a5)
      have a7 : R ^ ((3 + alphaExp ε) / 2) ≠ 0 := (Real.rpow_pos_of_pos hR0 _).ne'
      simp only [bexp, mul_inv_cancel_left₀ a7]
      refine a6.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0 _)))
      exact le_add_of_nonneg_right (Real.rpow_nonneg ENNReal.toReal_nonneg _)

end Phi44Eps.Proofs
