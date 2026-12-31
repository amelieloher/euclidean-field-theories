module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.AveragedGradients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S1314.Source.Rough
import Phi44.Proofs.S1314.Source.LevelData
import Phi44.Proofs.S1314.Source.EntryResponse
import Phi44.Proofs.S1314.Source.Wavelength
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.TwoGrad.DepthWindow
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S1314.Mobility.Eventually

/-! Uniform tuned-wave inputs in Steps 1 and 2 of Lemma 13.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix

namespace Phi44.Proofs.Source

open MobilityAux

private theorem sqrt_bound {s : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    (h : s ≤ ENNReal.ofReal (a ^ 2)) : Real.sqrt s.toReal ≤ a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq ha)

private theorem couplings_compare {g c B a z : ℝ} (hg : 0 < g) (hc : 0 < c) (hB : 0 ≤ B)
    {i n : ℕ} (hin : i ≤ n) (ha : c / (g⁻¹ + i) ≤ a) (hz : z ≤ B / (g⁻¹ + n)) :
    z ≤ B / c * a := by
  have hi : 0 < g⁻¹ + (i : ℝ) := add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _)
  have he : g⁻¹ + (i : ℝ) ≤ g⁻¹ + (n : ℝ) :=
    add_le_add_right (Nat.cast_le.mpr hin) _
  calc
    _ ≤ B / (g⁻¹ + (n : ℝ)) := hz
    _ ≤ B / (g⁻¹ + (i : ℝ)) := div_le_div_of_nonneg_left hB hi he
    _ = (B / c) * (c / (g⁻¹ + (i : ℝ))) := by field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

private theorem block_conditioned_norm_le (hSpins : SpinsToDomain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (n : ℕ) (hn : n ≤ M) (hN : 1 < levelSide Q b M n) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
    ∀ (v : TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ),
      (∀ x, MemLp (fun φ => v φ x) 2 μ) →
      let B := Ch.spinBlockSum n hn
      let F := Ch.spinsToField n hn v
      let G := Ch.spinsToField n hn (fun φ y => ∑ x, (B y x : ℂ) * v φ x)
      (sqNormField ν G).toReal ≤ (sqNormField ν F).toReal := by
  intro Ch μ ν v hv B F G
  let f (y : TorusSite (Ch.side n)) (φ : TorusField (Ch.side 0)) := ∑ x, (B y x : ℂ) * v φ x
  have hf (y : TorusSite (Ch.side n)) : MemLp (f y) 2 μ :=
    memLp_finsetSum _ fun x _ => (hv x).const_mul _
  have hs₁ (x : TorusSite (Ch.side 0)) := hSpins b Q M mass g hg (fun φ => v φ x) (hv x) n hn
  have hs₂ (y : TorusSite (Ch.side n)) := hSpins b Q M mass g hg (f y) (hf y) n hn
  let G' (φ : TorusField (Ch.side n)) (y : TorusSite (Ch.side n)) :=
    ∑ x, (B y x : ℂ) * F φ x
  have hEq : G =ᵐ[ν] G' := by
    have h1 := ae_all_iff.mpr fun x => (hs₁ x).2
    have h2 := ae_all_iff.mpr fun y => (hs₂ y).2
    filter_upwards [h1, h2] with φ h1φ h2φ
    funext y
    change Ch.spinsTo n hn (f y) φ = ∑ x, (B y x : ℂ) * Ch.spinsTo n hn (fun ψ => v ψ x) φ
    have hh : Ch.spinsTo n hn (f y) φ = ∫ ψ, f y ψ ∂Ch.spinsLawGiven n hn φ := (h2φ y).2
    rw [hh]
    have hi (x : TorusSite (Ch.side 0)) : Integrable (fun ψ => (B y x : ℂ) * v ψ x)
        (Ch.spinsLawGiven n hn φ) := ((h1φ x).1).const_mul _
    change (∫ ψ, ∑ x, (B y x : ℂ) * v ψ x ∂Ch.spinsLawGiven n hn φ) = _
    rw [integral_finsetSum _ (fun x _ => hi x)]
    exact Finset.sum_congr rfl fun x _ => (integral_const_mul _ _).trans
      (congrArg ((B y x : ℂ) * ·) (h1φ x).2.symm)
  have he : sqNormField ν G = sqNormField ν G' :=
    lintegral_congr_ae (hEq.mono fun _ h => congrArg (fun w => ∑ y, ‖w y‖ₑ ^ 2) h)
  rw [he]
  have hB := TwoGrad.real_matrix_norm_le_one B (TwoGrad.spinBlockSum_gram_le Ch ho n hn hN)
  have hF (x : TorusSite (Ch.side 0)) : MemLp (fun φ => F φ x) 2 ν := (hs₁ x).1
  have hh : (sqNormField ν G').toReal ≤ 1 ^ 2 * (sqNormField ν F).toReal :=
    (TwoGrad.field_matrix_norm_le (μ := ν) B F hF hB).2
  simpa only [one_pow, one_mul] using hh

private theorem unit_envelope_nonneg {N : ℕ} [NeZero N] (r : ℝ)
    (xs : Fin 3 → TorusSite N) (φ : TorusField N) : 0 ≤ envGrowth r 1 xs φ := by
  unfold envGrowth
  simp only [Pi.one_apply, one_mul]
  positivity

/-- The rough prediction, averaged response, and coarse force use a
common coefficient, fixed before the coupling and all level indices. -/
public theorem tuned_source_bounds (hExports : FlowExports.Stmt) (hTune : TunedMass.Stmt)
    (hPredict : PredictEqSpinsTo.Stmt) (hIR : InfraredBound.Stmt)
    (hUp : ResponseUpToWavelength.Stmt) (hComp : ResponseComparison.Stmt) (hAvg : AveragedGradients.Stmt)
    (hSpins : SpinsToDomain.Stmt) (hChain : LevelLawChain.Stmt) (hJ : TransferMatrix.ExistsUnique.Stmt) (hW : SpinPotential.Regular.Stmt) :
    TunedSetup.Eventually fun D =>
      ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ S > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      (∃ J : Ch.LinkFamily, Ch.IsLinkFamily J) ∧
      SubGaussianMoments D.b D.Q M S (T.lam M) g M ∧
      (∀ n ≤ M, IsRegularEnergy (Ch.H n)) ∧
      ∀ k : TorusSite (D.side M), k ≠ 0 →
      let i := momentumLevel D.b (momNorm k)
      i ≤ M →
      let μ := T.gibbs M
      let X := wave k
      let x := Real.sqrt (sqNorm μ X).toReal
      let gi := T.coup M i
      let R := D.ell i
      0 < gi ∧ x ≤ C * R ∧
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily μ X (waveCoeff k) A Z G →
        let W := nonlinearResponse μ X (Z R)
        (R ^ 2)⁻¹ * x * Real.sqrt (sqNorm μ W).toReal ≤ C * gi ∧
        ∀ (n : ℕ) (hn : n ≤ M), i ≤ n →
          let ν := T.law M n
          let Y : TorusField (D.levSide M n) → ℂ := wave (foldMomentum k)
          let LY := generator (Ch.H n) Y
          let d : ℝ := (n : ℝ) - i
          let a := C * gi * (D.b : ℝ) ^ (-(1 - D.kap) * d) * x
          let U := predictionPerp D.b D.Q M (T.lam M) g n k
          let V := perpPart ν Y (Ch.spinsTo n hn X)
          let Gdiff := Ch.spinsToField n hn fun φ y =>
            ∑ t, (Ch.spinBlockSum n hn y t : ℂ) * (G R φ t - waveCoeff k t)
          (U =ᵐ[ν] V) ∧ ContDiff ℝ 3 U ∧
          sqNorm ν V ≤ ENNReal.ofReal (a ^ 2) ∧
          sqNormField ν (classicalGrad U) ≤ ENNReal.ofReal (a ^ 2) ∧
          (∀ φ xs, ‖derivEntryC 3 U φ xs‖ ≤ a / (D.levSide M n : ℝ) ^ 2 * envGrowth (ρ / 2) 1 xs φ) ∧
          IsWeakGenerator ν Y (fun _ => waveCoeff (foldMomentum k)) LY ∧
          0 < (sqNorm ν Y).toReal ∧ (Real.sqrt (sqNorm ν Y).toReal)⁻¹ ≤ B ∧
          Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal ≤ C * gi ∧
          Real.sqrt (sqNormField ν Gdiff).toReal ≤ C * gi * (D.b : ℝ) ^ (-(4 * D.kap * d)) ∧
          |blockSymbol (D.ell n) k| ≤ C * (D.b : ℝ) ^ (-d) := by
  have hAll := tunedEventually_and (roughPrediction hExports hPredict)
    (tunedEventually_and (tuned_level_data hExports hTune hChain hJ hW)
      (tunedEventually_and (wavelength_response hExports hTune hIR hUp hComp hAvg)
        (tunedEventually_and (TwoGrad.tuned_inputs hTune hExports) tunedEventually_three_le_b)))
  unfold TunedSetup.Eventually at hAll ⊢
  filter_upwards [hAll] with κ hAll
  filter_upwards [hAll] with b hB
  intro hb₀ ho
  filter_upwards [hB hb₀ ho] with θ hθ
  intro Q hQ hr
  filter_upwards [hθ Q hQ hr] with Cbar hCbar
  filter_upwards [hCbar] with K' hK
  obtain ⟨⟨ρ, hρ, P, hP, hRough⟩, ⟨S, hS, F, hF, B, hB, hLevel⟩,
    ⟨E, hE, hResp⟩, ⟨c, hc, V, hV, _, _, hTune⟩, hb⟩ := hK
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', hb₀, hQ⟩
  let : NeZero b := ⟨hb₀.ne'⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr hb₀
  let I := Real.pi * (b : ℝ) / 2
  let J := 2 * Real.pi * (b : ℝ)
  let F' := F * (V / c)
  let C := 1 + P + E + F' + I + J + E * I
  have hI : 0 < I := by dsimp [I]; positivity
  have hJ' : 0 < J := by dsimp [J]; positivity
  have hF' : 0 ≤ F' := by dsimp [F']; positivity
  have hEI : 0 ≤ E * I := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCP : P ≤ C := by dsimp only [C]; linarith only [hE, hI, hJ', hF', hEI]
  have hCE : E ≤ C := by dsimp only [C]; linarith only [hP, hI, hJ', hF', hEI]
  have hCF : F' ≤ C := by dsimp only [C]; linarith only [hP, hE, hI, hJ', hEI]
  have hCI : I ≤ C := by dsimp only [C]; linarith only [hP, hE, hJ', hF', hEI]
  have hCJ : J ≤ C := by dsimp only [C]; linarith only [hP, hE, hI, hF', hEI]
  have hCEI : E * I ≤ C := by dsimp only [C]; linarith only [hP, hE, hI, hJ', hF']
  refine ⟨ρ, hρ, C, hC, S, hS, B, hB, ?_⟩
  filter_upwards [hRough, hLevel, hResp, hTune, self_mem_nhdsWithin] with g hRough hLevel hResp hTune (hg : 0 < g)
  intro T M hM Ch
  obtain ⟨hLinks, hMom, hLevels⟩ := hLevel T M hM
  refine ⟨hLinks, hMom, fun n hn => (hLevels n hn).1, ?_⟩
  intro k hk i hi μ X x gi R
  have hgi : 0 < gi := (hLevels i hi).2.1
  have hR : 0 < R := pow_pos hbr _
  have hEven : Even (D.side M) := hr.2.2.1.mul_right _
  obtain ⟨_, hx, hSymbol⟩ := wavelength_bounds (b := b) hIR hEven (by omega) (mass := T.lam M) hg hk
  have hIell : Real.pi * (b : ℝ) * (b : ℝ) ^ i / 2 = I * R := by
    change Real.pi * (b : ℝ) * (b : ℝ) ^ i / 2 = (Real.pi * (b : ℝ) / 2) * (b : ℝ) ^ i
    ring
  have hx' : sqNorm μ X ≤ ENNReal.ofReal ((Real.pi * (b : ℝ) * (b : ℝ) ^ i / 2) ^ 2) := hx
  rw [hIell] at hx'
  have hxI : x ≤ I * R := sqrt_bound (by positivity) hx'
  refine ⟨hgi, hxI.trans (mul_le_mul_of_nonneg_right hCI hR.le), ?_⟩
  intro A Z G hFam W
  obtain ⟨hW, hG⟩ := hResp T M hM k hk hi A Z G hFam
  have hWr : Real.sqrt (sqNorm μ W).toReal ≤ E * gi * R := sqrt_bound (by positivity) hW
  constructor
  · have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hxI (inv_nonneg.mpr (sq_nonneg R))) hWr (Real.sqrt_nonneg _) (by positivity)
    refine hh.trans ?_
    have he : (R ^ 2)⁻¹ * (I * R) * (E * gi * R) = E * I * gi := by field_simp [hR.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_right hCEI hgi.le
  · intro n hn hin ν Y LY d a U Pn Gn
    obtain ⟨_, _, _, hWave⟩ := hLevels n hn
    obtain ⟨hLin, hYpos, hYinv, hForce⟩ := hWave (foldMomentum k)
    have hCoups := (hTune T M hM).1
    have hcoup := couplings_compare hg hc hV.le hin (hCoups i hi).1 (hCoups n hn).2
    have hGn : Real.sqrt (sqNormField ν Gn).toReal ≤ C * gi * (b : ℝ) ^ (-(4 * κ * d)) := by
      have hD := TwoGrad.flowDomain_from_levelLaw hChain
      let : IsProbabilityMeasure μ := (hD b Q M (T.lam M) g hg).1.isProbabilityMeasure
      let v₀ (φ : TorusField (D.side M)) (x : TorusSite (D.side M)) := G R φ x - waveCoeff k x
      have hv₀ (x : TorusSite (D.side M)) : MemLp (fun φ => v₀ φ x) 2 μ :=
        ((hFam R hR).2.1.2.1 x).sub (memLp_const (waveCoeff k x))
      have hQ₂ : 2 ≤ Q := by obtain ⟨z, hz⟩ := hr.2.2.1; omega
      have hN := (TwoGrad.tuned_sides (D := D) hb hQ₂ hM).2 n
      have hNorm := block_conditioned_norm_le hSpins (b := b) (Q := Q) (M := M)
        (mass := T.lam M) hg ho n hn hN v₀ hv₀
      have hsize := (Real.sqrt_le_sqrt hNorm).trans (sqrt_bound (by positivity) (hG n hin hn))
      exact hsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hgi.le) (by positivity))
    have hBnd : |blockSymbol (D.ell n) k| ≤ C * (b : ℝ) ^ (-d) := by
      have h := hSymbol n hin
      have hrpow : (b : ℝ) ^ (-d) = ((b : ℝ) ^ (n - i))⁻¹ := by
        dsimp only [d]
        rw [← Nat.cast_sub hin, Real.rpow_neg hbr.le, Real.rpow_natCast]
      rw [hrpow]
      exact h.trans (mul_le_mul_of_nonneg_right hCJ (by positivity))
    obtain ⟨hAE, hSmooth, hNorm, hgrad, hThird⟩ := hRough T M hM n hn k hk hin
    let a₀ := P * gi * (b : ℝ) ^ (-(1 - κ) * d) * x
    have h₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
    have ha : a₀ ≤ a := by
      dsimp only [a₀, a]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP hgi.le) (by positivity))
        (Real.sqrt_nonneg _)
    have hs : ENNReal.ofReal (a₀ ^ 2) ≤ ENNReal.ofReal (a ^ 2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h₀ ha 2)
    have hAbs : |gi| = gi := abs_of_pos hgi
    have hRate : -((1 - κ) * d) = -(1 - κ) * d := (neg_mul _ _).symm
    have hn' : sqNorm ν Pn ≤ ENNReal.ofReal (a₀ ^ 2) := by
      have hh : sqNorm ν Pn ≤ ENNReal.ofReal ((P * |gi| * (b : ℝ) ^ (-((1 - κ) * d)) * x) ^ 2) := hNorm
      rwa [hAbs, hRate] at hh
    have hg' : sqNormField ν (classicalGrad U) ≤ ENNReal.ofReal (a₀ ^ 2) := by
      have hh : sqNormField ν (classicalGrad U) ≤
          ENNReal.ofReal ((P * |gi| * (b : ℝ) ^ (-((1 - κ) * d)) * x) ^ 2) := hgrad
      rwa [hAbs, hRate] at hh
    refine ⟨hAE, hSmooth, hn'.trans hs, hg'.trans hs, ?_, hLin, hYpos, hYinv, ?_, hGn, hBnd⟩
    · intro φ xs
      let : NeZero (levelSide Q b M n) := inferInstance
      have he := unit_envelope_nonneg (ρ / 2) xs φ
      have ht : ‖derivEntryC 3 U φ xs‖ ≤ a₀ * ((D.levSide M n : ℝ) ^ 2)⁻¹ * envGrowth (ρ / 2) 1 xs φ := by
        have hh : ‖derivEntryC 3 U φ xs‖ ≤ (P * |gi| * (b : ℝ) ^ (-((1 - κ) * d)) * x) *
            ((D.levSide M n : ℝ) ^ 2)⁻¹ * envGrowth (ρ / 2) 1 xs φ := hThird φ xs
        rwa [hAbs, hRate] at hh
      rw [div_eq_mul_inv]
      exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) he)
    · calc
        _ ≤ F * T.coup M n := hForce
        _ ≤ F * (V / c * gi) := mul_le_mul_of_nonneg_left hcoup hF.le
        _ = F' * gi := by dsimp [F']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCF hgi.le

end Phi44.Proofs.Source
