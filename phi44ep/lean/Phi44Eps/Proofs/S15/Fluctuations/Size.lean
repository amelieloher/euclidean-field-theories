module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.Size.Torus
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# The size of the observation on a good torus

Paper `paper/phi44eps.tex`, proof of Lemma 15.4 (lines 5617–5627). Lemma 9.9 is stated for chains; here it is read for the literal law `torusObsLaw` of the observation (`sizeCut`, `sizeTop`). Its hypothesis e.src.sizehyp holds on a good
torus by part (iii) of Definition 15.2 (`hasBallMass_of_good`) and by e.vol.row (`hasWeightedMass_of_row`). The kernel of `K_{r/2}` is a probability (`sum_abs_smoothing`), and the sum of its differences is at most `C/r`
(`exists_sum_abs_diff`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Fluctuations

/-- `Y - E'[Y]` depends only on the law of `Y`. -/
private theorem fluctuation_map {X : Type} [Fintype X] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → X → ℝ} (hY : Measurable Y) {ε C r : ℝ} {K : X → X → ℝ} (h : HasSmoothFluctuation ε C r K Y P) :
    HasSmoothFluctuation ε C r K (fun k : X → ℝ => k) (P.map Y) := by
  obtain ⟨h1, ν, hν, h2, h3, h4⟩ := h
  have e (x : X) : ∫ k : X → ℝ, k x ∂(P.map Y) = ∫ ω, Y ω x ∂P := integral_map hY.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  refine ⟨fun x => (integrable_map_measure (measurable_pi_apply x).aestronglyMeasurable hY.aemeasurable).2 (h1 x), ν, hν, h2, h3, ?_⟩
  rw [← h4, Measure.map_map (by fun_prop) hY]
  simp only [e]
  rfl

private theorem moment_map {X : Type} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → X → ℝ} (hY : Measurable Y) {a : (X → ℝ) → ℝ} (ha : Measurable a) {m : ℕ} {B : ℝ}
    (h : HasAmplitudeMoment P (fun ω => a (Y ω)) m B) : HasAmplitudeMoment (P.map Y) a m B := by
  have hm : Measurable fun k : X → ℝ => (1 + a k) ^ m := (ha.const_add 1).pow_const m
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hY.aemeasurable).2 h.1, (integral_map hY.aemeasurable hm.aestronglyMeasurable).trans_le h.2⟩

variable {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞}

/-- The law of `h_r` in a chain. -/
theorem chain_map_obs {R : ℝ≥0∞} {h : TorusField N} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
    {H : ℝ → Ω → TorusField N} (hch : IsTorusChain N ε g lam R h φ H P) {r : ℝ} (hr : r ∈ chainLengths R) : P.map (H r) = torusObsLaw N ε g lam r R h := by
  rw [torusObsLaw, ← observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch r hr, Measure.map_map measurable_snd (hch.measurable_field.prodMk (hch.measurable_obs r hr))]
  rfl

/-- **Lemma 9.9** for the literal law of the observation. -/
theorem exists_size (C₁ : ℝ) : ∃ (C : ℝ) (Cm : ℕ → ℝ), ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → criticalMass ε g < lam →
    HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop N ε g lam ⊤ 0)) →
    (∀ (r R : ℝ) (h : TorusField N), 1 ≤ r → r < R → R ≤ N → HasWeightedMass ε C₁ R torusNorm (twoPoint (torusCutLaw N ε g lam R 0)) →
      HasSmoothFluctuation ε C r (fun x z => torusSmoothingKernel N (r / 2) (x - z)) (fun k : TorusField N => k) (torusObsLaw N ε g lam r (.ofReal R) h)) ∧
    ∀ r : ℝ, 1 ≤ r → r ≤ N →
      HasSmoothFluctuation ε C r (fun x z => torusSmoothingKernel N (r / 2) (x - z)) (fun k : TorusField N => k) (torusObsLaw N ε g lam r ⊤ 0) ∧
      ∀ (x : TorusSite N) (m : ℕ), 1 ≤ m → HasAmplitudeMoment (torusObsLaw N ε g lam r ⊤ 0) (torusSourceAmplitude N ε r x) m (Cm m) := by
  obtain ⟨C, Cm, h⟩ := observationSizeTorus C₁
  refine ⟨C, Cm, fun N _ ε g lam hε hε1 hg hlam hG => ?_⟩
  obtain ⟨h1, h2⟩ := h N ε g lam hε hε1 hg hlam hG
  refine ⟨fun r R k hr hrR hRN hw => ?_, fun r hr hrN => ?_⟩
  · have hR : 0 < R := by linarith
    have hb : IsChainBase (ENNReal.ofReal R) k := ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
    obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ k hε hε1 hg hb
    have hrc : r ∈ chainLengths (ENNReal.ofReal R) := (mem_chainLengths_ofReal hR).2 ⟨by linarith, hrR.le⟩
    rw [← chain_map_obs hε hε1 hg hb hch hrc]
    exact fluctuation_map (hch.measurable_obs r hrc) (h1 r R k hr hrR hRN hw Ω P φ H hch).1
  · have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
    obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ 0 hε hε1 hg hb
    have hrc : r ∈ chainLengths ⊤ := mem_chainLengths_top.2 (by linarith)
    rw [← chain_map_obs hε hε1 hg hb hch hrc]
    obtain ⟨h3, h4⟩ := h2 r hr hrN Ω P φ H hch
    exact ⟨fluctuation_map (hch.measurable_obs r hrc) h3, fun x m hm => moment_map (hch.measurable_obs r hrc) ObsSize.measurable_amplitudeFrom (h4 x m hm).1⟩

/-- The first hypothesis in e.src.sizehyp, from part (iii) of Definition 15.2. -/
theorem hasBallMass_of_good {K : GoodTorusConstants} {Rstar R C₁ : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hG : IsGoodUpTo K Rstar ε g lam N R) (hC : K.C ≤ C₁) :
    HasBallMass ε C₁ torusNorm (twoPoint (torusCutLawTop N ε g lam ⊤ 0)) := by
  classical
  intro s hs
  have e : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have h0 (x : TorusSite N) : 0 ≤ twoPoint (torusCutLawTop N ε g lam ⊤ 0) x := FiniteSet.torus_pairMoment_nonneg hε hG.ferroParam ENNReal.zero_lt_top 0 x
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun (x : {x : TorusSite N // torusNorm x ≤ s}) _ => h0 x.1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ x : {x : TorusSite N // torusNorm x ≤ s}, twoPoint (torusCutLawTop N ε g lam ⊤ 0) x = ∑ x : TorusSite N with torusNorm x ≤ s, twoPoint (torusLaw N ε g lam 0 0) x := by
    rw [e]
    exact (Finset.sum_subtype _ (fun x => by simp) _).symm
  rw [h1]
  exact (hG.infrared s hs).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _))

/-- The second hypothesis in e.src.sizehyp, from (e.vol.row). -/
theorem hasWeightedMass_of_row {c C C₁ R : ℝ} (hc : 0 < c) (hR : 0 < R) (hC : (1 + c⁻¹) * C ≤ C₁) (h0 : ∀ x : TorusSite N, 0 ≤ twoPoint (torusCutLaw N ε g lam R 0) x)
    (h : ∑ x : TorusSite N, Real.exp (c * torusNorm x / R) * twoPoint (torusCutLaw N ε g lam R 0) x ≤ C * R ^ alphaExp ε) :
    HasWeightedMass ε C₁ R torusNorm (twoPoint (torusCutLaw N ε g lam R 0)) := by
  have hn (x : TorusSite N) : 0 ≤ torusNorm x / R := div_nonneg (norm_nonneg _) hR.le
  have hw (x : TorusSite N) : 1 + torusNorm x / R ≤ (1 + c⁻¹) * Real.exp (c * torusNorm x / R) := by
    have h1 := Real.add_one_le_exp (c * torusNorm x / R)
    have hci := inv_pos.2 hc
    have h2 : (1 + c⁻¹) * (c * torusNorm x / R + 1) = 1 + torusNorm x / R + (c⁻¹ + c * (torusNorm x / R)) := by field_simp; ring
    have h3 := mul_nonneg hc.le (hn x)
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + c⁻¹)
    linarith
  rw [HasWeightedMass, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (by linarith [hn x]) (h0 x)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∑ x : TorusSite N, (1 + c⁻¹) * (Real.exp (c * torusNorm x / R) * twoPoint (torusCutLaw N ε g lam R 0) x) := Finset.sum_le_sum fun x _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw x) (h0 x)
    _ ≤ (1 + c⁻¹) * (C * R ^ alphaExp ε) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h (by have := inv_pos.2 hc; linarith)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR.le _)

/-- The kernel of `K_{r/2}` is a probability. -/
theorem sum_abs_smoothing (r : ℝ) (x : TorusSite N) : ∑ z, |torusSmoothingKernel N (r / 2) (x - z)| = 1 := by
  have h1 := ObsSize.torusFamily (N := N)
  have ht : 0 ≤ (r / 2) ^ 2 := sq_nonneg _
  have h2 : ∑ z : TorusSite N, |torusSmoothingKernel N (r / 2) (x - z)| = ∑ z, torusSmoothingKernel N (r / 2) z :=
    ((Equiv.subLeft x).sum_comp fun z => |torusSmoothingKernel N (r / 2) z|).trans (Finset.sum_congr rfl fun z _ => abs_of_nonneg (h1.nonneg _ ht z))
  rw [h2, ← tsum_fintype (L := .unconditional _)]
  exact (h1.hasSum_one _ ht).tsum_eq

/-- "For neighbours `x` and `x'` the sum of `|K_{r/2}(x-z) - K_{r/2}(x'-z)|` over `z` is at most `C/r`." -/
theorem exists_sum_abs_diff : ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) [NeZero N] (r : ℝ), 1 ≤ r → r ≤ N → ∀ (x : TorusSite N) (i : Fin 3),
    ∑ z, |torusSmoothingKernel N (r / 2) (x - z) - torusSmoothingKernel N (r / 2) (x + Pi.single i 1 - z)| ≤ B / r := by
  obtain ⟨c, W, D, hb⟩ := ObsSize.exists_torusBounds
  have hS1 := (hb 1).siteKernels le_rfl (by norm_num)
  refine ⟨ObsSize.decayConst c D 7 * (46656 + 8 * D 0), mul_nonneg (hS1.decay_nonneg 7) hS1.const_nonneg, fun N _ r hr hrN x i => ?_⟩
  have hr0 : 0 < r := by linarith
  have hS := (hb N).siteKernels hr hrN
  have hB : 0 ≤ ObsSize.decayConst c D 7 * (46656 + 8 * D 0) := mul_nonneg (hS.decay_nonneg 7) hS.const_nonneg
  have h1 := hS.tsum_weight_le hr0 (dirs := [i]) (by simp)
  have hw (y : TorusSite N) : 1 ≤ 1 + torusNorm y / r := by have := div_nonneg (hS.dist_nonneg y) hr0.le; linarith
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (abs_nonneg _) (by linarith [hw y]), ENNReal.ofReal_le_ofReal_iff hB] at h1
  have e : ∑ z, |torusSmoothingKernel N (r / 2) (x - z) - torusSmoothingKernel N (r / 2) (x + Pi.single i 1 - z)| =
      ∑ y : TorusSite N, |torusHeatKernel N (r ^ 2 / 4) (y + Pi.single i 1) - torusHeatKernel N (r ^ 2 / 4) y| := by
    refine ((Equiv.subLeft x).sum_comp fun y => |torusHeatKernel N (r ^ 2 / 4) (y + Pi.single i 1) - torusHeatKernel N (r ^ 2 / 4) y|).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [abs_sub_comm, Equiv.subLeft_apply, torusSmoothingKernel, torusSmoothingKernel, show (r / 2) ^ 2 = r ^ 2 / 4 by ring, sub_add_eq_add_sub]
  rw [e, le_div_iff₀ hr0, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) h1
  rw [List.length_singleton, pow_one, ObsSize.gdiffs_cons, ObsSize.gdiffs_nil, abs_mul, abs_of_pos hr0, mul_comm]
  exact le_mul_of_one_le_right (by positivity) (hw y)

end Phi44Eps.Proofs.Fluctuations
