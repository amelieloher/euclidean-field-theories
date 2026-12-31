module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Main
import Phi44Eps.Proofs.S9.Size.Observation
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S9.Size.Window

/-!
# The size of the observation on tori

Lemma 9.9 (`paper/phi44eps.tex`, `l.src.size`, line 3033) with the remark at line 3076, on tori: `observationSizeTorus`. The general statement is `size_top` and `size_cut`; here the law of the field is that of a finite ferromagnet, so that
Lemma 5.5(iv) gives the exponential moments, Lemma 5.2 the comparison `G_R ≤ G` of the covariances, and `sourceInfluence` the bound of the mean.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace ObsSize

variable {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞}

private theorem torus_even (R : ℝ≥0∞) (x y : TorusSite N) : pairMoment (torusCutLawTop N ε g lam R 0) x y = twoPoint (torusCutLawTop N ε g lam R 0) (x - y) := by
  rw [← FiniteSet.torus_pairMoment_eq y x]
  simp only [pairMoment, mul_comm]

private theorem torus_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x : TorusSite N) : 0 ≤ twoPoint (torusCutLawTop N ε g lam R 0) x :=
  FiniteSet.torus_pairMoment_nonneg hε hgb hR 0 x

/-- `G_R ≤ G`. -/
private theorem torus_pair_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (x y : TorusSite N) :
    pairMoment (torusCutLawTop N ε g lam R 0) x y ≤ twoPoint (torusCutLawTop N ε g lam ⊤ 0) (x - y) := by
  have hJ := (interactionIncreases ε hε lam).2.2 N
  have h := ((interactionComparison (TorusSite N) g (-lam) _ _ hgb (hJ.1 ⊤ ENNReal.zero_lt_top) (hJ.1 R hR) (hJ.2 R ⊤ hR le_top)).2.2 x y).1
  rw [← torus_even]
  exact sub_nonneg.1 h

/-- A chain on a torus at the length `r`. -/
private theorem torus_observation (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
    {H : ℝ → Ω → TorusField N} (hC : IsTorusChain N ε g lam R h φ H P) {r : ℝ} (hr : r ∈ chainLengths R) :
    ∃ (κ : Measure ℝ) (ζ : Ω → TorusField N), (R ≠ ⊤ → ∀ᵐ t ∂κ, t ≤ R.toReal ^ 2) ∧
      IsObservationAt (torusHeatKernel N) ε r κ (twoPoint (torusCutLawTop N ε g lam ⊤ 0)) (torusCutLawTop N ε g lam R h) (torusCutLawTop N ε g lam R 0) h P φ ζ (H r) := by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := exists_window (torusFamily (N := N)) hε.1 hε.2 hr
  have hJ := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  obtain ⟨m1, -, m2⟩ := arbitraryFieldExponential (TorusSite N) g (-lam) _ h hgb hJ
  refine ⟨κ, _, h3, isObservationAt_of hC hr h1 h2 h4 (fun x y => ?_) (torus_nonneg hε hgb ENNReal.zero_lt_top) m1 m2 (torus_pair_le hε hgb hR)⟩
  rw [h5, torusWindowMatrix, torusWindowKernel, torusCutKernelTop]
  split_ifs <;> rfl

/-- `|m_R(h)| ≤ G_R |h|` (line 2820). -/
private theorem torus_mean (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (h : TorusField N) (y : TorusSite N) :
    ENNReal.ofReal |fieldMean (torusCutLawTop N ε g lam R h) y| ≤ ∑' z, ENNReal.ofReal |twoPoint (torusCutLawTop N ε g lam R 0) (y - z) * h z| := by
  classical
  have hJ := ((interactionIncreases ε hε lam).2.2 N).1 R hR
  have h0 : fieldMean (torusCutLawTop N ε g lam R 0) y = 0 := by
    refine fieldMean_eq_zero ?_ y
    have h1 := spinFlip.1 (TorusSite N) g (-lam) (torusCutInteraction N ε lam R) 0 hgb hJ.1
    rwa [neg_zero] at h1
  have h2 := (sourceInfluence.1 (TorusSite N) g (-lam) _ h 0 hgb hJ (fun φ => φ y) (fun x => if x = y then 1 else 0) fun φ φ' => by simp).2.2
  have h3 : |fieldMean (torusCutLawTop N ε g lam R h) y - fieldMean (torusCutLawTop N ε g lam R 0) y| ≤ ∑ z, pairMoment (torusCutLawTop N ε g lam R 0) y z * |h z| := by
    refine h2.trans_eq ?_
    rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
    simp only [ite_true, one_mul, Pi.zero_apply, sub_zero]
    rfl
  rw [h0, sub_zero] at h3
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal (h3.trans_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [torus_even, abs_mul, abs_of_nonneg (torus_nonneg hε hgb hR _)]

end ObsSize

open ObsSize in
/-- **Lemma 9.9, The size of the observation, on tori** (`Phi44Eps.ObservationSize.partTorus.Stmt`, `l.src.size`, line 3033). -/
theorem observationSizeTorus : Phi44Eps.ObservationSize.partTorus.Stmt := by
  obtain ⟨c, W, D, hb⟩ := exists_torusBounds
  obtain ⟨K, hK, hball⟩ := exists_ball_le
  intro C₁
  refine ⟨fluctConst K D C₁, sizeConst K c W D C₁, fun N _ ε g lam hε hε1 hgb _ hG => ⟨fun r R h hr hrR hRN hw Ω _ P φ H hC => ?_, fun r hr hrN Ω _ P φ H hC => ?_⟩⟩
  · have hR0 : 0 < R := by linarith
    have hR : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR0
    have hrN : r ≤ N := hrR.le.trans hRN
    obtain ⟨κ, ζ, hκ, hO⟩ := torus_observation ⟨hε, hε1⟩ hgb hR hC ((mem_chainLengths_ofReal hR0).2 ⟨by linarith, hrR.le⟩)
    have hκR := hκ ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hR0.le] at hκR
    have e1 : torusCutLawTop N ε g lam (ENNReal.ofReal R) 0 = torusCutLaw N ε g lam R 0 := by simp [torusCutLawTop, torusCutKernelTop, ENNReal.toReal_ofReal hR0.le]
    rw [← e1] at hw
    have hB : (46656 : ℝ) ≤ 46656 + 8 * D 0 := by linarith [(hb N).const_nonneg 0]
    have hS (x : TorusSite N) := size_cut (ρ' := fun z => torusNorm (z - x)) (hb N) hε hr hrN hK.le (hball (hb N) hε hε1 hG hr hrN) hO hrR.le hκR (torus_nonneg ⟨hε, hε1⟩ hgb hR) hw
      (torus_mean ⟨hε, hε1⟩ hgb hR h) (torusView x hr (by linarith)) fun dirs _ => (Set.finite_range _).bddAbove
    have hF := (hS 0).1
    rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring] at hF
    exact ⟨hF, fun x m _ => (hS x).2.2 m⟩
  · obtain ⟨κ, ζ, -, hO⟩ := torus_observation ⟨hε, hε1⟩ hgb ENNReal.zero_lt_top hC (mem_chainLengths_top.2 (by linarith))
    have hB : (46656 : ℝ) ≤ 46656 + 8 * D 0 := by linarith [(hb N).const_nonneg 0]
    have h0 (y : TorusSite N) : fieldMean (torusCutLawTop N ε g lam ⊤ 0) y = 0 := by
      have h1 := torus_mean ⟨hε, hε1⟩ hgb ENNReal.zero_lt_top (0 : TorusField N) y
      simpa using h1
    obtain ⟨hF, hS⟩ := size_top (hb N) hr hrN hK.le (hball (hb N) hε hε1 hG hr hrN) hO h0
    rw [show r ^ 2 / 4 = (r / 2) ^ 2 by ring] at hF
    exact ⟨hF, fun x m _ => hS _ (torusView x hr (by linarith)) |>.2 m⟩

end Phi44Eps.Proofs
