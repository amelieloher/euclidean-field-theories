module

public import Phi44Eps.Proofs.S8.Mass.Response
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Algebra
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S8.Replica.Main

/-!
# The estimate e.crit.S

Paper `paper/phi44eps.tex`, lines 2393–2435, Steps 3 and 4 of the proof of Lemma 8.2. `exists_total_le` is e.crit.S: `χ_R + ∑_i J_R(i) 𝒯(i) ≤ C (1 + g) 𝒯(0)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### The functionals with a square -/

/-- `𝒯_{i0}[φ₊(0)²]`. -/
private noncomputable def plusSum (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (i : Site) : ℝ := replicaSum (cutLaw ε g lam R 0) i 0 fun ψ => plusField ψ 0 ^ 2

section Squares

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

private theorem plusSum_nonneg (i : Site) : 0 ≤ plusSum ε g lam R i := by
  have h := ((replicaDerivatives ε (range hp) g lam R hp.2.2 hR hχ).2.1 i 0 0 1 0).2
  unfold plusSum
  simpa only [mul_zero, pow_zero, mul_one] using h

/-- `𝒯_{i0}[φ₋(0)² + 3φ₊(0)²] ≥ 3 𝒯_{i0}[φ₊(0)²]`, with equality up to `𝒯_{i0}[φ₋(0)²]`. -/
private theorem mixed_eq (i : Site) : replicaSum (cutLaw ε g lam R 0) i 0 (fun ψ => minusField ψ 0 ^ 2 + 3 * plusField ψ 0 ^ 2) =
      replicaSum (cutLaw ε g lam R 0) i 0 (fun ψ => minusField ψ 0 ^ 2) + 3 * plusSum ε g lam R i ∧
    0 ≤ replicaSum (cutLaw ε g lam R 0) i 0 (fun ψ => minusField ψ 0 ^ 2) := by
  have hr := (replicaDerivatives ε (range hp) g lam R hp.2.2 hR hχ).2.1
  have h1 := hr i 0 0 1 0
  have h2 := hr i 0 0 0 1
  simp only [mul_zero, pow_zero, mul_one, one_mul] at h1 h2
  refine ⟨?_, h2.2⟩
  have hμ := ReplicaWords.hasExpMoments_free hp.2.2 (FlowSeries.isInteractionKernel_cutKernel (range hp) lam hR)
  have hw (τ : Bool) (p : Site × Site) : Integrable (ReplicaWords.word [(true, p.1), (false, p.2), (true, i), (false, 0), (τ, 0), (τ, 0)])
      ((cutLaw ε g lam R 0).prod (cutLaw ε g lam R 0)) := ReplicaWords.integrable_word hμ _
  have e1 (p : Site × Site) (ψ : Field × Field) : ReplicaWords.word [(true, p.1), (false, p.2), (true, i), (false, 0), (true, 0), (true, 0)] ψ =
      plusField ψ p.1 * minusField ψ p.2 * plusField ψ i * minusField ψ 0 * plusField ψ 0 ^ 2 := by
    simp only [ReplicaWords.word_cons, ReplicaWords.word_nil, ReplicaWords.letter_true, ReplicaWords.letter_false]
    ring
  have e2 (p : Site × Site) (ψ : Field × Field) : ReplicaWords.word [(true, p.1), (false, p.2), (true, i), (false, 0), (false, 0), (false, 0)] ψ =
      plusField ψ p.1 * minusField ψ p.2 * plusField ψ i * minusField ψ 0 * minusField ψ 0 ^ 2 := by
    simp only [ReplicaWords.word_cons, ReplicaWords.word_nil, ReplicaWords.letter_true, ReplicaWords.letter_false]
    ring
  rw [plusSum, replicaSum, replicaSum, replicaSum, ← tsum_mul_left, ← h2.1.tsum_add (h1.1.mul_left 3)]
  refine tsum_congr fun p => ?_
  rw [← integral_const_mul, ← integral_add ((hw false p).congr (.of_forall (e2 p))) (((hw true p).congr (.of_forall (e1 p))).const_mul 3)]
  exact integral_congr_ae (.of_forall fun ψ => by ring)

end Squares

/-! ### The estimate e.crit.S -/

/-- `χ_R + ∑_i J_R(i) 𝒯(i) ≤ C (1 + g) 𝒯(0)` (e.crit.S). -/
theorem exists_total_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → g < ⊤ → R₀ ≤ R → cutSusceptibility ε g lam R₀ < ⊤ →
    |runningMass ε g lam R₀ - 1| ≤ 1 / 10 → cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 →
      Summable (fun i => bondKernel ε R i * pairSum ε g lam R i) ∧
      cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i ≤ C * (1 + g.toReal) * pairSum ε g lam R 0 := by
  obtain ⟨A, hA, hlam⟩ := exists_lamBar_le hR₀
  obtain ⟨M, hM, hsum⟩ := exists_bondKernel_sum_le
  obtain ⟨D, hD, hdouble⟩ := exists_bondKernel_double_le
  refine ⟨17 * (A + M + 2 * D), by linarith only [hA, hM, hD], fun ε g lam R hp hg hR hχ₀ hy₀ hχ hy => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le (hR₀.trans hR)
  have hε := range hp
  have hl := hlam ε g lam R hp hg hR hχ₀ hy₀
  have hT := pairSum_nonneg hp hR0 hχ
  have hJ0 := bondKernel_nonneg hε hR0
  have hJ := isInteractionKernel_bondKernel hε hR0
  obtain ⟨hJT, -⟩ := insertedChi_eq_sum hp hR0 hχ hJ0 hJ.1 hJ.2.2
  refine ⟨hJT, ?_⟩
  obtain ⟨hJv, hv⟩ := hdouble ε hε R hR0 (pairSum ε g lam R) (cutChi ε g lam R ^ 2) hT (pairSum_le hp hR0 hχ)
  obtain ⟨p1, p2, p3, p4⟩ := replicaIntegrationByParts ε hε g lam R hp.2.2.1 hg hR0 hχ
  have hcs := (replicaDerivatives ε hε g lam R hp.2.2 hR0 hχ).2.2.1
  have hDT := cut_sum_le hp hR0 hχ
  have hy2 := (abs_le.1 hy).2
  have hX : 0 ≤ cutChi ε g lam R := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have hP := plusSum_nonneg hp hR0 hχ
  have hmix := mixed_eq hp hR0 hχ
  change Summable (fun m => bondKernel ε R m * plusSum ε g lam R m) at p2
  change _ ≤ 3 * pairSum ε g lam R 0 + |_| * plusSum ε g lam R 0 + ∑' m, bondKernel ε R m * plusSum ε g lam R m at p3
  change _ = plusSum ε g lam R 0 at p4
  change plusSum ε g lam R 0 ^ 2 ≤ pairSum ε g lam R 0 * _ at hcs
  have q1 (i : Site) : (lam + kineticKernel ε 0 + cutKernel ε R 0) * pairSum ε g lam R i +
      g.toReal / 2 * (replicaSum (cutLaw ε g lam R 0) i 0 (fun ψ => minusField ψ 0 ^ 2) + 3 * plusSum ε g lam R i) =
        cutChi ε g lam R + ∑' m, bondKernel ε R (0 - m) * pairSum ε g lam R (i - m) := by
    have h := (p1 i 0).2
    rw [(hmix i).1, sub_zero] at h
    exact h
  have hu : cutChi ε g lam R + ∑' i, bondKernel ε R i * pairSum ε g lam R i =
      (lam + kineticKernel ε 0 + cutKernel ε R 0) * pairSum ε g lam R 0 + 2 * (g.toReal * plusSum ε g lam R 0) := by
    have h := q1 0
    have e : ∑' m : Site, bondKernel ε R (0 - m) * pairSum ε g lam R (0 - m) = ∑' m, bondKernel ε R m * pairSum ε g lam R m :=
      (Equiv.subLeft (0 : Site)).tsum_eq fun m => bondKernel ε R m * pairSum ε g lam R m
    rw [p4, e] at h
    rw [← h]
    ring
  have hS := sum_le hJ0 hT hP hg0 (l := lam + kineticKernel ε 0 + cutKernel ε R 0) (X := cutChi ε g lam R)
    (v := fun i => ∑' m, bondKernel ε R (0 - m) * pairSum ε g lam R (i - m)) (fun i => by
      have h1 := q1 i
      have h2 := mul_nonneg hg0 (hmix i).2
      linarith only [h1, h2]) hJ.2.2 hJT p2 hJv
  have hJTn : 0 ≤ ∑' i, bondKernel ε R i * pairSum ε g lam R i := tsum_nonneg fun i => mul_nonneg (hJ0 i) (hT i)
  generalize ∑' i, bondKernel ε R i * ∑' m, bondKernel ε R (0 - m) * pairSum ε g lam R (i - m) = V at hS hv
  generalize ∑' i, cutKernel ε R i * pairSum ε g lam R i = d at hv hDT
  generalize ∑' i, bondKernel ε R i * plusSum ε g lam R i = s at hS p3
  generalize ∑' i, bondKernel ε R i * pairSum ε g lam R i = j at hu hS hv hJTn ⊢
  have hT0 := hT 0
  generalize lam + kineticKernel ε 0 + cutKernel ε R 0 = l at hl hu hS p3
  have hG : 1 ≤ 1 + g.toReal := by linarith only [hg0]
  have hB : A ≤ A + M + 2 * D := by linarith only [hM, hD]
  have hs1 : g.toReal * s ≤ (A + M + 2 * D) * (1 + g.toReal) * (cutChi ε g lam R + j + pairSum ε g lam R 0) := by
    have a1 := mul_le_mul_of_nonneg_right hl hJTn
    have a2 := mul_le_mul_of_nonneg_left (hsum ε hε R hR0) hX
    have a3 : d ≤ 2 * cutChi ε g lam R := hDT.trans (mul_le_mul_of_nonneg_right (by linarith only [hy2]) hX)
    have a4 := mul_le_mul_of_nonneg_left a3 hD.le
    have a5 : g.toReal * s ≤ A * (1 + g.toReal) * j + (M + 2 * D) * (cutChi ε g lam R + j + pairSum ε g lam R 0) := by
      have b1 := mul_nonneg hM.le hJTn
      have b2 := mul_nonneg hM.le hT0
      have b3 := mul_nonneg hD.le hJTn
      have b4 := mul_nonneg hD.le hT0
      linarith only [hS, hv, a1, a2, a4, b1, b2, b3, b4]
    refine a5.trans ?_
    have b0 : 0 ≤ cutChi ε g lam R + j + pairSum ε g lam R 0 := by linarith only [hX, hJTn, hT0]
    have b5 : (M + 2 * D) * (cutChi ε g lam R + j + pairSum ε g lam R 0) ≤ (M + 2 * D) * (1 + g.toReal) * (cutChi ε g lam R + j + pairSum ε g lam R 0) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hM, hD]) hG) b0
    have b6 : A * (1 + g.toReal) * j ≤ A * (1 + g.toReal) * (cutChi ε g lam R + j + pairSum ε g lam R 0) :=
      mul_le_mul_of_nonneg_left (by linarith only [hX, hT0]) (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hG))
    linarith only [b5, b6]
  have hfin := quadratic_le hT0 (hP 0) hg0 (hA.trans hB) (hl.trans (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hG))) hu hs1 p3 hcs
  linarith only [hfin]

end Phi44Eps.Proofs.InsertionMass
