module

public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Statements.S8.Replica
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S7.Mass.Proof
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Response.Law

/-!
# The response in terms of two copies, and the size of the bare mass

Paper `paper/phi44eps.tex`, lines 2383, 2391 and 2403. `θ_{r,R} χ_R = ∑_i α d_r K_r(i) 𝒯(i)` (`hasSum_response`), and `|λ̄| ≤ C (1 + g)` if `χ_{R_*}` is in the strip (`exists_lamBar_le`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

/-- `𝒯(i)` (line 2401). -/
@[expose] noncomputable def pairSum (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (i : Site) : ℝ := replicaSum (cutLaw ε g lam R 0) i 0 fun _ => 1

variable {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ}

theorem range (hp : IsFlowParam ε g lam) : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩

theorem pairSum_nonneg (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (i : Site) : 0 ≤ pairSum ε g lam R i := by
  unfold pairSum
  simpa only [mul_zero, pow_zero, mul_one] using ((replicaDerivatives ε (range hp) g lam R hp.2.2 hR hχ).2.1 i 0 0 0 0).2

theorem pairSum_le (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (i : Site) : pairSum ε g lam R i ≤ cutChi ε g lam R ^ 2 :=
  (replicaDerivatives ε (range hp) g lam R hp.2.2 hR hχ).2.2.2.2.1 i

/-- `∂_Q χ_R = ∑_i Q(i) 𝒯(i)`. -/
theorem insertedChi_eq_sum (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {Q : Site → ℝ} (h0 : ∀ x, 0 ≤ Q x) (he : ∀ x, Q (-x) = Q x)
    (hs : Summable Q) : Summable (fun i => Q i * pairSum ε g lam R i) ∧ insertedChi ε g lam R Q = ∑' i, Q i * pairSum ε g lam R i := by
  obtain ⟨h1, h2⟩ := (replicaDerivatives ε (range hp) g lam R hp.2.2 hR hχ).2.2.2.2.2.2 Q h0 he hs
  exact ⟨h1, h2.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)⟩

/-- `θ_{r,R} χ_R = ∑_i α d_r K_r(i) 𝒯(i)`. -/
theorem hasSum_response (hp : IsFlowParam ε g lam) (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hX : 0 < cutChi ε g lam R) :
    HasSum (fun i => flowKernel ε r i * pairSum ε g lam R i) (response ε g lam R r * cutChi ε g lam R) := by
  obtain ⟨h0, he, hs⟩ := InsertionResponse.isInsertion_flowKernel hp hr
  obtain ⟨h1, h2⟩ := insertedChi_eq_sum hp hR hχ h0 he hs
  rw [response, div_mul_cancel₀ _ hX.ne', h2]
  exact h1.hasSum

/-- `∑ D_R 𝒯 ≤ d_R χ_R² = y_R χ_R` (line 2427). -/
theorem cut_sum_le (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∑' i, cutKernel ε R i * pairSum ε g lam R i ≤ runningMass ε g lam R * cutChi ε g lam R := by
  obtain ⟨h0, h1⟩ := (kernelRowSums ε (range hp)).2.2.1 R hR
  have h2 := h1.mul_right (cutChi ε g lam R ^ 2)
  have h3 (i : Site) := mul_le_mul_of_nonneg_left (pairSum_le hp hR hχ i) (h0 i)
  have h4 := (Summable.of_nonneg_of_le (fun i => mul_nonneg (h0 i) (pairSum_nonneg hp hR hχ i)) h3 h2.summable).tsum_le_tsum h3 h2.summable
  rw [h2.tsum_eq] at h4
  exact h4.trans_eq (by rw [runningMass]; ring)

/-- `|λ + A(0) + D_R(0)| ≤ C (1 + g)` (line 2391), for all `R ≥ R₀`, if the law is in the strip at `R₀`. -/
theorem exists_lamBar_le {R₀ : ℝ} (hR₀ : 1 ≤ R₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → g < ⊤ → R₀ ≤ R → cutSusceptibility ε g lam R₀ < ⊤ →
    |runningMass ε g lam R₀ - 1| ≤ 1 / 10 → |lam + kineticKernel ε 0 + cutKernel ε R 0| ≤ C * (1 + g.toReal) := by
  obtain ⟨c, hc, D, hd⟩ := exists_cutMass_bounds hR₀
  obtain ⟨a, ha, A, hA⟩ := kineticKernelBounds
  refine ⟨1 + 2 * D + |A| + 6 / c, ?_, fun ε g lam R hp hg hR hχ hy => ?_⟩
  · have h0 := hd 0 ⟨le_rfl, by norm_num⟩
    have h1 : 0 < D := hc.trans_le (h0.1.trans h0.2)
    have h2 : 0 < 6 / c := by positivity
    linarith only [h1, h2, abs_nonneg A]
  have hR0 : 0 < R₀ := one_pos.trans_le hR₀
  have hε := range hp
  obtain ⟨hd1, hd2⟩ := hd ε hε
  obtain ⟨-, hX, h1, h2⟩ := massComparison ε g lam R₀ hp hg hR0 hχ
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  rw [runningMass] at y1 y2
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR0
  have hG0 := ReplicaWords.twoPoint_free_nonneg hp.2.2 hJ
  have hG : twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ cutChi ε g lam R₀ := by
    rw [cutChi, ReplicaWords.toReal_susceptibility hp.2.2 hJ]
    exact (ReplicaWords.summable_cut hε hp.2.2 hR0 hχ).le_tsum 0 fun y _ => hG0 y
  have hG1 : 0 ≤ twoPoint (cutLaw ε g lam R₀ 0) 0 := hG0 0
  have hXc : cutChi ε g lam R₀ ≤ 2 / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_right hd1 hX.le).trans (by linarith only [y2])
  have hXi : 1 / cutChi ε g lam R₀ ≤ 2 * D := by
    rw [div_le_iff₀ hX]
    have := mul_le_mul_of_nonneg_right hd2 hX.le
    linarith only [this, y1]
  have hXi0 : 0 < 1 / cutChi ε g lam R₀ := by positivity
  have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have h3 : g.toReal * twoPoint (cutLaw ε g lam R₀ 0) 0 ≤ g.toReal * (2 / c) := mul_le_mul_of_nonneg_left (hG.trans hXc) hg0
  have h4 := mul_nonneg hg0 hG1
  obtain ⟨k1, k2⟩ := cutKernel_zero_bounds hε (hR0.trans_le hR)
  have k3 := cutMass_anti hε hR0 hR
  have k4 := (hA ε hε).2.1
  have k5 := (hA ε hε).2.2.1.trans (le_abs_self A)
  have hc6 : 6 / c = 3 * (2 / c) := by ring
  have hc0 : 0 ≤ 2 / c := by positivity
  have hD : 0 ≤ D := hc.le.trans (hd1.trans hd2)
  have m1 := mul_nonneg hD hg0
  have m2 := mul_nonneg (abs_nonneg A) hg0
  have m3 := mul_nonneg hc0 hg0
  rw [hc6]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith only [h2, h3, hXi0, hd2, k1, k4, ha, hD, m1, m2, m3, hc0, hg0, abs_nonneg A]
  · linarith only [h1, h4, hXi, hd1, hc, k2, k3, k5, hd2, m1, m2, m3, hc0, hg0, hD]

end Phi44Eps.Proofs.InsertionMass
