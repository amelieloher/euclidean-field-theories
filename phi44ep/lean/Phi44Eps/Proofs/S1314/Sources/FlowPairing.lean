module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S9.LinearEquation.SoftProbe
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S9.Tangent.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The pairing of a bilinear functional with the kernel of the flow

Paper `paper/phi44eps.tex`, lines 5186–5190. To bound `∑_{y,z} Q_r(y-z) Φ(δ_y,δ_z)` for a bilinear functional `Φ` that is known on unit probes only, `Q_r = α d_r K_r` must be a sum of products. By the semigroup property at the length `r/√2` it is
`α d_r ∑_w k(y-w) k(z-w)`, and `k(·-w)` decays exponentially around `w` (`exists_flow_split`). So the sum is at most `C r^{-3} ∑_w P(w)`, where `P(w)` bounds `Φ` on functions that decay around `w` (`exists_flow_pairing`).
The decomposition of the error of the heat kernel is in `S9/LinearEquation/KernelSplit.lean`, and the pairing with it in `S9/LinearEquation/SoftProbe.lean`; the two private lemmas on `IsProductSum` and the semigroup property are copied from there.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.SourceFlow

open LinearEq

variable {M m κ : ℝ}

private theorem isProductSum_of {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : κ = a * b) {A B : Site → Site → ℝ} (hA : ∀ y z, |A y z| ≤ a * siteDecay M (z - y)) (hB : ∀ y z, |B y z| ≤ b * siteDecay M (z - y))
    {E : Site → Site → ℝ} (h : ∀ z z', HasSum (fun y => A y z * B y z') (E z z')) : IsProductSum M κ E := by
  refine ⟨fun y z => a⁻¹ * A y z, fun y z => b⁻¹ * B y z, fun y z => ?_, fun y z => ?_, fun z z' => ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
    exact hA y z
  · rw [abs_mul, abs_of_pos (inv_pos.2 hb), inv_mul_le_iff₀ hb]
    exact hB y z
  · refine (h z z').congr_fun fun y => ?_
    rw [hκ]
    field_simp

private theorem lattice_semigroup (hm : 2 * m ^ 2 = M ^ 2) (z z' : Site) : HasSum (fun y => smoothingKernel m (z - y) * smoothingKernel m (z' - y)) (smoothingKernel M (z - z')) := by
  have h := Kernels.hasSum_heatKernel_mul (s := m ^ 2) (t := m ^ 2) (sq_nonneg m) (z - z')
  rw [show m ^ 2 + m ^ 2 = M ^ 2 by linarith] at h
  refine ((Equiv.subRight z').hasSum_iff.2 h).congr_fun fun y => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  change _ = smoothingKernel m (y - z') * smoothingKernel m (z - z' - (y - z'))
  rw [← FlowRunning.smoothingKernel_neg m (y - z'), neg_sub, sub_sub_sub_cancel_right, mul_comm]

/-- The heat kernel at a length `M ≥ 1` is a sum of products. -/
theorem exists_smoothing_split : ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → IsProductSum M (C * M⁻¹ ^ 6) fun z z' => smoothingKernel M (z - z') := by
  obtain ⟨L, hL, h⟩ := exists_kernel_size
  have hL0 : 0 < L := by linarith
  refine ⟨64 * L ^ 2, by positivity, fun M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have hi : 0 < M⁻¹ := inv_pos.2 hM0
  rcases le_total 2 M with h2M | h2M
  · have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have h3 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hm1 : 1 ≤ M / √2 := by
      rw [le_div_iff₀ h0]
      linarith
    have hm0 : 0 < M / √2 := by linarith
    have hmM : M / √2 ≤ M := div_le_self hM0.le (Real.one_le_sqrt.2 (by norm_num))
    have hinv : (M / √2)⁻¹ ≤ 3 / 2 * M⁻¹ := by
      rw [inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h3 hi.le
    have p3 : (M / √2)⁻¹ ^ 3 ≤ 8 * M⁻¹ ^ 3 := (pow_le_pow_left₀ (by positivity) hinv 3).trans (by rw [mul_pow]; gcongr; norm_num)
    have hk (x : Site) : |smoothingKernel (M / √2) x| ≤ 8 * L * M⁻¹ ^ 3 * siteDecay M x := by
      calc _ ≤ L * (M / √2)⁻¹ ^ 3 * siteDecay (M / √2) x := (h _ hm1 x).1
        _ ≤ L * (8 * M⁻¹ ^ 3) * siteDecay M x :=
          mul_le_mul (mul_le_mul_of_nonneg_left p3 hL0.le) (siteDecay_mono hm0 hmM x) (siteDecay_pos _ _).le (by positivity)
        _ = _ := by ring
    exact isProductSum_of (a := 8 * L * M⁻¹ ^ 3) (b := 8 * L * M⁻¹ ^ 3) (by positivity) (by positivity) (by ring) (A := fun y z => smoothingKernel (M / √2) (z - y)) (B := fun y z => smoothingKernel (M / √2) (z - y))
      (fun y z => hk _) (fun y z => hk _) fun z z' => lattice_semigroup (by rw [div_pow, h2]; ring) z z'
  · have h4 : 1 ≤ 8 * M⁻¹ ^ 3 := by
      have h5 : (1 / 2 : ℝ) ≤ M⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hM0 h2M
      calc (1 : ℝ) = 8 * (1 / 2) ^ 3 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h5 3) (by norm_num)
    have h6 : L ≤ 8 * L ^ 2 := by nlinarith
    have hw (x : Site) := siteDecay_pos M x
    refine isProductSum_of (a := 8 * L ^ 2 * M⁻¹ ^ 3) (b := 8 * M⁻¹ ^ 3) (by positivity) (by positivity) (by ring) (A := fun y z => smoothingKernel M (z - y)) (B := fun y z => if y = z then 1 else 0)
      (fun y z => ?_) (fun y z => ?_) fun z z' => ?_
    · exact (h M hM _).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) (hw _).le)
    · by_cases hy : y = z
      · have h7 : siteDecay M (z - y) = 1 := by simp [siteDecay, hy, siteNorm_eq]
        rw [ite_eq_left hy, abs_one, h7, mul_one]
        exact h4
      · rw [ite_eq_right hy, abs_zero]
        exact mul_nonneg (by positivity) (hw _).le
    · refine (hasSum_ite_eq z' (smoothingKernel M (z - z'))).congr_fun fun y => ?_
      by_cases hy : y = z'
      · rw [ite_eq_left hy, ite_eq_left hy, mul_one, hy]
      · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- **The pairing of a bilinear functional with `Q_M`.** -/
theorem exists_flow_pairing : ∃ C : ℝ, 0 < C ∧ ∀ {ε M : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → 1 ≤ M → ∀ {Ψ : Field → Field → ℝ}, IsFiniteBilinear Ψ → ∀ {P : Site → ℝ} {Q : ℝ},
    (∀ (y : Site) (A B : Field), A.support.Finite → B.support.Finite → (∀ z, |A z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → (∀ z, |B z| ≤ M ^ (-((3 + alphaExp ε) / 2)) * siteDecay M (z - y)) → |Ψ A B| ≤ P y) →
    (∀ F : Finset Site, ∑ y ∈ F, P y ≤ Q) → Summable (fun p : Site × Site => flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) →
    |∑' p : Site × Site, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)| ≤ C * M⁻¹ ^ 3 * Q := by
  obtain ⟨C, hC, h⟩ := exists_smoothing_split
  refine ⟨2 * C, by positivity, fun {ε M} hε hM {Ψ} hΨ {P Q} hP hQ hs => ?_⟩
  have hM0 : 0 < M := by linarith
  have hd0 := InsertionMass.cutMass_nonneg hε hM0
  have hd1 := SourceTangent.cutMass_mul_rpow_le hε.1 hε.2 hM0
  have ha0 : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have ha1 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith [hε.2]
  have hQ0 : 0 ≤ Q := by simpa using hQ ∅
  have hE : IsProductSum M (alphaExp ε * cutMass ε M * (C * M⁻¹ ^ 6)) fun z z' => flowKernel ε M (z - z') := by
    obtain ⟨A, B, hA, hB, hAB⟩ := h M hM
    exact ⟨A, B, hA, hB, fun z z' => ((hAB z z').mul_left (alphaExp ε * cutMass ε M)).congr_fun fun y => by ring⟩
  have hκ : 0 ≤ alphaExp ε * cutMass ε M * (C * M⁻¹ ^ 6) := by positivity
  have hfin : alphaExp ε * cutMass ε M * (C * M⁻¹ ^ 6) * M ^ (3 + alphaExp ε) * Q ≤ 2 * C * M⁻¹ ^ 3 * Q := by
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have h3 : M ^ (3 + alphaExp ε) = M ^ 3 * M ^ alphaExp ε := by
      rw [Real.rpow_add hM0]
      norm_cast
    calc _ = alphaExp ε * (cutMass ε M * M ^ alphaExp ε) * (C * M⁻¹ ^ 3) := by
          rw [h3]
          field_simp
      _ ≤ 2 * 1 * (C * M⁻¹ ^ 3) := mul_le_mul_of_nonneg_right (mul_le_mul ha1 hd1 (mul_nonneg hd0 (Real.rpow_nonneg hM0.le _)) (by norm_num)) (by positivity)
      _ = _ := by ring
  have h0 : Tendsto (fun S : Finset (Site × Site) => ∑ p ∈ S, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) atTop (𝓝 (∑' p : Site × Site, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1))) := hs.hasSum
  have h1 : Tendsto (fun S : Finset Site => ∑ p ∈ S ×ˢ S, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1)) atTop (𝓝 (∑' p : Site × Site, flowKernel ε M (p.1 - p.2) * Ψ (Pi.single p.1 1) (Pi.single p.2 1))) :=
    h0.comp (tendsto_finsetProd_atTop.comp tendsto_atTop_diagonal)
  refine le_of_tendsto ((continuous_abs.tendsto _).comp h1) (.of_forall fun S => ?_)
  rw [Function.comp_apply, sum_product]
  exact (hE.pairing_le hM0 hκ hΨ hP hQ S).trans hfin

end Phi44Eps.Proofs.SourceFlow
