module

public import Phi44Eps.Proofs.S9.LinearEquation.Represent
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.LinearEquation.Mean

/-!
# Functions as integrals of unit tests

Paper `paper/phi44eps.tex`, line 3302: "A partition of unity writes `h` as an integral over `b` of unit tests". If the derivatives of `φ` of order at most two are at most `w(b)` in the unit ball around `b`, then `φ = ∫ 4Pw(b) q_b db` with the unit
tests `q_b = (4Pw(b))⁻¹ φ ψ(· - b)` at `b`, where `ψ` is a localisation profile with the bound `P` (`exists_tests`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

/-- **A function with bounded jets is an integral of unit tests.** -/
theorem exists_tests {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) {w : Space → ℝ} (hw : Measurable w) (h : ∀ b z, ‖z - b‖ ≤ 1 → HasJet (w b) φ z) :
    ∃ q : Space → Space → ℝ, (∀ b, IsUnitTest b (q b)) ∧ Measurable (Function.uncurry q) ∧ ∀ (ε r : ℝ), scaled ε r φ = fun x => ∫ b, 4 * w b * P * scaled ε r (q b) x := by
  have hloc := isLoc_of_hasJet hψ hφ h
  let A : Space → ℝ := fun b => 4 * w b * P
  have hprod (b z : Space) : A b * ((A b)⁻¹ * (φ z * ψ (z - b))) = φ z * ψ (z - b) := by
    obtain ⟨-, u, -, h2⟩ := hloc b
    rcases eq_or_ne (A b) 0 with h3 | h3
    · rw [h2 z]
      change A b * _ = A b * _
      rw [h3, zero_mul, zero_mul]
    · exact mul_inv_cancel_left₀ h3 _
  refine ⟨fun b z => (A b)⁻¹ * (φ z * ψ (z - b)), fun b => ?_, ?_, fun ε r => ?_⟩
  · obtain ⟨h1, u, hu, h2⟩ := hloc b
    rcases eq_or_ne (A b) 0 with h3 | h3
    · have : (fun z => (A b)⁻¹ * (φ z * ψ (z - b))) = fun _ => 0 := by funext z; rw [h3, inv_zero, zero_mul]
      change IsUnitTest b fun z => (A b)⁻¹ * (φ z * ψ (z - b))
      rw [this]
      exact unitTest_zero b
    · have : (fun z => (A b)⁻¹ * (φ z * ψ (z - b))) = u := by
        funext z
        rw [h2 z]
        exact inv_mul_cancel_left₀ h3 _
      change IsUnitTest b fun z => (A b)⁻¹ * (φ z * ψ (z - b))
      rw [this]
      exact hu
  · have hA : Measurable A := (hw.const_mul 4).mul_const P
    exact (hA.comp measurable_fst).inv.mul ((hφ.continuous.measurable.comp measurable_snd).mul (hψ.contDiff.continuous.measurable.comp (measurable_snd.sub measurable_fst)))
  · funext x
    have h4 (b : Space) : 4 * w b * P * scaled ε r (fun z => (A b)⁻¹ * (φ z * ψ (z - b))) x = scaled ε r φ x * ψ (r⁻¹ • x - b) := by
      have := hprod b (r⁻¹ • x)
      simp only [scaled, pointSource]
      calc _ = r ^ (-((3 + alphaExp ε) / 2)) * (A b * ((A b)⁻¹ * (φ (r⁻¹ • x) * ψ (r⁻¹ • x - b)))) := by ring
        _ = _ := by rw [this]; ring
    simp only [h4]
    rw [integral_const_mul, integral_sub_left_eq_self, hψ.integral, mul_one]

/-- A weight that vanishes outside a ball is bounded by an exponential. -/
theorem exp_bound_of_ball {w : Space → ℝ} {M E : ℝ} (hE : 0 ≤ E) (h0 : ∀ b, M < ‖b‖ → w b = 0) (h1 : ∀ b, |w b| ≤ E) (b : Space) : |w b| ≤ E * Real.exp M * Real.exp (-(1 * ‖b‖)) := by
  rcases le_or_gt ‖b‖ M with h | h
  · refine (h1 b).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hE (Real.one_le_exp (by linarith))
  · rw [h0 b h, abs_zero]
    positivity

/-- A unit test at `p`, as an integral of unit tests. -/
theorem exists_tests_unit {ψ : Space → ℝ} {P : ℝ} (hψ : IsLocProfile ψ P) {p : Space} {t : Space → ℝ} (ht : IsUnitTest p t) :
    ∃ q : Space → Space → ℝ, (∀ b, IsUnitTest b (q b)) ∧ Measurable (Function.uncurry q) ∧ ∀ (ε r : ℝ), scaled ε r t = fun x => ∫ b, 4 * (9 * nearOne p b) * P * scaled ε r (q b) x := by
  refine exists_tests hψ ht.contDiff (w := fun b => 9 * nearOne p b) ?_ fun b z hz => hasJet_unitTest_near ht hz
  unfold nearOne
  exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const).const_mul 9

/-! ### Families with one more direction -/

variable {l : ℕ}

/-- A family followed by one more direction. -/
theorem IsFamily.snoc {a : Fin l → Space → ℝ} {q : Fin l → Space → Space → ℝ} (h : IsFamily a q) {a' : Space → ℝ} {q' : Space → Space → ℝ} (ha : Measurable a') (hq : ∀ b, IsUnitTest b (q' b)) (hqm : Measurable (Function.uncurry q'))
    (hd : ∃ A c : ℝ, 0 < c ∧ ∀ b, |a' b| ≤ A * Real.exp (-(c * ‖b‖))) :
    IsFamily (Fin.snoc (α := fun _ => Space → ℝ) a a') (Fin.snoc (α := fun _ => Space → Space → ℝ) q q') where
  decay := by
    obtain ⟨A, c, hc, h1⟩ := h.decay
    obtain ⟨A', c', hc', h2⟩ := hd
    have key {B B' d d' : ℝ} (hd : d' ≤ d) (hB : |B| ≤ B') (b : Space) : B * Real.exp (-(d * ‖b‖)) ≤ B' * Real.exp (-(d' * ‖b‖)) :=
      mul_le_mul ((le_abs_self B).trans hB) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hd (norm_nonneg b)))) (Real.exp_pos _).le ((abs_nonneg B).trans hB)
    refine ⟨|A| + |A'|, min c c', lt_min hc hc', fun i b => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact (h2 b).trans (key (min_le_right _ _) (le_add_of_nonneg_left (abs_nonneg _)) b)
    · rw [Fin.snoc_castSucc]
      exact (h1 i b).trans (key (min_le_left _ _) (le_add_of_nonneg_right (abs_nonneg _)) b)
  measurable_weight i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact h.measurable_weight i
  test i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact h.test i
  measurable_test i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact h.measurable_test i

theorem direction_snoc (ε r : ℝ) (a : Fin l → Space → ℝ) (q : Fin l → Space → Space → ℝ) (a' : Space → ℝ) (q' : Space → Space → ℝ) :
    direction ε r (Fin.snoc (α := fun _ => Space → ℝ) a a') (Fin.snoc (α := fun _ => Space → Space → ℝ) q q') = Fin.snoc (α := fun _ => Space → ℝ) (direction ε r a q) fun x => ∫ b, a' b * scaled ε r (q' b) x := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · funext x
    simp only [direction, Fin.snoc_last]
  · funext x
    simp only [direction, Fin.snoc_castSucc]

end Phi44Eps.Proofs.LinearEq
