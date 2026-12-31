module

public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Cumulants along a closed affine interpolation

The two integrations in Lemma 11.7, paper lines 3718–3722.
The Gibbs laws only need exponential moments on the interpolation interval.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44.Proofs.Cum

variable {X : Type} [Fintype X]

theorem affine_cumulant_derivative
    {W G : (X → ℝ) → ℝ} (hW : Continuous W) (hG : HasExpGrowth G)
    (hLaw : ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => W x + s * G x) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw fun x => W x + s * G x))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ j, HasExpGrowth (F j))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => jointCumulant (gibbsLaw fun x => W x + u * G x) F)
      (-jointCumulant (gibbsLaw fun x => W x + s * G x) (Fin.cons G F)) (Icc 0 1) s := by
  let V (u : ℝ) (x : X → ℝ) := W x + u * G x
  have hAbs {A : (X → ℝ) → ℝ} (hA : HasExpGrowth A) : HasExpGrowth (fun x => |A x|) := by
    obtain ⟨hc, K, a, hb⟩ := hA
    exact ⟨hc.abs, K, a, fun x => by simpa only [abs_abs] using hb x⟩
  have hG₁ : HasExpGrowth (fun x => 1 + |G x|) := by
    obtain ⟨hc, K, a, hb⟩ := hG
    have hK : 0 ≤ K := by simpa using (abs_nonneg (G 0)).trans (hb 0)
    refine ⟨continuous_const.add hc.abs, 1 + K, max 0 a, fun x => ?_⟩
    rw [abs_of_nonneg (by positivity), add_mul, one_mul]
    exact add_le_add (Real.one_le_exp (by positivity)) ((hb x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right 0 a) (norm_nonneg _))) hK))
  have hmajor : ∃ ε > 0, ∀ Q : Finset (Fin l), ∃ M : (X → ℝ) → ℝ, Integrable M ∧
      ∀ u ∈ Icc (0 : ℝ) 1, |u - s| < ε → ∀ x,
        Real.exp (-V u x) * (1 + |G x|) * ∏ j ∈ Q, |F j x| ≤ M x := by
    refine ⟨1, zero_lt_one, fun Q => ?_⟩
    let A (x : X → ℝ) := (1 + |G x|) * ∏ j ∈ Q, |F j x|
    have hA := Phi44.Proofs.calcExpGrowth_mul hG₁
      (Phi44.Proofs.calcExpGrowth_prod (fun j x => |F j x|) (fun j => hAbs (hF j)) Q)
    have hI (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : Integrable (fun x => Real.exp (-V u x) * A x) := by
      obtain ⟨hd, hm⟩ := hLaw u hu
      simpa only [smul_eq_mul] using (integrable_tilted_iff hd.1 A).mp
        (Phi44.Proofs.calcExpGrowth_integrable hm hA)
    refine ⟨fun x => Real.exp (-V 0 x) * A x + Real.exp (-V 1 x) * A x,
      (hI 0 (left_mem_Icc.mpr zero_le_one)).add (hI 1 (right_mem_Icc.mpr zero_le_one)), ?_⟩
    intro u hu _ x
    rw [mul_assoc]
    change Real.exp (-V u x) * A x ≤ _
    have hnon : 0 ≤ A x := by unfold A; positivity
    by_cases h : 0 ≤ G x
    · have h₀ : -V u x ≤ -V 0 x := by dsimp [V]; nlinarith only [mul_nonneg hu.1 h]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₀) hnon).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) hnon))
    · have h₁ : -V u x ≤ -V 1 x := by
        dsimp [V]
        nlinarith only [mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge h)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) hnon).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hnon))
  have hd (x : X → ℝ) (u : ℝ) :
      HasDerivWithinAt (fun v => V v x) (G x) (Icc 0 1) u :=
    (((hasDerivAt_id u).mul_const (G x)).const_add (W x) |>.congr_deriv (one_mul _)).hasDerivWithinAt
  exact (Phi44.Proofs.jointCumulantHasDerivWithinAtFamily (X → ℝ) volume l V (fun _ => G) F
    (Icc 0 1) s hl (NeZero.ne _) (convex_Icc 0 1) hs
    (fun u => (hW.add (continuous_const.mul hG.1)).measurable)
    (fun _ => hG.1.measurable) (fun j => (hF j).1.measurable) (fun x u _ => hd x u) hmajor).2.2.2

/-- The parameter derivative, integrated on the closed interpolation
interval. The signed derivative is the cumulant with the perturbation
inserted as its first entry. -/
theorem affine_cumulant_difference
    {W G : (X → ℝ) → ℝ} (hW : Continuous W) (hG : HasExpGrowth G)
    (hLaw : ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => W x + s * G x) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (gibbsLaw fun x => W x + s * G x))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → (X → ℝ) → ℝ) (hF : ∀ j, HasExpGrowth (F j)) :
    let V (s : ℝ) (x : X → ℝ) := W x + s * G x
    jointCumulant (gibbsLaw (V 1)) F - jointCumulant (gibbsLaw (V 0)) F =
      ∫ s in (0 : ℝ)..1, -jointCumulant (gibbsLaw (V s)) (Fin.cons G F) := by
  dsimp only
  have hD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    affine_cumulant_derivative hW hG hLaw hl F hF hu
  have hFG : ∀ j : Fin (l + 1), HasExpGrowth ((Fin.cons G F : Fin (l + 1) → (X → ℝ) → ℝ) j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hG
    · exact hF i
  have hC : ContinuousOn (fun s => -jointCumulant (gibbsLaw fun x => W x + s * G x) (Fin.cons G F))
      (Icc 0 1) := fun s hs =>
    (affine_cumulant_derivative hW hG hLaw (Nat.succ_pos l) _ hFG hs).continuousWithinAt.neg
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (fun s hs => (hD s hs).continuousWithinAt)
    (fun s hs => ((hD s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    (hC.intervalIntegrable_of_Icc zero_le_one)

end Phi44.Proofs.Cum
