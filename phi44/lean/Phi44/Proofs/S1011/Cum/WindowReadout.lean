module

public import Phi44.Proofs.S1011.Cum.TunedReadout
public import Phi44.Proofs.S1011.Cum.LateWickReadout
public import Phi44.Statements.S8b.Exports
import Phi44.Proofs.S1011.Cum.EarlyLevels

/-!
# Large-level readout for the two tuned tori

The rough estimate, the one-link recursion, and its forcing error give the
diagonal Wick bound, then the native fourth cumulants, at paper lines 3738–3754.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.Cum

theorem tuned_window_readout (hRef : GaussianReference.Stmt) (hComp : ReferenceChain.compose.Stmt)
    {B Lforce Cr Cwick C₇ Cmom : ℝ} (hB : 0 < B) (hLforce : 0 < Lforce) (hCr : 0 < Cr)
    (hCwick : 0 < Cwick) (hC₇ : 0 < C₇) (hCmom : 0 < Cmom) :
    ∃ Cwindow > (0 : ℝ),
    ∀ (D : TunedSetup) {g : ℝ} (T : TunedFlow D g) {M m : ℕ},
      3 ≤ D.b → Odd D.b → Even D.Q → 0 < D.θ → 1 ≤ m → ∀ (hdeep : 2 * m + 1 < M),
      T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 →
      (∀ i ≤ M, schedAt D.b M D.θ i ∈ Set.Ioc (0 : ℝ) 1 ∧
        1 ≤ schedAt D.b M D.θ i * (D.levSide M i : ℝ) ^ 2) →
      IsProbabilityMeasure (T.law M m) → IsProbabilityMeasure (T.law (M - 1) (m - 1)) →
      IsProbabilityMeasure (gibbsLaw (primeEnergy T M m)) →
      SubGaussianMoments D.b D.Q M Cmom (T.lam M) g M →
      SubGaussianMoments D.b D.Q (M - 1) Cmom (T.lam (M - 1)) g (M - 1) →
      let b := D.b
      let Q := D.Q
      let θ := D.θ
      let x := T.coup M m
      let ν := T.nu M m
      let C (i : ℕ) := refCov b i (levelSide Q b M i) ν (schedAt b M θ i)
      let F (i : ℕ) (y : Fin 4 → TorusSite (D.levSide M i)) := wickProduct (C i) 4 y
      let HA := flowEnergy b Q M (T.lam M) g
      let HB := primeEnergy T M
      let d (i : ℕ) (y : Fin 4 → TorusSite (D.levSide M i)) :=
        (∫ z, F i y z ∂gibbsLaw (HA i)) - ∫ z, F i y z ∂gibbsLaw (HB i)
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 / 2 → 0 ≤ x → x ≤ 1 →
      (∀ i ≤ 2 * m, ∀ k ≤ 4, ∀ y : Fin k → TorusSite (D.levSide M i),
        ∃ f, IsStarBound (wickProduct (C i) k y) f ∧ starSum f ≤ Cwick) →
      (∀ i, m ≤ i → i ≤ 2 * m → ∀ (U : TorusField (D.levSide M i) → ℝ) f, IsStarBound U f →
        |(∫ z, U z ∂gibbsLaw (HA i)) - ∫ z, U z ∂gibbsLaw (HB i)| ≤
          Cr * (x ^ 2 + s + (1 / 2 : ℝ) ^ (2 * m - i)) * starSum f) →
      |∫ z, wickProduct (C m) 2 (fun _ => 0) z ∂T.law M m| ≤ C₇ * x →
      (∀ i, m ≤ i → i ≤ 2 * m → |twoToriQ T M i| ≤ B) →
      (∀ i, m ≤ i → i < 2 * m → |twoToriQ T M (i + 1) - twoToriQ T M i| ≤ B * (x ^ 3 + s)) →
      ∀ (R : (i : ℕ) → i < M → (Fin 4 → TorusSite (D.levSide M i)) → ℝ),
      (∀ (i : ℕ) (hmi : m ≤ i) (hi : i < 2 * m) (y : Fin 4 → TorusSite (D.levSide M i)),
        let hiM : i < M := by omega
        let J := scheduledMean b Q M i (i + 1) (Nat.le_succ _) hiM ν θ
        let P := quarticProfile b i (D.levSide M i) ν (schedAt b M θ i)
        let Θ := contract (fun _ => C i) P y - contract (fun _ => J * C (i + 1) * Jᵀ) P y
        d i y = contract (fun _ => Jᵀ) (d (i + 1)) y + R i hiM y ∧
        |R i hiM y + 6 * twoToriQ T M i * Θ| ≤
          Lforce * (x ^ 3 + s + (1 / 2 : ℝ) ^ m + x * (1 / 2 : ℝ) ^ (2 * m - i))) →
      Integrable (fun φ => φ 0 ^ 4) (T.law M m) ∧
      Integrable (fun φ => φ 0 ^ 4) (T.law (M - 1) (m - 1)) ∧
      |cum4 (T.law M m) (fun φ => φ 0) - cum4 (T.law (M - 1) (m - 1)) (fun φ => φ 0) +
        6 * twoToriQ T M m * latticeBlockIntegral b m (D.levSide M m) ν (schedAt b M θ m)| ≤
        Cwindow * (x ^ 3 + s + (1 / 2 : ℝ) ^ m) := by
  obtain ⟨Bsum, hBsum, Usum, hUsum, hSum⟩ := late_wick_readout hRef hComp
  let Lsum := B + Lforce
  let Dterm := 3 * Cr * Cwick
  let Asum := Bsum * Dterm + 12 * B * Usum + 4 * Bsum * Lsum + 12 * Lsum * Usum
  let Kread := C₇ + Cr * Cwick
  have hLsum : 0 < Lsum := by dsimp [Lsum]; positivity
  have hDterm : 0 < Dterm := by dsimp [Dterm]; positivity
  have hAsum : 0 < Asum := by dsimp only [Asum]; positivity
  have hKread : 0 < Kread := by dsimp only [Kread]; positivity
  refine ⟨Asum + 15 * Kread ^ 2, by positivity, ?_⟩
  intro D g T M m hb ho hQ hθ hm hdeep hν hmass hprob hprob' hprobB hS hS'
    b Q θ x ν C F HA HB d s hs hsHalf hx hx₁ hWickStar hRough hWick hqabs hQstep R hLink
  let w := (1 / 2 : ℝ) ^ m
  let d₀ (j : ℕ) := d (m + j)
  let R₀' (j : ℕ) (y : Fin 4 → TorusSite (D.levSide M (m + j))) :=
    if hj : j < m then R (m + j) (by omega) y else 0
  let q (j : ℕ) := twoToriQ T M (m + j)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hterm (y : Fin 4 → TorusSite (D.levSide M (m + m))) : |d₀ m y| ≤ Dterm := by
    obtain ⟨f, hf, hfs⟩ := hWickStar (m + m) (by omega) 4 le_rfl y
    have hh := hRough (m + m) (by omega) (by omega) (F (m + m) y) f hf
    have h₀ : 2 * m - (m + m) = 0 := by omega
    rw [h₀, pow_zero] at hh
    refine hh.trans (mul_le_mul ?_ hfs ?_ (by positivity))
    · rw [mul_comm (3 : ℝ) Cr]
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith only [pow_le_pow_left₀ hx hx₁ 2, hsHalf]
    · exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hf.2.1 p q
  have hqstep (j : ℕ) (hj : j < m) : |q (j + 1) - q j| ≤ Lsum * (x ^ 3 + s) := by
    have h := hQstep (m + j) (by omega) (by omega)
    exact h.trans (mul_le_mul (show B ≤ Lsum from le_add_of_nonneg_right hLforce.le)
      le_rfl (by positivity) hLsum.le)
  have hqmax : |q m| ≤ B := hqabs (m + m) (by omega) (by omega)
  have hCompare := hSum b Q M m hb ho hQ hm (by omega) ν θ hν hθ
    (fun j hj => (hmass (m + j) (by omega)).1) (fun j hj => (hmass (m + j) (by omega)).2)
    d₀ R₀' q hx hx₁ hs hLsum.le hDterm.le hB.le hterm hqstep hqmax
    (fun j hj y => by
      have hh := (hLink (m + j) (by omega) (by omega) y).1
      simp only [R₀', dite_eq_left hj, d₀]
      exact hh)
    (fun j hj y => by
      have hh := (hLink (m + j) (by omega) (by omega) y).2
      rw [show 2 * m - (m + j) = m - j by omega] at hh
      simp only [q, R₀', dite_eq_left hj]
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity)))
  let : IsProbabilityMeasure (T.law M m) := hprob
  let : IsProbabilityMeasure (gibbsLaw (HA m)) := hprob
  let : IsProbabilityMeasure (T.law (M - 1) (m - 1)) := hprob'
  let : IsProbabilityMeasure (gibbsLaw (HB m)) := hprobB
  obtain ⟨hU₄, hU₂, _⟩ := tuned_site_cumulant_bound T hCmom (show m ≤ M by omega) hS
  obtain ⟨hV₄, hV₂, _⟩ := tuned_site_cumulant_bound T hCmom (show m - 1 ≤ M - 1 by omega) hS'
  have hV₂' := (primeEnergy_integral_site_zero T M m hm (fun u => u ^ 2)).1.mpr hV₂
  let v := C m 0 0
  obtain ⟨f₂, hf₂, hfs₂⟩ := hWickStar m (by omega) 2 (by decide) (fun _ => 0)
  have hWick₂ := hWick.trans
    (mul_le_mul_of_nonneg_right (show C₇ ≤ Kread from le_add_of_nonneg_right (by positivity)) hx)
  have hRough₂ := hRough m le_rfl (by omega) (wickProduct (C m) 2 (fun _ => 0)) f₂ hf₂
  have hW₂ (z : TorusField (D.levSide M m)) : wickProduct (C m) 2 (fun _ => 0) z = z 0 ^ 2 - v := by
    rw [pow_two]
    exact wickProduct_two (fun p q => C m p q) (fun _ => 0) z
  have hW₂' (z : TorusField (levelSide Q b M m)) : wickProduct (C m) 2 (fun _ => 0) z = z 0 ^ 2 - v := hW₂ z
  have hRough₂' :
      |(∫ z, z 0 ^ 2 ∂T.law M m) - ∫ z, z 0 ^ 2 ∂gibbsLaw (HB m)| ≤ Kread * (x ^ 2 + (s + w)) := by
    have eqA : (∫ z, wickProduct (C m) 2 (fun _ => 0) z ∂gibbsLaw (HA m)) =
        ∫ z, z 0 ^ 2 - v ∂gibbsLaw (HA m) :=
      integral_congr_ae (ae_of_all _ hW₂)
    have eqB : (∫ z, wickProduct (C m) 2 (fun _ => 0) z ∂gibbsLaw (HB m)) =
        ∫ z, z 0 ^ 2 - v ∂gibbsLaw (HB m) :=
      integral_congr_ae (ae_of_all _ hW₂')
    have hh := (congrArg (fun t : ℝ => |t| ≤ Cr * (x ^ 2 + s + (1 / 2 : ℝ) ^ (2 * m - m)) * starSum f₂)
      (congrArg₂ (· - ·) eqA eqB)).mp hRough₂
    have hV₂'' : Integrable (fun z => z 0 ^ 2) (gibbsLaw (HB m)) := hV₂'
    have hU₂' : Integrable (fun z => z 0 ^ 2) (gibbsLaw (HA m)) := hU₂
    rw [integral_sub hU₂' (integrable_const v), integral_sub hV₂'' (integrable_const v)] at hh
    simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right,
      show 2 * m - m = m by omega, add_assoc] at hh
    exact hh.trans (calc
      _ ≤ Cr * (x ^ 2 + (s + w)) * Cwick :=
        mul_le_mul_of_nonneg_left hfs₂ (by positivity)
      _ = (Cr * Cwick) * (x ^ 2 + (s + w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₇.le) (by positivity))
  have hwHalf : w ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_eq (pow_one _)
  have hOut := tuned_cumulant_readout T M m hm (A := Asum)
    (L := 6 * q 0 * latticeBlockIntegral b m (D.levSide M m) ν (schedAt b M θ m))
    hU₄ hU₂ hV₄ hV₂ hx hx₁ (add_nonneg hs hw)
    (show s + w ≤ 1 by linarith only [hsHalf, hwHalf]) hKread.le hWick₂ hRough₂'
    (by
      rw [← add_assoc (T.coup M m ^ 3) s w]
      exact hCompare)
  rw [← add_assoc (T.coup M m ^ 3) s w] at hOut
  exact ⟨hU₄, hV₄, hOut⟩

end Phi44.Proofs.Cum
