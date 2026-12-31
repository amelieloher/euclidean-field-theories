module

public import KPZ.Proofs.Sec08.RemovalRatio.PairTest
public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
import KPZ.Proofs.Sec08.RemovalRatio.PairMiddle
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import Mathlib.MeasureTheory.Integral.MeanInequalities
import KPZ.Proofs.Weak.SmallTorus.RatioPairDoubling
import KPZ.Proofs.Weak.SmallTorus.RatioPairMiddle

/-!
# Deterministic bounds under a revealed path law

Copy of `lean/KPZ/Proofs/Sec08/RemovalRatio/RevealEstimate.lean` (original paper)
for tori of side `1 ≤ l` in place of `8 ≤ l`, in the namespace `KPZ.Removal.SmallTorus` under the
same names, for paper 1, Lemma A.5 (`l.removal`). The
hypothesis on `l` enters only through `KPZ.Weak.TwoPaths.Stmt` (paper 1, Lemma A.4 for `1 ≤ l`,
`0 < t ≤ 1`), applied at times `r ≤ 1` (original paper: `r ≤ 4`, with `Moments.partKernel.Stmt`).

The two-replica estimates of Steps 2 and 4 of the proof of Lemma 8.5, in the form
used after freezing the previously revealed noise.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal.SmallTorus

private theorem measurable_sub_path : Measurable (fun p : Path × Path => p.1 - p.2) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval u).comp measurable_snd)

private theorem pair_profile_pow_le (d : ℝ) (l : ℝ≥0∞) (r m : ℝ)
    (hm : 1 ≤ m) (x x' y y' : Plane) :
    profilePair d l (2 * r) (x, y) (x', y') ^ m ≤ (2 : ℝ≥0∞) ^ (m - 1) *
      (ENNReal.ofReal (logProfile d l (2 * r) (x - x') ^ (2 * m)) +
        ENNReal.ofReal (logProfile d l (2 * r) (y - y') ^ (2 * m))) := by
  let L (z : Plane) := logProfile d l (2 * r) z
  have hL (z : Plane) : 0 ≤ L z := zero_le_one.trans (ratio_logProfile_ge_one _ _ _ _)
  have he (z : Plane) : ENNReal.ofReal ((L z) ^ 2) ^ m = ENNReal.ofReal (L z ^ (2 * m)) := by
    calc
      _ = ENNReal.ofReal ((L z ^ (2 : ℕ)) ^ m) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (L z)) (by linarith)
      _ = _ := by
        have he' : (L z ^ (2 : ℕ)) ^ m = L z ^ (2 * m) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hL z)]
          norm_num
        rw [he']
  change ENNReal.ofReal (L (x - x') ^ 2 + L (y - y') ^ 2) ^ m ≤
    (2 : ℝ≥0∞) ^ (m - 1) * (ENNReal.ofReal (L (x - x') ^ (2 * m)) +
      ENNReal.ofReal (L (y - y') ^ (2 * m)))
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have he'' := ENNReal.rpow_add_le_mul_rpow_add_rpow
    (ENNReal.ofReal (L (x - x') ^ 2)) (ENNReal.ofReal (L (y - y') ^ 2)) hm
  rwa [he, he] at he''

/-- The averaged two-replica bound at one doubling, before the Jensen cancellation. -/
public theorem ratio_reveal_integral (hK : KPZ.Weak.TwoPaths.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (m : ℝ) (hm : 1 ≤ m) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h r : ℝ}, 0 < r → r ≤ 1 → 3 * r ≤ h → ∀ q : Option Plane,
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h q ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      (∫⁻ p : Path × Path,
        (interaction (periodize l (pairPotential η d v)) s (s + r) (p.1 - p.2) *
          interaction (periodize l (pairPotential η d v)) (s + 2 * h - r) (s + 2 * h) (p.1 - p.2)) *
          pathProfilePair d l (2 * r) (s + r) (s + 2 * h - r) p ^ m ∂(μ.prod μ)) ≤
        C * ∫⁻ p, pathProfilePair d l r s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨C, hC, hshort⟩ := ratio_short_pair_test hK η C₀ hC₀ m hm
  let k := (2 : ℝ≥0∞) ^ (m - 1)
  have hk : k ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  refine ⟨k * (2 * ENNReal.ofReal C), ENNReal.mul_ne_top hk (by finiteness), ?_⟩
  intro d v hw l hl hdl s h r hr hr4 hhr q μ _ hμ
  have hh : 0 < h := by linarith
  have hsr : s ≤ s + r := by linarith
  have hrt : s + r ≤ s + 2 * h := by linarith
  have hsr' : s ≤ s + 2 * h - r := by linarith
  have hrt' : s + 2 * h - r ≤ s + 2 * h := by linarith
  have hst : s ≤ s + 2 * h := by linarith
  let w := periodize l (pairPotential η d v)
  have hwM : Measurable w := (ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le
    (zero_lt_one.trans_le hl) hdl).1.measurable
  let T (p : Path × Path) := interaction w s (s + r) (p.1 - p.2) *
    interaction w (s + 2 * h - r) (s + 2 * h) (p.1 - p.2)
  let A (p : Path × Path) := pathProfilePair d l (2 * r) (s + r) (s + 2 * h - r) p
  let E (p : Path × Path) := T p * A p ^ m
  let f (z : Plane) := ENNReal.ofReal (logProfile d l (2 * r) z ^ (2 * m))
  let FL (p : Path × Path) := T p * f (p.1 (s + r) - p.2 (s + r))
  let FR (p : Path × Path) := T p * f (p.1 (s + 2 * h - r) - p.2 (s + 2 * h - r))
  have hT : Measurable T := ((measurable_interaction hwM s (s + r)).comp measurable_sub_path).mul
    ((measurable_interaction hwM (s + 2 * h - r) (s + 2 * h)).comp measurable_sub_path)
  have hE : Measurable E := hT.mul ((measurable_pathProfilePair _ _ _ _ _).pow_const m)
  have hf : Measurable f := ((measurable_ratio_logProfile _ _ _).pow_const (2 * m)).ennreal_ofReal
  have hFL : Measurable FL :=
    hT.mul (hf.comp ((ContinuousMap.measurable_eval _).comp measurable_sub_path))
  have hFR : Measurable FR :=
    hT.mul (hf.comp ((ContinuousMap.measurable_eval _).comp measurable_sub_path))
  have hf1 (z : Plane) : 1 ≤ f z := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (ratio_logProfile_ge_one _ _ _ _) (by linarith))
  let D := k * (2 * ENNReal.ofReal C)
  let G (p : (Plane × Plane) × (Plane × Plane)) := D * profilePair d l r p.1 p.2
  have htest (u v' : Plane × Plane) :
      (∫⁻ p, E p ∂((tiltedBridgeKernel s h q u).prod (tiltedBridgeKernel s h q v'))) ≤ G (u, v') := by
    rcases u with ⟨x, y⟩
    rcases v' with ⟨x', y'⟩
    let ν := (tiltedBridgeKernel s h q (x, y)).prod (tiltedBridgeKernel s h q (x', y'))
    let B := ENNReal.ofReal C * profilePair d l r (x, y) (x', y')
    have hB : B = ENNReal.ofReal (C * ((logProfile d l r (x - x')) ^ 2 +
        (logProfile d l r (y - y')) ^ 2)) := by
      simp only [B, profilePair, ← ENNReal.ofReal_mul hC.le]
    have h₁ : (∫⁻ p, FL p ∂ν) ≤ B := by
      apply ratio_tilted_pair_bound hh q x x' y y' hFL
      rw [hB]
      have h := hshort hw hl hdl (s := s) hr hr4 hhr q x x' y y' hf measurable_const
        (fun _ => le_rfl) hf1
      refine (lintegral_congr (fun p => ?_)).le.trans h
      dsimp only [FL, T, w, Pi.one_apply]
      rw [mul_one]
      congr 1
      exact mul_right_comm _ _ _
    have h₂ : (∫⁻ p, FR p ∂ν) ≤ B := by
      apply ratio_tilted_pair_bound hh q x x' y y' hFR
      rw [hB]
      have h := hshort hw hl hdl (s := s) hr hr4 hhr q x x' y y' measurable_const hf
        hf1 (fun _ => le_rfl)
      refine (lintegral_congr (fun p => ?_)).le.trans h
      dsimp only [FR, T, w, Pi.one_apply]
      rw [mul_one]
      congr 1
      exact mul_assoc _ _ _
    have hpoint (p : Path × Path) : E p ≤ k * (FL p + FR p) := by
      have hh := pair_profile_pow_le d l r m hm
        (p.1 (s + r)) (p.2 (s + r)) (p.1 (s + 2 * h - r)) (p.2 (s + 2 * h - r))
      exact (mul_le_mul_right hh (T p)).trans_eq (by simp only [FL, FR, f, k, ← mul_add]; ac_rfl)
    change (∫⁻ p, E p ∂ν) ≤ _
    refine (lintegral_mono hpoint).trans ?_
    have hsum : Measurable (fun p => FL p + FR p) := hFL.add hFR
    rw [lintegral_const_mul _ hsum, lintegral_add_left hFL]
    exact (mul_le_mul_right (add_le_add h₁ h₂) _).trans_eq (by
      dsimp only [G, B, D]
      rw [← two_mul]
      simp only [mul_assoc])
  have hclamp (p : Path × Path) :
      E (Path.clamp s (s + 2 * h) p.1, Path.clamp s (s + 2 * h) p.2) = E p := by
    have he (a b : ℝ) (ha : s ≤ a) (hb : b ≤ s + 2 * h) (hab : a ≤ b) :
        interaction w a b (Path.clamp s (s + 2 * h) p.1 - Path.clamp s (s + 2 * h) p.2) =
          interaction w a b (p.1 - p.2) := by
      unfold interaction
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact congrArg w (congrArg₂ (· - ·)
        (Foundations.FeynmanKac.clamp_apply_of_mem p.1 (ha.trans hu.1) (hu.2.trans hb))
        (Foundations.FeynmanKac.clamp_apply_of_mem p.2 (ha.trans hu.1) (hu.2.trans hb)))
    simp only [E, T, he _ _ le_rfl hrt hsr, he _ _ hsr' le_rfl (by linarith : s + 2 * h - r ≤ s + 2 * h),
      A, pathProfilePair, Foundations.FeynmanKac.clamp_apply_of_mem _ hsr hrt,
      Foundations.FeynmanKac.clamp_apply_of_mem _ hsr' hrt']
  have hh' := ratio_trimmed_pair_bound hh q μ hμ hE G htest
  simp_rw [hclamp] at hh'
  change (∫⁻ p, E p ∂(μ.prod μ)) ≤ D * _
  refine hh'.trans_eq ?_
  have hmeasure : Measurable (pathProfilePair d l r s (s + 2 * h)) :=
    measurable_pathProfilePair _ _ _ _ _
  exact lintegral_const_mul D hmeasure

/-- The averaged middle-half two-replica estimate. -/
public theorem ratio_middle_integral (hK : KPZ.Weak.TwoPaths.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h : ℝ}, 0 < h → h ≤ 1 → ∀ q : Option Plane,
      ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
      μ.map (Path.clamp s (s + 2 * h)) =
        tiltedBridgeKernel s h q ∘ₘ μ.map (fun X => (X s, X (s + 2 * h))) →
      (∫⁻ p : Path × Path,
        interaction (periodize l (pairPotential η d v)) s (s + h) (p.1 - p.2) *
          interaction (periodize l (pairPotential η d v)) (s + h) (s + 2 * h) (p.1 - p.2)
          ∂(μ.prod μ)) ≤ C * ∫⁻ p, pathProfilePair d l h s (s + 2 * h) p ∂(μ.prod μ) := by
  obtain ⟨C, hC, hbound⟩ := ratio_middle_pair_test hK η C₀ hC₀
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro d v hw l hl hdl s h hh hh1 q μ _ hμ
  let w := periodize l (pairPotential η d v)
  have hwM : Measurable w := (ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le
    (zero_lt_one.trans_le hl) hdl).1.measurable
  let E (p : Path × Path) := interaction w s (s + h) (p.1 - p.2) *
    interaction w (s + h) (s + 2 * h) (p.1 - p.2)
  have hE : Measurable E := ((measurable_interaction hwM s (s + h)).comp measurable_sub_path).mul
    ((measurable_interaction hwM (s + h) (s + 2 * h)).comp measurable_sub_path)
  let G (p : (Plane × Plane) × (Plane × Plane)) := ENNReal.ofReal C * profilePair d l h p.1 p.2
  have htest (u v' : Plane × Plane) :
      (∫⁻ p, E p ∂((tiltedBridgeKernel s h q u).prod (tiltedBridgeKernel s h q v'))) ≤ G (u, v') := by
    rcases u with ⟨x, y⟩
    rcases v' with ⟨x', y'⟩
    apply ratio_tilted_pair_bound hh q x x' y y' hE
    refine (hbound hw hl hdl hh hh1 q x x' y y').trans (mul_le_mul_right ?_ _)
    change ENNReal.ofReal (C * logProfile d l h (x - x') * logProfile d l h (y - y')) ≤
      ENNReal.ofReal C * profilePair d l h (x, y) (x', y')
    rw [profilePair, ← ENNReal.ofReal_mul hC.le, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith only [sq_nonneg (logProfile d l h (x - x') - logProfile d l h (y - y')),
      sq_nonneg (logProfile d l h (x - x')), sq_nonneg (logProfile d l h (y - y'))]
  have hclamp (p : Path × Path) :
      E (Path.clamp s (s + 2 * h) p.1, Path.clamp s (s + 2 * h) p.2) = E p := by
    have he (a b : ℝ) (ha : s ≤ a) (hb : b ≤ s + 2 * h) (hab : a ≤ b) :
        interaction w a b (Path.clamp s (s + 2 * h) p.1 - Path.clamp s (s + 2 * h) p.2) =
          interaction w a b (p.1 - p.2) := by
      unfold interaction
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact congrArg w (congrArg₂ (· - ·)
        (Foundations.FeynmanKac.clamp_apply_of_mem p.1 (ha.trans hu.1) (hu.2.trans hb))
        (Foundations.FeynmanKac.clamp_apply_of_mem p.2 (ha.trans hu.1) (hu.2.trans hb)))
    have hh' : s + h ≤ s + 2 * h := by linarith
    have hh'' : s ≤ s + h := by linarith
    simp only [E, he _ _ le_rfl hh' hh'', he _ _ hh'' le_rfl hh']
  have hb := ratio_trimmed_pair_bound hh q μ hμ hE G htest
  simp_rw [hclamp] at hb
  refine hb.trans_eq ?_
  have hmeasure : Measurable (pathProfilePair d l h s (s + 2 * h)) :=
    measurable_pathProfilePair _ _ _ _ _
  exact lintegral_const_mul _ hmeasure

end KPZ.Removal.SmallTorus
