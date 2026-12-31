module

public import Phi44Eps.Defs.S10.Weights
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The scalar equation and the two weights of the proof of Proposition 10.2

Paper `paper/phi44eps.tex`, lines 3493–3506. The linear equation for the difference of the couplings is integrated with a barrier `K R^{-σ}` in place of the integral of the paper. The weights are
`(ε² + R^{-θ})⁻¹` (Step 1) and `min(R,r₀)^ϖ` (Step 2).
-/

public section

open Set
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace CriticalDecay

private theorem barrier_upper {p q σ L F K : ℝ} (hp : 0 < p) (hpq : p ≤ q) {D a f : ℝ → ℝ} (hD : ∀ R ∈ Icc p q, HasDerivAt D (R⁻¹ * (a R * D R + f R)) R)
    (ha : ∀ R ∈ Icc p q, a R ≤ -L) (hf : ∀ R ∈ Icc p q, f R ≤ F * R ^ (-σ)) (hK : 0 ≤ K) (hF : F < K * (L - σ)) (h0 : D p ≤ K * p ^ (-σ)) : D q ≤ K * q ^ (-σ) := by
  have hB : ∀ x ∈ Icc p q, HasDerivAt (fun x : ℝ => K * x ^ (-σ)) (K * (-σ * x ^ (-σ - 1))) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl (hp.trans_le hx.1).ne')).const_mul K
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := D) (f' := fun R => R⁻¹ * (a R * D R + f R)) (B := fun x => K * x ^ (-σ)) (B' := fun x => K * (-σ * x ^ (-σ - 1)))
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt) (fun x hx => (hD x (Ico_subset_Icc_self hx)).hasDerivWithinAt) h0
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt) (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (fun x hx hx' => ?_) (right_mem_Icc.2 hpq)
  have hx1 := Ico_subset_Icc_self hx
  have hx0 : 0 < x := hp.trans_le hx.1
  have hP : 0 < x ^ (-σ) := Real.rpow_pos_of_pos hx0 _
  have e1 : x ^ (-σ - 1) = x⁻¹ * x ^ (-σ) := by rw [Real.rpow_sub_one hx0.ne', div_eq_inv_mul]
  have e2 : K * (-σ * x ^ (-σ - 1)) = x⁻¹ * (-σ * K * x ^ (-σ)) := by rw [e1]; ring
  rw [e2]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 hx0)
  have h1 : a x * D x ≤ -L * (K * x ^ (-σ)) := by
    rw [hx']
    exact mul_le_mul_of_nonneg_right (ha x hx1) (mul_nonneg hK hP.le)
  have h2 := hf x hx1
  have h3 := mul_lt_mul_of_pos_right hF hP
  calc a x * D x + f x ≤ -L * (K * x ^ (-σ)) + F * x ^ (-σ) := add_le_add h1 h2
    _ < -L * (K * x ^ (-σ)) + K * (L - σ) * x ^ (-σ) := by linarith only [h3]
    _ = _ := by ring

/-- A solution of `R D' = a D + f` with `a ≤ -L` and `|f| ≤ F R^{-σ}` stays below `K R^{-σ}`, if `F < K(L - σ)`. -/
theorem abs_le_barrier {p q σ L F K : ℝ} (hp : 0 < p) (hpq : p ≤ q) {D a f : ℝ → ℝ} (hD : ∀ R ∈ Icc p q, HasDerivAt D (R⁻¹ * (a R * D R + f R)) R)
    (ha : ∀ R ∈ Icc p q, a R ≤ -L) (hf : ∀ R ∈ Icc p q, |f R| ≤ F * R ^ (-σ)) (hK : 0 ≤ K) (hF : F < K * (L - σ)) (h0 : |D p| ≤ K * p ^ (-σ)) :
    |D q| ≤ K * q ^ (-σ) := by
  refine abs_le'.2 ⟨barrier_upper hp hpq hD ha (fun R hR => (le_abs_self _).trans (hf R hR)) hK hF ((le_abs_self _).trans h0), ?_⟩
  refine barrier_upper (D := fun R => -D R) (f := fun R => -f R) hp hpq (fun R hR => ?_) ha (fun R hR => (neg_le_abs _).trans (hf R hR)) hK hF ((neg_le_abs _).trans h0)
  exact (hD R hR).neg.congr_deriv (by ring)

theorem mem_window {R : ℝ} : R ∈ lengthWindow ⊤ ↔ 1 ≤ R := by rw [lengthWindow_top, mem_Ici]

/-- For the infinite window the last term of `𝓘` vanishes. -/
theorem comparisonInitial_top (ε : ℝ) (w : ℝ → ℝ) (d : ℝ≥0∞) : comparisonInitial ε ⊤ w d = ENNReal.ofReal (w 1) * (d + ENNReal.ofReal (ε ^ 2)) := by
  simp [comparisonInitial, weightedSup]

theorem le_weightedSup {w : ℝ → ℝ} {F : ℝ → ℝ≥0∞} {R : ℝ} (hR : 1 ≤ R) : ENNReal.ofReal (w R) * F R ≤ weightedSup ⊤ w F :=
  le_iSup₂ (f := fun (R : ℝ) (_ : R ∈ lengthWindow ⊤) => ENNReal.ofReal (w R) * F R) R (mem_window.2 hR)

/-- A bound of the weighted norm of a number. -/
theorem weightedSup_abs_le {w D : ℝ → ℝ} {B : ℝ} (hw : ∀ R, 1 ≤ R → 0 ≤ w R) (h : ∀ R, 1 ≤ R → w R * |D R| ≤ B) : weightedSup ⊤ w (fun R => ENNReal.ofReal |D R|) ≤ ENNReal.ofReal B :=
  iSup₂_le fun R hR => by
    rw [← ENNReal.ofReal_mul (hw R (mem_window.1 hR))]
    exact ENNReal.ofReal_le_ofReal (h R (mem_window.1 hR))

/-- The weight `(ε² + R^{-θ})⁻¹` of Step 1. -/
theorem isComparisonWeight_waiting {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) : IsComparisonWeight θ ⊤ fun R => (ε ^ 2 + R ^ (-θ))⁻¹ := by
  have hpos : ∀ R : ℝ, 1 ≤ R → 0 < ε ^ 2 + R ^ (-θ) := fun R hR => by
    have := Real.rpow_pos_of_pos (one_pos.trans_le hR) (-θ)
    positivity
  refine ⟨fun R hR => inv_pos.2 (hpos R (mem_window.1 hR)), ⟨(ε ^ 2)⁻¹, fun R hR => ?_⟩, ?_, fun r hr R hR hrR => ?_, fun r hr R hR hrR => ?_⟩
  · have := Real.rpow_nonneg (zero_le_one.trans (mem_window.1 hR)) (-θ)
    exact inv_anti₀ (by positivity) (by linarith)
  · intro R hR
    have h1 := mem_window.1 hR
    exact ((continuousAt_const.add (Real.continuousAt_rpow_const R (-θ) (Or.inl (by linarith)))).inv₀ (hpos R h1).ne').continuousWithinAt
  · have h1 := mem_window.1 hr
    have h2 := mem_window.1 hR
    rw [inv_div_inv]
    refine ((div_le_one (by linarith)).2 hrR).trans ((one_le_div (hpos R h2)).2 ?_)
    have := Real.rpow_le_rpow_of_nonpos (by linarith) hrR (by linarith : -θ ≤ 0)
    linarith
  · have h1 := mem_window.1 hr
    have h2 := mem_window.1 hR
    have hq : 1 ≤ (R / r) ^ θ := Real.one_le_rpow ((one_le_div (by linarith)).2 hrR) hθ.le
    rw [inv_div_inv, div_le_iff₀ (hpos R h2), mul_add]
    refine add_le_add (le_mul_of_one_le_left (by positivity) hq) (le_of_eq ?_)
    rw [Real.div_rpow (by linarith) (by linarith), Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    have := Real.rpow_pos_of_pos (by linarith : 0 < R) θ
    field_simp

/-- The weight `min(R,r₀)^ϖ` of Step 2. -/
theorem isComparisonWeight_min {ϖ θ r₀ : ℝ} (hϖ : 0 ≤ ϖ) (hϖθ : ϖ ≤ θ) (hr₀ : 1 ≤ r₀) : IsComparisonWeight θ ⊤ fun R => min R r₀ ^ ϖ := by
  have hpos : ∀ R : ℝ, 1 ≤ R → 0 < min R r₀ := fun R hR => lt_min (by linarith) (by linarith)
  refine ⟨fun R hR => Real.rpow_pos_of_pos (hpos R (mem_window.1 hR)) _, ⟨r₀ ^ ϖ, fun R hR => ?_⟩, ?_, fun r hr R hR hrR => ?_, fun r hr R hR hrR => ?_⟩
  · exact Real.rpow_le_rpow (hpos R (mem_window.1 hR)).le (min_le_right _ _) hϖ
  · exact ((continuous_id.min continuous_const).rpow_const fun _ => Or.inr hϖ).continuousOn
  · have h1 := mem_window.1 hr
    have h2 := mem_window.1 hR
    exact ((div_le_one (by linarith)).2 hrR).trans ((one_le_div (Real.rpow_pos_of_pos (hpos r h1) _)).2 (Real.rpow_le_rpow (hpos r h1).le (min_le_min_right _ hrR) hϖ))
  · have h1 := mem_window.1 hr
    have h2 := mem_window.1 hR
    have hr0 : 0 < r := by linarith
    have hq : 1 ≤ R / r := (one_le_div hr0).2 hrR
    rw [← Real.div_rpow (hpos R h2).le (hpos r h1).le]
    refine (Real.rpow_le_rpow (div_nonneg (hpos R h2).le (hpos r h1).le) ?_ hϖ).trans (Real.rpow_le_rpow_of_exponent_le hq hϖθ)
    rw [div_le_iff₀ (hpos r h1)]
    rcases le_total r r₀ with h | h
    · rw [min_eq_left h, div_mul_cancel₀ _ hr0.ne']
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left (by linarith) hq)

end CriticalDecay

end Phi44Eps.Proofs
