module

public import YMFlow.M2.Proofs.CriticalField.LZ.Free
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Series.Series02

/-!
# l.criticalfield, helper: products of kernels on the free coordinates with polynomial weights

`kc k k' p q = Σ_a k(p,a) k'(a,q)`. For kernels bounded by `C xw(p)^m e^{-c d(p,q)}` (`WD`), the sums converge
absolutely and the product is again of this form (`wd_kc`); limits pass through the sums under uniform bounds
(`tendsto_kc`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {N : ℕ} {b : ℕ}

/-- The product of kernels. -/
def kc (k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ) (p q : FreeLinkZ b N) : ℂ := ∑' a, k p a * k' a q

/-- Decay `C xw(p)^m e^{-c d(p,q)}`. -/
def WD (k : FreeLinkZ b N → FreeLinkZ b N → ℂ) (m : ℕ) (C c : ℝ) : Prop :=
  ∀ p q, ‖k p q‖ ≤ C * xw b p ^ m * Real.exp (-(c * dC b p q))

theorem WD.mono {k : FreeLinkZ b N → FreeLinkZ b N → ℂ} {m : ℕ} {C c C' c' : ℝ} (h : WD k m C c) (hC : C ≤ C')
    (hc : c' ≤ c) : WD k m C' c' := fun p q => by
  have h0 : 0 ≤ ‖k p q‖ := norm_nonneg _
  have hp : 0 < xw b p ^ m := pow_pos (xw_pos b p) m
  have he : Real.exp (-(c * dC b p q)) ≤ Real.exp (-(c' * dC b p q)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (dC_nonneg b p q)))
  have hC0 : 0 ≤ C := by
    by_contra hneg; push Not at hneg
    have : C * xw b p ^ m * Real.exp (-(c * dC b p q)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg (mul_pos hp (Real.exp_pos _))
    linarith [h p q]
  calc ‖k p q‖ ≤ C * xw b p ^ m * Real.exp (-(c * dC b p q)) := h p q
    _ ≤ C' * xw b p ^ m * Real.exp (-(c * dC b p q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hp.le) (Real.exp_pos _).le
    _ ≤ C' * xw b p ^ m * Real.exp (-(c' * dC b p q)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (hC0.trans hC) hp.le)

theorem WD.mono_m {k : FreeLinkZ b N → FreeLinkZ b N → ℂ} {m m' : ℕ} {C c : ℝ} (h : WD k m C c) (hm : m ≤ m') :
    WD k m' C c := fun p q => by
  have hC0 : 0 ≤ C := by
    by_contra hneg; push Not at hneg
    have : C * xw b p ^ m * Real.exp (-(c * dC b p q)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg (mul_pos (pow_pos (xw_pos b p) m) (Real.exp_pos _))
    linarith [h p q, norm_nonneg (k p q)]
  refine (h p q).trans ?_
  have : xw b p ^ m ≤ xw b p ^ m' := pow_le_pow_right₀ (one_le_xw b p) hm
  gcongr

/-- Sums of `(1 + d)^j e^{-a d}` along the rows. -/
theorem sum_poly_exp (hb : 0 < b) {a : ℝ} (ha : 0 < a) (j : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ p : FreeLinkZ b N,
    Summable (fun q => (1 + dC b p q) ^ j * Real.exp (-(a * dC b p q))) ∧
      ∑' q, (1 + dC b p q) ^ j * Real.exp (-(a * dC b p q)) ≤ S := by
  obtain ⟨K, hK0, hK⟩ := Lib.Series.one_add_pow_le_exp (b := a / 2) (by positivity) j
  have hE := erows_dC (N := N) hb (a / 2) (by positivity)
  refine ⟨K * SdC b N (a / 2), mul_nonneg hK0 hE.1, fun p => ?_⟩
  have hdom : ∀ q, (1 + dC b p q) ^ j * Real.exp (-(a * dC b p q)) ≤ K * Real.exp (-(a / 2 * dC b p q)) := by
    intro q
    have h1 := hK (dC b p q) (dC_nonneg b p q)
    calc (1 + dC b p q) ^ j * Real.exp (-(a * dC b p q))
        ≤ K * Real.exp (a / 2 * dC b p q) * Real.exp (-(a * dC b p q)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * Real.exp (-(a / 2 * dC b p q)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hs : Summable fun q => K * Real.exp (-(a / 2 * dC b p q)) := ((hE.2 p).1).mul_left K
  have hs' : Summable fun q => (1 + dC b p q) ^ j * Real.exp (-(a * dC b p q)) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (pow_nonneg (by linarith [dC_nonneg b p q]) j)
      (Real.exp_pos _).le) hdom hs
  refine ⟨hs', (hs'.tsum_le_tsum hdom hs).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hE.2 p).2 hK0

/-- The pointwise bound of the terms of a product. -/
theorem kc_term_le {m m' : ℕ} {C C' c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (p a q : FreeLinkZ b N) :
    (C * xw b p ^ m * Real.exp (-(c * dC b p a))) * (C' * xw b a ^ m' * Real.exp (-(c' * dC b a q))) ≤
      |C| * |C'| * xw b p ^ (m + m') * Real.exp (-(min c c' / 2 * dC b p q)) *
        ((1 + dC b p a) ^ m' * Real.exp (-(min c c' / 2 * dC b p a))) := by
  set μ := min c c'
  have hμ : 0 < μ := lt_min hc hc'
  have hpa := dC_nonneg b p a
  have haq := dC_nonneg b a q
  have htri : dC b p q ≤ dC b p a + dC b a q := (pDist_dC b).tri p a q
  have hxa : xw b a ^ m' ≤ xw b p ^ m' * (1 + dC b p a) ^ m' := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (xw_pos b a).le (xw_le b p a) m'
  have he : Real.exp (-(c * dC b p a)) * Real.exp (-(c' * dC b a q)) ≤
      Real.exp (-(μ / 2 * dC b p q)) * Real.exp (-(μ / 2 * dC b p a)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : μ * dC b p a ≤ c * dC b p a := mul_le_mul_of_nonneg_right (min_le_left _ _) hpa
    have h2 : μ * dC b a q ≤ c' * dC b a q := mul_le_mul_of_nonneg_right (min_le_right _ _) haq
    nlinarith
  have hxp : 0 < xw b p := xw_pos b p
  have hxa0 : 0 ≤ xw b a ^ m' := pow_nonneg (xw_pos b a).le m'
  calc (C * xw b p ^ m * Real.exp (-(c * dC b p a))) * (C' * xw b a ^ m' * Real.exp (-(c' * dC b a q)))
      ≤ |(C * xw b p ^ m * Real.exp (-(c * dC b p a))) * (C' * xw b a ^ m' * Real.exp (-(c' * dC b a q)))| :=
        le_abs_self _
    _ = (|C| * xw b p ^ m * Real.exp (-(c * dC b p a))) * (|C'| * xw b a ^ m' * Real.exp (-(c' * dC b a q))) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          abs_of_pos (pow_pos hxp m), abs_of_nonneg hxa0]
    _ = |C| * |C'| * xw b p ^ m * xw b a ^ m' *
          (Real.exp (-(c * dC b p a)) * Real.exp (-(c' * dC b a q))) := by ring
    _ ≤ |C| * |C'| * xw b p ^ m * (xw b p ^ m' * (1 + dC b p a) ^ m') *
          (Real.exp (-(μ / 2 * dC b p q)) * Real.exp (-(μ / 2 * dC b p a))) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- **Products of decaying kernels.** -/
theorem wd_kc (hb : 0 < b) {m m' : ℕ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') : ∃ S : ℝ, 0 ≤ S ∧
    ∀ {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ} {C C' : ℝ}, WD k m C c → WD k' m' C' c' →
      (∀ p q, Summable fun a => ‖k p a * k' a q‖) ∧ WD (kc k k') (m + m') (|C| * |C'| * S) (min c c' / 2) := by
  obtain ⟨S, hS0, hS⟩ := sum_poly_exp (N := N) hb (a := min c c' / 2) (by positivity) m'
  refine ⟨S, hS0, fun {k k' C C'} hk hk' => ?_⟩
  have hdom : ∀ p q a, ‖k p a * k' a q‖ ≤ |C| * |C'| * xw b p ^ (m + m') *
      Real.exp (-(min c c' / 2 * dC b p q)) * ((1 + dC b p a) ^ m' * Real.exp (-(min c c' / 2 * dC b p a))) := by
    intro p q a
    rw [norm_mul]
    exact (mul_le_mul (hk p a) (hk' a q) (norm_nonneg _) ((norm_nonneg _).trans (hk p a))).trans
      (kc_term_le hc hc' p a q)
  have hsum : ∀ p q, Summable fun a => ‖k p a * k' a q‖ := fun p q =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom p q) (((hS p).1).mul_left _)
  refine ⟨hsum, fun p q => ?_⟩
  refine (norm_tsum_le_tsum_norm (hsum p q)).trans ?_
  refine ((hsum p q).tsum_le_tsum (hdom p q) (((hS p).1).mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h0 : 0 ≤ |C| * |C'| * xw b p ^ (m + m') * Real.exp (-(min c c' / 2 * dC b p q)) := by
    have := pow_pos (xw_pos b p) (m + m'); positivity
  calc |C| * |C'| * xw b p ^ (m + m') * Real.exp (-(min c c' / 2 * dC b p q)) *
        ∑' a, (1 + dC b p a) ^ m' * Real.exp (-(min c c' / 2 * dC b p a))
      ≤ |C| * |C'| * xw b p ^ (m + m') * Real.exp (-(min c c' / 2 * dC b p q)) * S :=
        mul_le_mul_of_nonneg_left (hS p).2 h0
    _ = _ := by ring

/-- **Limits of products** under uniform bounds. -/
theorem tendsto_kc (hb : 0 < b) {m m' : ℕ} {C C' c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {k k' : FreeLinkZ b N → FreeLinkZ b N → ℂ} {kR k'R : ℕ → FreeLinkZ b N → FreeLinkZ b N → ℂ}
    (hk : ∀ R, WD (kR R) m C c) (hk' : ∀ R, WD (k'R R) m' C' c')
    (hl : ∀ p q, Tendsto (fun R => kR R p q) atTop (𝓝 (k p q)))
    (hl' : ∀ p q, Tendsto (fun R => k'R R p q) atTop (𝓝 (k' p q))) (p q : FreeLinkZ b N) :
    Tendsto (fun R => kc (kR R) (k'R R) p q) atTop (𝓝 (kc k k' p q)) := by
  obtain ⟨S, -, hS⟩ := sum_poly_exp (N := N) hb (a := min c c' / 2) (by positivity) m'
  refine tendsto_tsum_of_dominated_convergence (bound := fun a => |C| * |C'| * xw b p ^ (m + m') *
      Real.exp (-(min c c' / 2 * dC b p q)) * ((1 + dC b p a) ^ m' * Real.exp (-(min c c' / 2 * dC b p a))))
    (((hS p).1).mul_left _) (fun a => (hl p a).mul (hl' a q)) (Eventually.of_forall fun R a => ?_)
  rw [norm_mul]
  exact (mul_le_mul (hk R p a) (hk' R a q) (norm_nonneg _) ((norm_nonneg _).trans (hk R p a))).trans
    (kc_term_le hc hc' p a q)

end YMFlow.M2.Proofs.CriticalField
