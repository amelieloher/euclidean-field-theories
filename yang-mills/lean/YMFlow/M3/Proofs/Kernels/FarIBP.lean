module

public import YMFlow.M3.Proofs.Kernels.ExtC
public import YMFlow.M3.Proofs.Kernels.Interp

/-!
# l.kernels, helper: decay of the lattice transforms of symbols vanishing near `0`

For `σ` smooth on `0 < ‖k‖ < 4`, zero where `|k| < 1`, with the boundary terms cancelling (`Face`):
`d_b ∫_B σe^{ik·d} = i∫_B ∂_bσ e^{ik·d}` (ExtC's `integral_gIBP_zero` with `n = 0`: the cutoff terms vanish
since `σχ̃ = 0`). Iterating, `|d_b|^m|∫_B σe^{ik·d}| ≤ ∫_B|∂_b^mσ|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The plain lattice transform `∫_B σ(k)e^{ik·d}`. -/
def latT (σ : (Dir → ℝ) → ℂ) (d : Dir → ℝ) : ℂ := ∫ k in Box, σ k * ek d k

/-- `σ` vanishes where `|k| < 1`. -/
def VanishB (σ : (Dir → ℝ) → ℂ) : Prop := ∀ k, esq k < 1 → σ k = 0

lemma VanishB.small {σ : (Dir → ℝ) → ℂ} (h : VanishB σ) {k : Dir → ℝ} (hk : ‖k‖ < 1 / 2) : σ k = 0 := by
  refine h k ?_
  have h1 := Lib.Poly.esq_le k
  have h2 : ‖k‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hk (norm_nonneg _) (by norm_num)
  linarith

lemma VanishB.eventually {σ : (Dir → ℝ) → ℂ} (h : VanishB σ) {k : Dir → ℝ} (hk : esq k < 1) :
    σ =ᶠ[nhds k] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_esq continuous_const).mem_nhds hk] with v hv
  exact h v hv

lemma VanishB.pd {σ : (Dir → ℝ) → ℂ} (h : VanishB σ) (b : Dir) : VanishB (pd b σ) := fun k hk => by
  show fderiv ℝ σ k (Pi.single b 1) = 0
  rw [(h.eventually hk).fderiv_eq]
  simp

lemma contDiffOn_pd {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om) (b : Dir) : ContDiffOn ℝ ∞ (pd b σ) Om :=
  (hσ.fderiv_of_isOpen isOpen_Om (by simp)).clm_apply contDiffOn_const

lemma integrableOn_vanish_mul {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om) (hz : VanishB σ)
    {h : (Dir → ℝ) → ℂ} (hh : Continuous h) : IntegrableOn (fun k => σ k * h k) Box := by
  have hcpt : IsCompact (Box ∩ {k | 1 / 4 ≤ ‖k‖}) :=
    (isCompact_closedBall 0 π).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : Box ∩ {k | 1 / 4 ≤ ‖k‖} ⊆ Om := fun k hk => by
    refine mem_Om_of_Box hk.1 ?_
    intro h; have := hk.2; simp only [h, Set.mem_setOf_eq, norm_zero] at this; norm_num at this
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn ((hσ.mono hsub).mul hh.continuousOn)
  refine integrableOn_of_bound ((continuousOn_Box_diff hσ).mul hh.continuousOn) (s := 0) (K := max M 0)
    (by norm_num) fun k hkB hk0 => ?_
  rw [Real.rpow_zero]
  rcases lt_or_ge ‖k‖ (1 / 4) with hk | hk
  · rw [hz.small (by linarith), zero_mul, norm_zero]; have := le_max_right M 0; linarith
  · have := hM k ⟨hkB, hk⟩
    rw [Pi.mul_apply] at this
    have := le_max_left M 0
    have := le_max_right M 0
    nlinarith

lemma bk_zero (χ : ℝ → ℝ) (k d : Dir → ℝ) : bk χ 0 k d = ek d k := by
  simp [bk_eq, Lib.Taylor.texp, ek]

lemma deriv_cutoff_eq_zero_of_ge {χ : ℝ → ℝ} (hχ : IsCutoff χ) {s : ℝ} (hs : 4 ≤ s) : deriv χ s = 0 := by
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < s by linarith)] with r hr
  rw [hχ.2.2.2 s hs]
  exact (hχ.2.1 r (le_of_lt hr)).1

lemma gIBP_zero_eq {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hz : VanishB σ) (b : Dir)
    (d k : Dir → ℝ) : gIBP χ 0 σ b d k = pd b σ k * ek d k + I * (d b : ℂ) * (σ k * ek d k) := by
  rcases lt_or_ge (esq k) 1 with h | h
  · simp only [gIBP, hz k h, (hz.pd b) k h]; ring
  · have h0 : χ (4 * esq k) = 0 := hχ.2.2.2 _ (by linarith)
    have h1 : cchi χ b k = 0 := by
      simp [cchi, deriv_cutoff_eq_zero_of_ge hχ (show 4 ≤ 4 * esq k by linarith)]
    simp only [gIBP, bk_eq, h0, h1, Complex.ofReal_zero, zero_mul, sub_zero, ek]
    ring

/-- **Plain integration by parts** on the box: `d_b T(σ)(d) = i T(∂_bσ)(d)`. -/
theorem latT_ibp {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om)
    (hz : VanishB σ) (b : Dir) {d : Dir → ℝ} (hface : Face σ b d) :
    (d b : ℂ) * latT σ d = I * latT (pd b σ) d := by
  have hpd := contDiffOn_pd hσ b
  have i1 := integrableOn_vanish_mul hpd.continuousOn (hz.pd b) (continuous_ek d)
  have i2 := (integrableOn_vanish_mul hσ.continuousOn hz (continuous_ek d)).const_mul (I * (d b : ℂ))
  have hint : IntegrableOn (gIBP χ 0 σ b d) Box :=
    (i1.add i2).congr_fun (fun k _ => (gIBP_zero_eq hχ hz b d k).symm) measurableSet_Box
  have h0 := integral_gIBP_zero hχ hσ hpd.continuousOn 0 hface hint
  rw [setIntegral_congr_fun measurableSet_Box (fun k _ => gIBP_zero_eq hχ hz b d k),
    integral_add i1 i2, integral_const_mul] at h0
  simp only [latT]
  linear_combination (-I) * h0 + ((d b : ℂ) * ∫ k in Box, σ k * ek d k) * Complex.I_mul_I

lemma latT_iter {χ : ℝ → ℝ} (hχ : IsCutoff χ) (b : Dir) {d : Dir → ℝ} (m : ℕ) :
    ∀ {σ : (Dir → ℝ) → ℂ}, ContDiffOn ℝ ∞ σ Om → VanishB σ → (∀ j, Face ((pd b)^[j] σ) b d) →
      (d b : ℂ) ^ m * latT σ d = I ^ m * latT ((pd b)^[m] σ) d := by
  induction m with
  | zero => intro σ _ _ _; simp
  | succ m ih =>
    intro σ hσ hz hface
    have h1 := latT_ibp hχ hσ hz b (hface 0)
    have h2 := ih (contDiffOn_pd hσ b) (hz.pd b) (fun j => by
      have := hface (j + 1); rwa [Function.iterate_succ_apply] at this)
    rw [Function.iterate_succ_apply]
    calc (d b : ℂ) ^ (m + 1) * latT σ d = (d b : ℂ) ^ m * ((d b : ℂ) * latT σ d) := by ring
      _ = (d b : ℂ) ^ m * (I * latT (pd b σ) d) := by rw [h1]
      _ = I * ((d b : ℂ) ^ m * latT (pd b σ) d) := by ring
      _ = I ^ (m + 1) * latT ((pd b)^[m] (pd b σ)) d := by rw [h2]; ring

lemma norm_latT_le (σ : (Dir → ℝ) → ℂ) (d : Dir → ℝ) : ‖latT σ d‖ ≤ ∫ k in Box, ‖σ k‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext k; rw [norm_mul, norm_ek, mul_one]

lemma one_add_pow_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M) := by
  rcases le_or_gt x 1 with h | h
  · calc (1 + x) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ ≤ 2 ^ M * (1 + x ^ M) := le_mul_of_one_le_right (by positivity)
          (by have := pow_nonneg hx M; linarith)
  · calc (1 + x) ^ M ≤ (2 * x) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
      _ = 2 ^ M * x ^ M := mul_pow _ _ _
      _ ≤ 2 ^ M * (1 + x ^ M) := by gcongr; linarith

/-- **Rapid decay** of the plain lattice transform of a symbol vanishing near `0`. -/
theorem latT_decay {χ : ℝ → ℝ} (hχ : IsCutoff χ) {σ : (Dir → ℝ) → ℂ} (hσ : ContDiffOn ℝ ∞ σ Om)
    (hz : VanishB σ) (D : Set (Dir → ℝ)) (hface : ∀ d ∈ D, ∀ b j, Face ((pd b)^[j] σ) b d) (M : ℕ) :
    ∃ C, ∀ d ∈ D, ‖latT σ d‖ * (1 + ‖d‖) ^ M ≤ C := by
  set A : ℕ → Dir → ℝ := fun m b => ∫ k in Box, ‖(pd b)^[m] σ k‖
  refine ⟨2 ^ M * (A 0 (0 : Dir) + ∑ b, A M b), fun d hd => ?_⟩
  obtain ⟨j, hj⟩ := Lib.Taylor.exists_norm_eq_abs d
  have h0 : ‖latT σ d‖ ≤ A 0 0 := norm_latT_le σ d
  have hM : ‖d‖ ^ M * ‖latT σ d‖ ≤ A M j := by
    have := latT_iter hχ j M hσ hz (hface d hd j)
    have h2 := congrArg norm this
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← hj] at h2
    rw [h2]
    exact norm_latT_le _ d
  have hsum : A M j ≤ ∑ b, A M b :=
    Finset.single_le_sum (f := fun b => A M b) (fun b _ => integral_nonneg fun _ => norm_nonneg _)
      (Finset.mem_univ j)
  have hp := one_add_pow_le M (norm_nonneg d)
  calc ‖latT σ d‖ * (1 + ‖d‖) ^ M ≤ ‖latT σ d‖ * (2 ^ M * (1 + ‖d‖ ^ M)) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = 2 ^ M * (‖latT σ d‖ + ‖d‖ ^ M * ‖latT σ d‖) := by ring
    _ ≤ 2 ^ M * (A 0 0 + ∑ b, A M b) := by gcongr; linarith

end YMFlow.M3.Proofs.Kernels
