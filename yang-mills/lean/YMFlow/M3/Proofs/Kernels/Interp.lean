module

public import YMFlow.M3.Proofs.Kernels.ClConv

/-!
# l.kernels, helper: smooth interpolation of rapidly decaying lattice functions

For a shifted lattice `{ptR z + δ}` and values `c z` decaying faster than every power, `F = Σ_z β(x - ptR z - δ)c_z`
(`β` a bump of radius `1/4`; at most one term near each point) is smooth, takes the values `c z`, and is in
every class `S^{s,0}`.
-/

@[expose] public section

noncomputable section

open Set Metric

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The bump: `1` on `‖x‖ ≤ 1/8`, support `‖x‖ < 1/4`. -/
def bI : ContDiffBump (0 : Dir → ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma bI_zero : bI (0 : Dir → ℝ) = 1 :=
  bI.one_of_mem_closedBall (mem_closedBall_self (by norm_num [bI]))

lemma iteratedFDeriv_bI_eq_zero (q : ℕ) {y : Dir → ℝ} (hy : 1 / 4 < ‖y‖) : iteratedFDeriv ℝ q bI y = 0 := by
  by_contra h
  have := support_iteratedFDeriv_subset q h
  rw [bI.tsupport_eq, mem_closedBall_zero_iff] at this
  have h2 : bI.rOut = 1 / 4 := rfl
  linarith

lemma bI_bound (q : ℕ) : ∃ B, 0 ≤ B ∧ ∀ y, ‖iteratedFDeriv ℝ q bI y‖ ≤ B := by
  obtain ⟨M, hM⟩ := (bI.contDiff.continuous_iteratedFDeriv (m := q)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (bI.hasCompactSupport.iteratedFDeriv q)
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

lemma bI_eq_zero {y : Dir → ℝ} (hy : 1 / 4 ≤ ‖y‖) : bI y = 0 :=
  bI.zero_of_le_dist (by rw [dist_zero_right]; exact hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolating terms. -/
def iTerm (δ : Dir → ℝ) (c : Pt ℤ → E) (z : Pt ℤ) (x : Dir → ℝ) : E := bI (x - (ptR z + δ)) • c z

/-- The interpolant. -/
def interp (δ : Dir → ℝ) (c : Pt ℤ → E) (x : Dir → ℝ) : E := ∑ᶠ z, iTerm δ c z x

lemma eq_of_near {δ x : Dir → ℝ} {z z' : Pt ℤ} (h : ‖x - (ptR z + δ)‖ < 1 / 2)
    (h' : ‖x - (ptR z' + δ)‖ < 1 / 2) : z = z' := by
  have h1 : ‖ptR z - ptR z'‖ < 1 := by
    calc ‖ptR z - ptR z'‖ = ‖(x - (ptR z' + δ)) - (x - (ptR z + δ))‖ := by congr 1; abel
      _ ≤ ‖x - (ptR z' + δ)‖ + ‖x - (ptR z + δ)‖ := norm_sub_le _ _
      _ < 1 := by linarith
  funext i
  have hi := (norm_le_pi_norm (ptR z - ptR z') i).trans_lt h1
  simp only [Pi.sub_apply, ptR, Real.norm_eq_abs] at hi
  have h2 : |((z i - z' i : ℤ) : ℝ)| < 1 := by push_cast; exact hi
  have h3 : |z i - z' i| < 1 := by exact_mod_cast h2
  have := abs_lt.1 h3
  omega

lemma iTerm_eq_zero (δ : Dir → ℝ) (c : Pt ℤ → E) {z : Pt ℤ} {y : Dir → ℝ} (hy : 1 / 4 ≤ ‖y - (ptR z + δ)‖) :
    iTerm δ c z y = 0 := by
  rw [iTerm, bI_eq_zero hy, zero_smul]

lemma contDiff_iTerm (δ : Dir → ℝ) (c : Pt ℤ → E) (z : Pt ℤ) : ContDiff ℝ ∞ (iTerm δ c z) :=
  (bI.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const

/-- Near each point the interpolant is one of its terms. -/
lemma interp_local (δ : Dir → ℝ) (c : Pt ℤ → E) (x : Dir → ℝ) : ∃ z0 : Pt ℤ,
    interp δ c =ᶠ[nhds x] iTerm δ c z0 := by
  by_cases h : ∃ z0, ‖x - (ptR z0 + δ)‖ < 1 / 2
  · obtain ⟨z0, h0⟩ := h
    refine ⟨z0, ?_⟩
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    refine finsum_eq_single _ z0 fun z hz => iTerm_eq_zero δ c ?_
    by_contra h4
    rw [not_le] at h4
    have : ‖x - (ptR z + δ)‖ < 1 / 2 := by
      calc ‖x - (ptR z + δ)‖ = ‖(x - y) + (y - (ptR z + δ))‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y - (ptR z + δ)‖ := norm_add_le _ _
        _ < 1 / 2 := by rw [norm_sub_rev]; linarith
    exact hz (eq_of_near this h0)
  · simp only [not_exists, not_lt] at h
    refine ⟨0, ?_⟩
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hz : ∀ z, iTerm δ c z y = 0 := fun z => iTerm_eq_zero δ c (by
      have := h z
      have e : ‖x - (ptR z + δ)‖ ≤ ‖x - y‖ + ‖y - (ptR z + δ)‖ := by
        calc ‖x - (ptR z + δ)‖ = ‖(x - y) + (y - (ptR z + δ))‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev x y] at e
      linarith)
    simp only [interp, hz, finsum_zero]

lemma contDiff_interp (δ : Dir → ℝ) (c : Pt ℤ → E) : ContDiff ℝ ∞ (interp δ c) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨z0, h⟩ := interp_local δ c x
  exact (contDiff_iTerm δ c z0).contDiffAt.congr_of_eventuallyEq h

lemma interp_apply (δ : Dir → ℝ) (c : Pt ℤ → E) (z : Pt ℤ) : interp δ c (ptR z + δ) = c z := by
  rw [interp, finsum_eq_single _ z fun z' hz' => iTerm_eq_zero δ c ?_]
  · simp [iTerm, bI_zero]
  · by_contra h4
    rw [not_le] at h4
    exact hz' (eq_of_near (lt_trans h4 (by norm_num)) (by simp))

lemma norm_iteratedFDeriv_iTerm_le (δ : Dir → ℝ) (c : Pt ℤ → E) (z : Pt ℤ) (q : ℕ) (x : Dir → ℝ) :
    ‖iteratedFDeriv ℝ q (iTerm δ c z) x‖ ≤ ‖c z‖ * ‖iteratedFDeriv ℝ q bI (x - (ptR z + δ))‖ := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (c z)
  have hL : ‖L‖ ≤ ‖c z‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le
  have e : iTerm δ c z = L ∘ fun x => bI (x - (ptR z + δ)) := by
    funext x; simp [iTerm, L]
  have hc : ContDiff ℝ ∞ fun x => bI (x - (ptR z + δ)) := bI.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [e]
  refine (L.norm_iteratedFDeriv_comp_left hc.contDiffAt (le_infty q)).trans ?_
  rw [iteratedFDeriv_comp_sub]
  exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- **Interpolation**: a lattice function decaying faster than every power is the restriction of a smooth function
in every class. -/
theorem isCl_interp (δ : Dir → ℝ) (c : Pt ℤ → E) (hc : ∀ M : ℕ, ∃ C, ∀ z, ‖c z‖ * (1 + ‖ptR z + δ‖) ^ M ≤ C)
    (s : ℝ) : IsCl s 0 (interp δ c) := by
  refine ⟨(contDiff_interp δ c).contDiffOn, fun q => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (q : ℝ) - s ≤ M := exists_nat_ge _
  obtain ⟨C, hC⟩ := hc M
  obtain ⟨B, hB0, hB⟩ := bI_bound q
  refine ⟨B * |C| * (4 : ℝ) ^ ((s - q) - -(M : ℝ)), fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx
  rw [iteratedFDerivWithin_Uo q (mem_Uo hx)]
  obtain ⟨z0, hz0⟩ := interp_local δ c x
  rw [(hz0.iteratedFDeriv ℝ q).eq_of_nhds]
  have h1 := norm_iteratedFDeriv_iTerm_le δ c z0 q x
  have h2 := wt_mono_s hx (show -(M : ℝ) ≤ s - q by linarith) 0
  simp only [wt, pow_zero, mul_one] at h2 ⊢
  rcases le_or_gt ‖x - (ptR z0 + δ)‖ (1 / 4) with h3 | h3
  · have h4 : ‖x‖ ≤ 1 + ‖ptR z0 + δ‖ := by
      have := norm_sub_norm_le x (ptR z0 + δ)
      linarith
    have h5 : ‖c z0‖ ≤ |C| * ‖x‖ ^ (-(M : ℝ)) := by
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc ‖c z0‖ * ‖x‖ ^ M ≤ ‖c z0‖ * (1 + ‖ptR z0 + δ‖) ^ M := by gcongr
        _ ≤ C := hC z0
        _ ≤ |C| := le_abs_self C
    calc ‖iteratedFDeriv ℝ q (iTerm δ c z0) x‖ ≤ ‖c z0‖ * B :=
          h1.trans (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
      _ ≤ |C| * ‖x‖ ^ (-(M : ℝ)) * B := mul_le_mul_of_nonneg_right h5 hB0
      _ ≤ |C| * ((4 : ℝ) ^ ((s - q) - -(M : ℝ)) * ‖x‖ ^ (s - q)) * B := by gcongr
      _ = _ := by ring
  · rw [iteratedFDeriv_bI_eq_zero q h3, norm_zero, mul_zero] at h1
    exact h1.trans (by positivity)

end YMFlow.M3.Proofs.Kernels
