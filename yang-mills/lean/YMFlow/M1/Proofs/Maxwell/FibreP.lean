module

public import YMFlow.M1.Proofs.Maxwell.FibreT
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Torus.Torus08

/-!
# The part `Φ = I_m - χ S` of Statement 4.18 (helper of Maxwell)

`Φ = a₁ (Ĝ^r)₀₀ + a₀ (Ĝ^r)₁₁ + (1 - χ) S`. On the line `x ↦ (y, x)`, near `‖k‖ < ϱ₂` the first term
is holomorphic and bounded on discs of a fixed radius (Statement 4.11(a)), and `(1 - χ) S` vanishes
for `‖k‖ < ϱ/2` and is bounded on discs of radius `ϱ/16` otherwise (Step 3); for `‖k‖ ≥ ϱ₂`,
`Φ = I_m` is holomorphic and bounded on discs of a fixed radius (Statement 4.11(e)), and
`2π`-periodic (Statement 4.11(o)). Hence `|∂⁵Φ| ≤ K` and `|∫_{[-π,π]⁴} Φ e_R| ≤ C R⁻⁵`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

/-- The hypotheses of Statement 4.11 (a), (e), (o) used for `Φ`. -/
structure HypP (b r m : ℕ) (w0 CA ρ2 wa CE : ℝ) : Prop where
  hb : 1 ≤ b
  hw0 : 0 < w0
  hwa : 0 < wa
  hCA : 0 ≤ CA
  hCE : 0 ≤ CE
  holo : Analytic.HoloOn (Greg b r m) (OmegaW w0)
  bdA : ∀ z ∈ OmegaW w0, mnorm (Greg b r m z) ≤ CA
  far : ∀ z ∈ awayA (ρ2 / 2) ∩ stripS wa, InDm b m z ∧ mnorm (Ghat b r m z) ≤ CE
  per : ∀ z, InDm b m z → Ghat b r m (Analytic.shift2pi 3 z) = Ghat b r m z

/-- The radius of the discs away from the origin. -/
def rE (ρ2 wa : ℝ) : ℝ := min (ρ2 / 4) (wa / 2)

/-- The constant of `|∂⁵Φ| ≤ K`. -/
def KP (CA CE Cb ρ ρ2 w0 wa Bχ : ℝ) : ℝ :=
  120 * (8 * CA) / Lib.Torus.rA w0 ^ 5 + 3840 * (1 + Bχ / ρ ^ 5) * (192 * Cb + 84) / (ρ / 16) ^ 5 +
    120 * (8 * CE) / rE ρ2 wa ^ 5

theorem norm_hsqc_le (t : ℝ) : ‖(hsqc t : ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hsqc_nonneg t)]
  exact hsqc_le_four t

theorem norm_comb_le (t0 t1 : ℝ) {M : Matrix Dir Dir ℂ} {C : ℝ} (hM : mnorm M ≤ C) :
    ‖(hsqc t1 : ℂ) * M 0 0 + (hsqc t0 : ℂ) * M 1 1‖ ≤ 8 * C := by
  have h0 := (Lib.Misc.norm_entry_le_mnorm M 0 0).trans hM
  have h1 := (Lib.Misc.norm_entry_le_mnorm M 1 1).trans hM
  have hC : 0 ≤ C := (norm_nonneg _).trans h0
  calc ‖(hsqc t1 : ℂ) * M 0 0 + (hsqc t0 : ℂ) * M 1 1‖ ≤
        ‖(hsqc t1 : ℂ)‖ * ‖M 0 0‖ + ‖(hsqc t0 : ℂ)‖ * ‖M 1 1‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ 4 * C + 4 * C := by gcongr <;> exact norm_hsqc_le _
    _ = 8 * C := by ring

theorem abs_re_le (x : ℝ) (ζ : ℂ) : |ζ.re| ≤ |x| + ‖ζ - x‖ := by
  have h : ζ.re = x + (ζ - x).re := by simp
  rw [h]
  linarith [abs_add_le x (ζ - x).re, Complex.abs_re_le_norm (ζ - x)]

theorem abs_re_ge (x : ℝ) (ζ : ℂ) : |x| - ‖ζ - x‖ ≤ |ζ.re| := by
  have h : (x : ℝ) = ζ.re - (ζ - x).re := by simp
  have h2 : |x| ≤ |ζ.re| + |(ζ - x).re| := by
    conv_lhs => rw [h]
    exact abs_sub _ _
  linarith [Complex.abs_re_le_norm (ζ - x)]

theorem abs_im_le (x : ℝ) (ζ : ℂ) : |ζ.im| ≤ ‖ζ - x‖ := by
  have h : ζ.im = (ζ - x).im := by simp
  rw [h]
  exact Complex.abs_im_le_norm _

theorem zpt_mem_OmegaW {w0 : ℝ} (hw : 0 < w0) {y : Fin 3 → ℝ} {x : ℝ} {ζ : ℂ}
    (hk : ‖Lib.Laplace.kpt y x‖ ≤ 1 / 4) (hζ : ‖ζ - x‖ ≤ Lib.Torus.rA w0) : zpt y ζ ∈ OmegaW w0 := by
  have hr1 : Lib.Torus.rA w0 < w0 := by unfold Lib.Torus.rA; have := min_le_left w0 1; linarith
  have hr2 : Lib.Torus.rA w0 ≤ 1 / 2 := by unfold Lib.Torus.rA; have := min_le_right w0 1; linarith
  refine ⟨fun α => ?_, fun α => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) α
    · rw [zpt_last]
      exact (abs_im_le x ζ).trans_lt (by linarith)
    · simp [hw]
  · refine Fin.lastCases ?_ (fun j => ?_) α
    · rw [zpt_last]
      linarith [abs_re_le x ζ, Lib.Laplace.abs_le_norm_kpt y x, Real.two_le_pi]
    · simp only [zpt_castSucc, Complex.ofReal_re]
      linarith [Lib.Laplace.abs_y_le_norm_kpt y x j, Real.two_le_pi]

theorem exists_coord_ge {ρ2 : ℝ} (hρ : 0 < ρ2) {y : Fin 3 → ℝ} {x : ℝ} (hk : ρ2 ≤ ‖Lib.Laplace.kpt y x‖) :
    ∃ α : Dir, ρ2 ≤ |Lib.Laplace.kpt y x α| := by
  by_contra h
  simp only [not_exists, not_le] at h
  exact absurd ((pi_norm_lt_iff hρ).2 fun α => by rw [Real.norm_eq_abs]; exact h α) (not_lt.2 hk)

theorem zpt_mem_far {ρ2 w : ℝ} (hρ : 0 < ρ2) (hρ1 : ρ2 ≤ 1 / 4) (hw : 0 < w) {y : Fin 3 → ℝ}
    (hy : y ∈ Lib.Laplace.box3) {x : ℝ} (hx : |x| < Real.pi + 1 / 4) (hk : ρ2 ≤ ‖Lib.Laplace.kpt y x‖) {ζ : ℂ}
    (hζ : ‖ζ - x‖ ≤ rE ρ2 w) : zpt y ζ ∈ awayA (ρ2 / 2) ∩ stripS w := by
  have hr1 : rE ρ2 w ≤ ρ2 / 4 := min_le_left _ _
  have hr2 : rE ρ2 w ≤ w / 2 := min_le_right _ _
  refine ⟨?_, fun α => ?_⟩
  · obtain ⟨α, hα⟩ := exists_coord_ge hρ hk
    revert hα
    refine Fin.lastCases (fun hα => ?_) (fun j hα => ?_) α
    · rw [Lib.Laplace.kpt_last] at hα
      refine mem_awayA (Fin.last 3) ?_ ?_ <;> rw [zpt_last]
      · linarith [abs_re_ge x ζ]
      · linarith [abs_re_le x ζ, Real.two_le_pi]
    · rw [Lib.Laplace.kpt_castSucc] at hα
      have hyj : |y j| ≤ Real.pi := abs_le.2 (hy j (mem_univ j))
      refine mem_awayA j.castSucc ?_ ?_ <;> simp only [zpt_castSucc, Complex.ofReal_re]
      · linarith
      · linarith [Real.two_le_pi]
  · refine Fin.lastCases ?_ (fun j => ?_) α
    · rw [zpt_last]
      exact (abs_im_le x ζ).trans_lt (by linarith)
    · simp [hw]

theorem zpt_add_two_pi (y : Fin 3 → ℝ) (ζ : ℂ) :
    zpt y (ζ + 2 * (Real.pi : ℂ)) = Analytic.shift2pi 3 (zpt y ζ) := by
  rw [zpt_eq, zpt_eq y ζ]
  unfold Analytic.shift2pi
  rw [add_smul]
  abel

section P

variable {b r m : ℕ} {w0 CA ρ2 wa CE Cb ρ : ℝ} {y : Fin 3 → ℝ}

/-- The regular part on the line through `(y, ·)`. -/
def gR (b r m : ℕ) (y : Fin 3 → ℝ) (ζ : ℂ) : ℂ := Rz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ)

/-- The singular part on the line through `(y, ·)`. -/
def gS (b r m : ℕ) (y : Fin 3 → ℝ) (ζ : ℂ) : ℂ := Sz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ)

/-- `I_m` on the line through `(y, ·)`. -/
def gG (b r m : ℕ) (y : Fin 3 → ℝ) (ζ : ℂ) : ℂ := Gz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ)

/-- `Φ` on the line `x ↦ (y, x)`. -/
def uP (b r m : ℕ) (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  gR b r m y x + ((1 - cutF ρ (cY ρ y) x : ℝ) : ℂ) * gS b r m y x

/-- `Φ = a₁ (Ĝ^r)₀₀ + a₀ (Ĝ^r)₁₁ + (1 - χ) S` on `ℝ⁴`. -/
def Pk (b r m : ℕ) (ρ : ℝ) (k : Dir → ℝ) : ℂ :=
  Rz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k) +
    ((1 - chiK ρ k : ℝ) : ℂ) * Sz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k)

theorem Pk_kpt (y : Fin 3 → ℝ) (x : ℝ) : Pk b r m ρ (Lib.Laplace.kpt y x) = uP b r m ρ y x := by
  unfold Pk uP gR gS
  rw [chiK_kpt, Lib.Laplace.kpt_zero, Lib.Laplace.kpt_one, realK_kpt]

theorem uP_eq (hb : 1 ≤ b) (t : ℝ) :
    uP b r m ρ y t = gG b r m y t - (cutF ρ (cY ρ y) t : ℂ) * gS b r m y t := by
  unfold uP gG gR gS
  rw [Gz_eq b r m hb]
  push_cast
  ring

theorem gR_disc (HP : HypP b r m w0 CA ρ2 wa CE) {x : ℝ} (hk : ‖Lib.Laplace.kpt y x‖ ≤ 1 / 4) :
    DifferentiableOn ℂ (gR b r m y) (closedBall (x : ℂ) (Lib.Torus.rA w0)) ∧
    ∀ ζ ∈ closedBall (x : ℂ) (Lib.Torus.rA w0), ‖gR b r m y ζ‖ ≤ 8 * CA := by
  have hmem : ∀ ζ ∈ closedBall (x : ℂ) (Lib.Torus.rA w0), zpt y ζ ∈ OmegaW w0 := fun ζ hζ => by
    rw [mem_closedBall, dist_eq_norm] at hζ
    exact zpt_mem_OmegaW HP.hw0 hk hζ
  refine ⟨?_, fun ζ hζ => norm_comb_le _ _ (HP.bdA _ (hmem ζ hζ))⟩
  have h : ∀ i, DifferentiableOn ℂ (fun ζ => Greg b r m (zpt y ζ) i i) (closedBall (x : ℂ) (Lib.Torus.rA w0)) :=
    fun i => (HP.holo i i).comp (differentiable_zpt y).differentiableOn hmem
  unfold gR Rz
  exact ((h 0).const_mul _).add ((h 1).const_mul _)

theorem gS_disc (H : Hyp3 b r m Cb ρ2) {x : ℝ} (hk0 : 0 < ‖Lib.Laplace.kpt y x‖) (hk : ‖Lib.Laplace.kpt y x‖ < ρ2) :
    DifferentiableOn ℂ (gS b r m y) (closedBall (x : ℂ) (‖Lib.Laplace.kpt y x‖ / 8)) ∧
    ∀ ζ ∈ closedBall (x : ℂ) (‖Lib.Laplace.kpt y x‖ / 8), ‖gS b r m y ζ‖ ≤ 192 * Cb + 84 := by
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩ <;> rw [mem_closedBall, dist_eq_norm] at hζ
  · obtain ⟨hP, -, -, -⟩ := step3 H hk0 hk hζ
    exact ((differentiableAt_Sz b r m _ _ hP).comp ζ (differentiable_zpt y ζ)).differentiableWithinAt
  · exact (step3 H hk0 hk hζ).2.2.2

theorem gG_disc (HP : HypP b r m w0 CA ρ2 wa CE) (hρ : 0 < ρ2) (hρ1 : ρ2 ≤ 1 / 4) (hy : y ∈ Lib.Laplace.box3)
    {x : ℝ} (hx : |x| < Real.pi + 1 / 4) (hk : ρ2 ≤ ‖Lib.Laplace.kpt y x‖) :
    DifferentiableOn ℂ (gG b r m y) (closedBall (x : ℂ) (rE ρ2 wa)) ∧
    ∀ ζ ∈ closedBall (x : ℂ) (rE ρ2 wa), ‖gG b r m y ζ‖ ≤ 8 * CE ∧ InDm b m (zpt y ζ) := by
  have hmem : ∀ ζ ∈ closedBall (x : ℂ) (rE ρ2 wa), InDm b m (zpt y ζ) ∧
      mnorm (Ghat b r m (zpt y ζ)) ≤ CE := fun ζ hζ => by
    rw [mem_closedBall, dist_eq_norm] at hζ
    exact HP.far _ (zpt_mem_far hρ hρ1 HP.hwa hy hx hk hζ)
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ⟨norm_comb_le _ _ (hmem ζ hζ).2, (hmem ζ hζ).1⟩⟩
  exact ((differentiableAt_Gz b r m _ _ (hmem ζ hζ).1).comp ζ
    (differentiable_zpt y ζ)).differentiableWithinAt

theorem rA_le_one : Lib.Torus.rA w0 ≤ 1 := by
  unfold Lib.Torus.rA; have := min_le_right w0 1; linarith

theorem rE_pos (hρ : 0 < ρ2) (hw : 0 < wa) : 0 < rE ρ2 wa := by
  unfold rE; exact lt_min (by positivity) (by positivity)

theorem rE_le_one (hρ1 : ρ2 ≤ 1 / 4) : rE ρ2 wa ≤ 1 := by
  unfold rE; have := min_le_left (ρ2 / 4) (wa / 2); linarith

theorem uP_eventually_gG (hb : 1 ≤ b) (hρ : 0 < ρ) {x : ℝ} (h : ρ < ‖Lib.Laplace.kpt y x‖) :
    uP b r m ρ y =ᶠ[𝓝 x] fun t : ℝ => gG b r m y t := by
  filter_upwards [fibre_cut_zero hρ h] with t ht
  rw [uP_eq hb, ht]
  simp

theorem contDiffAt_uP (HP : HypP b r m w0 CA ρ2 wa CE) (H3 : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ)
    (hρ2 : ρ < ρ2) (hy : y ∈ Lib.Laplace.box3) (hy0 : y 0 ≠ 0) {x : ℝ} (hx : |x| < Real.pi + 1 / 4) :
    ContDiffAt ℝ 5 (uP b r m ρ y) x := by
  have hρ2' := H3.2.1
  have hρ21 := H3.2.2.1
  rcases lt_or_ge ‖Lib.Laplace.kpt y x‖ ρ2 with h | h
  · have hk0 := norm_kpt_pos hy0 x
    have h1 : ContDiffAt ℝ 5 (fun t : ℝ => gR b r m y t) x :=
      contDiffAt_ofReal_comp isOpen_ball ((gR_disc HP (by linarith)).1.mono ball_subset_closedBall)
        (mem_ball_self (Lib.Torus.rA_pos HP.hw0)) 5
    have h2 : ContDiffAt ℝ 5 (fun t : ℝ => gS b r m y t) x :=
      contDiffAt_ofReal_comp isOpen_ball ((gS_disc H3 hk0 h).1.mono ball_subset_closedBall)
        (mem_ball_self (by positivity)) 5
    have h3 : ContDiffAt ℝ 5 (fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_cutF ρ _ 5))).contDiffAt
    exact h1.add (h3.mul h2)
  · exact (contDiffAt_ofReal_comp isOpen_ball
      ((gG_disc HP hρ2' hρ21 hy hx h).1.mono ball_subset_closedBall)
      (mem_ball_self (rE_pos hρ2' HP.hwa)) 5).congr_of_eventuallyEq
      (uP_eventually_gG HP.hb hρ (by linarith))

private lemma near_S_le (H3 : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (hy0 : y 0 ≠ 0) {x : ℝ}
    (h : ‖Lib.Laplace.kpt y x‖ < ρ2) :
    ‖iteratedDeriv 5 (fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ) * gS b r m y t) x‖ ≤
      3840 * (1 + Bχ / ρ ^ 5) * (192 * Cb + 84) / (ρ / 16) ^ 5 := by
  have hC := H3.1
  have hρ1 : ρ ≤ 1 := by linarith [H3.2.2.1]
  have hB0 : 0 ≤ Bχ := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hk0 := norm_kpt_pos hy0 x
  obtain ⟨hgS, hMS⟩ := gS_disc H3 hk0 h
  rcases lt_or_ge ‖Lib.Laplace.kpt y x‖ (ρ / 2) with h' | h'
  · have hz : (fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ) * gS b r m y t) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [fibre_cut_one hρ h'] with t ht
      simp [ht]
    rw [iteratedDeriv_eq_zero_of_eventually hz 5, norm_zero]
    positivity
  · have hsub : closedBall (x : ℂ) (ρ / 16) ⊆ closedBall (x : ℂ) (‖Lib.Laplace.kpt y x‖ / 8) :=
      closedBall_subset_closedBall (by linarith)
    exact norm_iteratedDeriv_smul_ofReal_le (φ := fun t => 1 - cutF ρ (cY ρ y) t)
      (contDiff_const.sub (contDiff_cutF ρ _ 5)) (by positivity) (by linarith)
      (fun i hi => norm_iteratedDeriv_one_sub_cutF_le hρ hρ1 (cY_nonneg ρ y) (cY_le_one ρ y) hB hi x)
      (hgS.mono hsub) (fun z hz => hMS z (hsub hz)) le_rfl

theorem norm_iteratedDeriv_uP_le (HP : HypP b r m w0 CA ρ2 wa CE) (H3 : Hyp3 b r m Cb ρ2)
    (hρ : 0 < ρ) (hρ2 : ρ < ρ2) {Bχ : ℝ} (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ)
    (hy : y ∈ Lib.Laplace.box3) (hy0 : y 0 ≠ 0) {x : ℝ} (hx : |x| < Real.pi + 1 / 4) :
    ‖iteratedDeriv 5 (uP b r m ρ y) x‖ ≤ KP CA CE Cb ρ ρ2 w0 wa Bχ := by
  have hρ2' := H3.2.1
  have hρ21 := H3.2.2.1
  have hC := H3.1
  have hB0 : 0 ≤ Bχ := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hrA := Lib.Torus.rA_pos HP.hw0
  have hrE := rE_pos hρ2' HP.hwa
  have hCA := HP.hCA
  have hCE := HP.hCE
  have t1 : 0 ≤ 120 * (8 * CA) / Lib.Torus.rA w0 ^ 5 := by positivity
  have t2 : 0 ≤ 3840 * (1 + Bχ / ρ ^ 5) * (192 * Cb + 84) / (ρ / 16) ^ 5 := by positivity
  have t3 : 0 ≤ 120 * (8 * CE) / rE ρ2 wa ^ 5 := by positivity
  unfold KP
  rcases lt_or_ge ‖Lib.Laplace.kpt y x‖ ρ2 with h | h
  · have hk0 := norm_kpt_pos hy0 x
    obtain ⟨hgR, hMR⟩ := gR_disc HP (y := y) (x := x) (by linarith)
    have h1 : ContDiffAt ℝ 5 (fun t : ℝ => gR b r m y t) x :=
      contDiffAt_ofReal_comp isOpen_ball (hgR.mono ball_subset_closedBall) (mem_ball_self hrA) 5
    have h2 : ContDiffAt ℝ 5 (fun t : ℝ => gS b r m y t) x :=
      contDiffAt_ofReal_comp isOpen_ball ((gS_disc H3 hk0 h).1.mono ball_subset_closedBall)
        (mem_ball_self (by positivity)) 5
    have h3 : ContDiffAt ℝ 5 (fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_cutF ρ _ 5))).contDiffAt
    have hsplit : uP b r m ρ y = (fun t : ℝ => gR b r m y t) +
        fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ) * gS b r m y t := rfl
    rw [hsplit, iteratedDeriv_add h1 (h3.mul h2)]
    have e1 : ‖iteratedDeriv 5 (fun t : ℝ => gR b r m y t) x‖ ≤ 120 * (8 * CA) / Lib.Torus.rA w0 ^ 5 :=
      norm_iteratedDeriv_ofReal_le' hrA rA_le_one hgR hMR le_rfl
    have e2 := near_S_le H3 hρ hρ2 hB hy0 h
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [iteratedDeriv_eq_of_eventuallyEq (uP_eventually_gG HP.hb hρ (by linarith)) 5]
    obtain ⟨hgG, hMG⟩ := gG_disc HP hρ2' hρ21 hy hx h
    have := norm_iteratedDeriv_ofReal_le' hrE (rE_le_one hρ21) hgG (fun z hz => (hMG z hz).1) le_rfl
    linarith

theorem uP_boundary (HP : HypP b r m w0 CA ρ2 wa CE) (H3 : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ)
    (hρ2 : ρ < ρ2) (hy : y ∈ Lib.Laplace.box3) (j : ℕ) :
    iteratedDeriv j (uP b r m ρ y) (-Real.pi) = iteratedDeriv j (uP b r m ρ y) Real.pi := by
  have hρ2' := H3.2.1
  have hρ21 := H3.2.2.1
  have hpi := Real.two_le_pi
  have hrE := rE_pos hρ2' HP.hwa
  have hfar : ∀ t : ℝ, Real.pi - 1 / 8 < |t| → ρ2 ≤ ‖Lib.Laplace.kpt y t‖ := fun t ht => by
    linarith [Lib.Laplace.abs_le_norm_kpt y t]
  have e2 : uP b r m ρ y =ᶠ[𝓝 Real.pi] fun t : ℝ => gG b r m y t :=
    uP_eventually_gG HP.hb hρ
      (by linarith [hfar Real.pi (by rw [abs_of_pos Real.pi_pos]; linarith)])
  have e1 : uP b r m ρ y =ᶠ[𝓝 (-Real.pi)] fun t : ℝ => gG b r m y t :=
    uP_eventually_gG HP.hb hρ
      (by linarith [hfar (-Real.pi) (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith)])
  have ht : Tendsto (fun t : ℝ => t + 2 * Real.pi) (𝓝 (-Real.pi)) (𝓝 Real.pi) := by
    have h := ((continuous_add_const (2 * Real.pi)).tendsto (-Real.pi))
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hI : Ioo (-Real.pi - 1 / 8) (-Real.pi + 1 / 8) ∈ 𝓝 (-Real.pi) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hshift : (fun t : ℝ => uP b r m ρ y (t + 2 * Real.pi)) =ᶠ[𝓝 (-Real.pi)] uP b r m ρ y := by
    filter_upwards [ht.eventually e2, e1, hI] with t h2 h1 hIt
    rw [h2, h1]
    have hta : Real.pi - 1 / 8 < |t| ∧ |t| < Real.pi + 1 / 4 := by
      rw [abs_of_neg (by linarith [hIt.2])]
      constructor <;> linarith [hIt.1, hIt.2]
    have hD := ((gG_disc HP hρ2' hρ21 hy hta.2 (hfar t hta.1)).2 (t : ℂ)
      (mem_closedBall_self hrE.le)).2
    push_cast
    simp only [gG, Gz, zpt_add_two_pi, HP.per _ hD]
  have h : iteratedDeriv j (fun t : ℝ => uP b r m ρ y (t + 2 * Real.pi)) (-Real.pi) =
      iteratedDeriv j (uP b r m ρ y) Real.pi := by
    rw [iteratedDeriv_comp_add_const]
    simp only [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rw [← h, iteratedDeriv_eq_of_eventuallyEq hshift j]

/-- **The part `Φ`**: `|∫_{[-π,π]⁴} Φ e_R| ≤ C R⁻⁵`. -/
theorem box_P (HP : HypP b r m w0 CA ρ2 wa CE) (H3 : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ)
    (hρ2 : ρ < ρ2) {Bχ : ℝ} (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (R : ℤ)
    (hR : R ≠ 0) (hF : IntegrableOn (fun k => Pk b r m ρ k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)) kbox) :
    ‖∫ k in kbox, Pk b r m ρ k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * (KP CA CE Cb ρ ρ2 w0 wa Bχ * (2 * Real.pi) * volume.real Lib.Laplace.box3) := by
  set K := KP CA CE Cb ρ ρ2 w0 wa Bχ
  have hbox : volume Lib.Laplace.box3 < ⊤ := (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  refine (Lib.Laplace.norm_integral_box_le _ hF (fun _ => (|(R : ℝ)| ^ 5)⁻¹ * (K * (2 * Real.pi)))
    (integrableOn_const hbox.ne) ?_).trans (le_of_eq ?_)
  · intro y hy hy0
    simp only [Pk_kpt, Lib.Laplace.kpt_three]
    have hJ : IsOpen {x : ℝ | |x| < Real.pi + 1 / 4} := isOpen_lt continuous_abs continuous_const
    refine (Lib.Gaussian.fibre_box R hR _ {x : ℝ | |x| < Real.pi + 1 / 4} hJ
      (fun x hx => show |x| < Real.pi + 1 / 4 by linarith [abs_le.2 hx])
      (fun x hx => (contDiffAt_uP HP H3 hρ hρ2 hy (hy0 0) hx).contDiffWithinAt)
      (fun j _ => uP_boundary HP H3 hρ hρ2 hy j)).trans ?_
    gcongr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := K) (f := fun x => ‖iteratedDeriv 5 (uP b r m ρ y) x‖) (fun x hx => by
        rw [norm_norm]
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hx
        exact norm_iteratedDeriv_uP_le HP H3 hρ hρ2 hB hy (hy0 0)
          (by linarith [abs_le.2 ⟨hx.1.le, hx.2⟩]))
    rw [Real.norm_eq_abs, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at h
    exact (le_abs_self _).trans h
  · rw [setIntegral_const, smul_eq_mul]
    ring

end P

end YMFlow.M1.Maxwell
