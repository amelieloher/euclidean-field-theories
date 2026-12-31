module

public import SigmaModel.Proofs.Moves.TerminalSelectors.SmoothOperator
public import SigmaModel.Defs.Compact.Energy
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Derivative bounds of the smoothed function (P2:L1736, L1760)

Target: `SigmaModel.CompactTerminalSelectors.Stmt` (P2:L1510-1536).

The smoothed function of a measurable `F` with values in `[-1, 1]` is smooth, and its jets of
order `k` at unit configurations are at most `((|X| + 1) E / w ^ (n + 2)) ^ k`.
-/

public section

open MeasureTheory SigmaModel.Compact Set Metric

namespace SigmaModel.CapSmooth

variable {n : ℕ} {X : Type*} [Fintype X]

/-- The product of the normalized kernels, with ambient points in both arguments. -/
noncomputable def capKernel (w : ℝ) (v z : X → Amb n) : ℝ :=
  ∏ x, cap w (v x) (z x) / capMass n w

theorem contDiff_capKernel (w : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : (X → Amb n) × (X → Amb n) => capKernel w y.1 y.2 := by
  unfold capKernel
  refine contDiff_prod fun x _ => ContDiff.div_const ?_ _
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun y : (X → Amb n) × (X → Amb n) => rad (y.1 x) :=
    contDiff_rad.comp ((contDiff_apply ℝ (Amb n) x).comp contDiff_fst)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : (X → Amb n) × (X → Amb n) => y.2 x :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  unfold cap
  exact contDiff_bump.comp (((h1.sub h2).norm_sq ℝ).div_const _)

theorem contDiff_capKernel_left (w : ℝ) (z : X → Amb n) :
    ContDiff ℝ (⊤ : ℕ∞) fun v : X → Amb n => capKernel w v z := by
  unfold capKernel
  refine contDiff_prod fun x _ => ContDiff.div_const ?_ _
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun v : X → Amb n => rad (v x) :=
    contDiff_rad.comp (contDiff_apply ℝ (Amb n) x)
  unfold cap
  exact contDiff_bump.comp (((h1.sub contDiff_const).norm_sq ℝ).div_const _)

/-- Jets in the first variable of a smooth function of two variables are bounded on compacts. -/
theorem exists_partial_jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E × F → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K)
    {s : Set E} (hs : IsCompact s) {t : Set F} (ht : IsCompact t) (r : ℕ) :
    ∃ B, ∀ y ∈ s, ∀ z ∈ t, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y => K (y, z)) y‖ ≤ B := by
  have h : ∀ j : ℕ, ∃ B, ∀ a ∈ s ×ˢ t, ‖iteratedFDeriv ℝ j K a‖ ≤ B := fun j =>
    (hs.prod ht).exists_bound_of_continuousOn
      (hK.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose B hB using h
  refine ⟨∑ j ∈ Finset.range (r + 1), |B j|, fun y hy z hz j hj => ?_⟩
  have he : (fun y => K (y, z)) =
      (fun u => K (u + (0, z))) ∘ ContinuousLinearMap.inl ℝ E F := by
    funext a
    simp
  have hK' : ContDiff ℝ (⊤ : ℕ∞) fun u => K (u + (0, z)) :=
    hK.comp (contDiff_id.add contDiff_const)
  rw [he, (ContinuousLinearMap.inl ℝ E F).iteratedFDeriv_comp_right hK' y
    (WithTop.coe_le_coe.mpr le_top), iteratedFDeriv_comp_add_right]
  have h2 : (ContinuousLinearMap.inl ℝ E F) y + (0, z) = (y, z) := by simp
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h3 : ∏ _i : Fin j, ‖ContinuousLinearMap.inl ℝ E F‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E F
  refine (mul_le_of_le_one_right (norm_nonneg _) h3).trans ((hB j _ ⟨hy, hz⟩).trans ?_)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))

/-- The smoothed function is smooth and its jets are obtained under the integral. -/
theorem contDiff_smooth (hn : 0 < n) (w : ℝ) {F : Config X n → ℝ} (hF : Measurable F)
    (h1 : ∀ p, |F p| ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : X → Amb n => smooth w F v) ∧
      ∀ (k : ℕ) (v : X → Amb n), iteratedFDeriv ℝ k (fun v => smooth w F v) v =
        ∫ p : Config X n, iteratedFDeriv ℝ k
          (fun v => F p * capKernel w v (fun x => (p x : Amb n))) v ∂productUnif X n := by
  have := isProb_productUnif (X := X) hn
  have hsec : ∀ p : Config X n, ContDiff ℝ (⊤ : ℕ∞)
      fun v => F p * capKernel w v (fun x => (p x : Amb n)) := fun p =>
    contDiff_const.mul (contDiff_capKernel_left w _)
  have key : ∀ (r : ℕ) (v0 : X → Amb n),
      ContDiffOn ℝ r (fun v => smooth w F v) (ball v0 1) ∧
      ∀ j ≤ r, iteratedFDeriv ℝ j (fun v => smooth w F v) v0 =
        ∫ p : Config X n, iteratedFDeriv ℝ j
          (fun v => F p * capKernel w v (fun x => (p x : Amb n))) v0 ∂productUnif X n := by
    intro r v0
    have hc : IsCompact (range fun p : Config X n => fun x => (p x : Amb n)) :=
      isCompact_range (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x))
    obtain ⟨B, hB⟩ := exists_partial_jet_bound (contDiff_capKernel w)
      (isCompact_closedBall v0 1) hc r
    have hb : ∀ p : Config X n, ∀ y ∈ ball v0 1, ∀ j ≤ r,
        ‖iteratedFDeriv ℝ j (fun v => F p * capKernel w v (fun x => (p x : Amb n))) y‖ ≤ B := by
      intro p y hy j hj
      have hk : ContDiff ℝ (⊤ : ℕ∞) fun v => capKernel w v (fun x => (p x : Amb n)) :=
        contDiff_capKernel_left w _
      have he : (fun v => F p * capKernel w v (fun x => (p x : Amb n))) =
          F p • fun v => capKernel w v (fun x => (p x : Amb n)) := rfl
      rw [he, iteratedFDeriv_const_smul_apply (hk.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
        norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h1 p)).trans
        (hB y (ball_subset_closedBall hy) _ (mem_range_self p) j hj)
    have hm : ∀ v : X → Amb n, AEStronglyMeasurable
        (fun p : Config X n => F p * capKernel w v (fun x => (p x : Amb n)))
        (productUnif X n) := fun v =>
      hF.aestronglyMeasurable.mul (continuous_kernel w v).aestronglyMeasurable
    have hmj := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) (productUnif X n) r (ball v0 1)
      (fun v p => F p * capKernel w v (fun x => (p x : Amb n))) isOpen_ball
      (fun v _ => hm v)
      (ae_of_all _ fun p => ((hsec p).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    have h := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) (productUnif X n) r (ball v0 1)
      (fun v p => F p * capKernel w v (fun x => (p x : Amb n))) (fun _ => B) isOpen_ball
      (integrable_const B) hmj
      (ae_of_all _ fun p => ⟨((hsec p).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn,
        hb p⟩)
    exact ⟨h.1, fun j hj => ((h.2 v0 (mem_ball_self one_pos)).1 j hj).2⟩
  refine ⟨?_, fun k v => (key k v).2 k le_rfl⟩
  refine contDiff_infty.mpr fun r => contDiff_iff_contDiffAt.mpr fun v0 => ?_
  exact (key r v0).1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

/-! ### The jets of one factor -/

theorem exists_bump_jet_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ t : ℝ, 0 ≤ t → ‖iteratedFDeriv ℝ i bump t‖ ≤ C := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) bump := contDiff_bump
  have h : ∀ i : ℕ, ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i bump t‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hb.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
  choose C hC using h
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |C i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun i hi t ht => ?_⟩
  have hs : |C i| ≤ ∑ i ∈ Finset.range (m + 1), |C i| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  rcases le_or_gt t 1 with h1 | h1
  · exact (hC i t ⟨ht, h1⟩).trans ((le_abs_self _).trans (hs.trans (le_add_of_nonneg_left
      zero_le_one)))
  · have he : bump =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact bump_eq_zero (le_of_lt hy)
    have h0 : ‖iteratedFDeriv ℝ i bump t‖ = 0 := by
      rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
      rcases i with _ | i
      · simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
        simp
    rw [h0]
    positivity

theorem exists_sqdist_jet_bound (n m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u p : Amb n, ‖u‖ = 1 → ‖p‖ = 1 → ∀ i, 1 ≤ i → i ≤ m →
      ‖iteratedFDeriv ℝ i (fun u => ‖rad u - p‖ ^ 2) u‖ ≤ M := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (rad (n := n)) := contDiff_rad
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun u : Amb n => ‖rad u‖ ^ 2 := hr.norm_sq ℝ
  have h : ∀ i : ℕ, ∃ C, ∀ u ∈ sphere (0 : Amb n) 1,
      ‖iteratedFDeriv ℝ i (fun u : Amb n => ‖rad u‖ ^ 2) u‖ +
        2 * ‖iteratedFDeriv ℝ i (rad (n := n)) u‖ ≤ C := by
    intro i
    have hc : Continuous fun u : Amb n =>
        ‖iteratedFDeriv ℝ i (fun u : Amb n => ‖rad u‖ ^ 2) u‖ +
          2 * ‖iteratedFDeriv ℝ i (rad (n := n)) u‖ :=
      (hs.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.add
        ((hr.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.const_mul 2)
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Amb n) 1).exists_bound_of_continuousOn
      hc.continuousOn
    exact ⟨C, fun u hu => (le_abs_self _).trans (hC u hu)⟩
  choose C hC using h
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |C i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    fun u p hu hp i hi him => ?_⟩
  have hsum : |C i| ≤ ∑ i ∈ Finset.range (m + 1), |C i| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have he : (fun u : Amb n => ‖rad u - p‖ ^ 2) =
      ((fun u : Amb n => ‖rad u‖ ^ 2) - fun u => ((2 : ℝ) • innerSL ℝ p) (rad u)) +
        fun _ => ‖p‖ ^ 2 := by
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [norm_sub_sq_real, real_inner_comm]
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hL : ContDiff ℝ (⊤ : ℕ∞) fun u : Amb n => ((2 : ℝ) • innerSL ℝ p) (rad u) :=
    ((2 : ℝ) • innerSL ℝ p).contDiff.comp hr
  have hsl : ContDiff ℝ (⊤ : ℕ∞)
      ((fun u : Amb n => ‖rad u‖ ^ 2) - fun u : Amb n => ((2 : ℝ) • innerSL ℝ p) (rad u)) :=
    hs.sub hL
  rw [he, iteratedFDeriv_add_apply ((hsl.of_le hi').contDiffAt) contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero,
    iteratedFDeriv_sub_apply ((hs.of_le hi').contDiffAt) ((hL.of_le hi').contDiffAt)]
  have h2 := ((2 : ℝ) • innerSL ℝ p).norm_iteratedFDeriv_comp_left (hr.contDiffAt (x := u)) hi'
  have h3 : ‖(2 : ℝ) • innerSL ℝ p‖ = 2 := by
    rw [norm_smul, innerSL_apply_norm, hp]
    simp
  rw [h3] at h2
  refine (norm_sub_le _ _).trans ?_
  have h4 := hC i u (mem_sphere_zero_iff_norm.mpr hu)
  have h5 : ‖iteratedFDeriv ℝ i (fun u : Amb n => ((2 : ℝ) • innerSL ℝ p) (rad u)) u‖ ≤
      2 * ‖iteratedFDeriv ℝ i (rad (n := n)) u‖ := h2
  linarith [le_abs_self (C i)]

theorem exists_cap_jet_bound (n m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ u p : Amb n, ‖u‖ = 1 → ‖p‖ = 1 →
      ∀ c, 1 ≤ c → c ≤ m → ‖iteratedFDeriv ℝ c (fun u => cap w u p) u‖ ≤ (A / w ^ 2) ^ c := by
  obtain ⟨C, hC1, hC⟩ := exists_bump_jet_bound m
  obtain ⟨M, hM1, hM⟩ := exists_sqdist_jet_bound n m
  have hF : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.succ_le_of_lt m.factorial_pos
  have hA : 1 ≤ (m.factorial : ℝ) * C * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hF hC1) hM1
  refine ⟨_, hA, fun w hw hw1 u p hu hp c hc hcm => ?_⟩
  have hw2 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
  have hw2' : 0 < w ^ 2 := pow_pos hw 2
  set ψ : Amb n → ℝ := fun u => (w ^ 2)⁻¹ • ‖rad u - p‖ ^ 2 with hψ
  have he : (fun u => cap w u p) = bump ∘ ψ := by
    funext a
    simp only [hψ, Function.comp_apply, cap, smul_eq_mul, div_eq_inv_mul]
  have hsq : ContDiff ℝ (⊤ : ℕ∞) fun u : Amb n => ‖rad u - p‖ ^ 2 :=
    (contDiff_rad.sub contDiff_const).norm_sq ℝ
  have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := hsq.const_smul _
  have hD : ∀ i, 1 ≤ i → i ≤ c → ‖iteratedFDeriv ℝ i ψ u‖ ≤ (M / w ^ 2) ^ i := by
    intro i hi hic
    have h1 : ψ = (w ^ 2)⁻¹ • fun u => ‖rad u - p‖ ^ 2 := rfl
    rw [h1, iteratedFDeriv_const_smul_apply
      ((hsq.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw2'.le)]
    have h2 : 1 ≤ M / w ^ 2 := (one_le_div₀ hw2').mpr (hw2.trans hM1)
    refine le_trans ?_ (le_self_pow₀ h2 (by omega))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM u p hu hp i hi (hic.trans hcm))
      (inv_nonneg.mpr hw2'.le)
  have h0 : 0 ≤ ψ u := smul_nonneg (inv_nonneg.mpr hw2'.le) (sq_nonneg _)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := bump) (f := ψ) (n := c)
    (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    contDiff_bump hψc (WithTop.coe_le_coe.mpr le_top) u
    (fun i hi => hC i (hi.trans hcm) _ h0) hD
  rw [he]
  refine h.trans ?_
  have hcf : (c.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hcm
  have h1 : (m.factorial : ℝ) * C ≤ ((m.factorial : ℝ) * C) ^ c :=
    le_self_pow₀ (one_le_mul_of_one_le_of_one_le hF hC1) (by omega)
  rw [mul_div_assoc, mul_pow]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h1) (pow_nonneg (by positivity) _)
  exact mul_le_mul_of_nonneg_right hcf (by linarith)

/-! ### The product -/

/-- The jets of the kernel, integrated over the cap centres. -/
theorem integral_norm_jet_capKernel (hn : 0 < n) {w A L : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hA : 1 ≤ A) (hL : 1 ≤ L) (hZ : (capMass n w)⁻¹ ≤ L / w ^ n) {q : X → Amb n}
    (hq : ∀ x, ‖q x‖ = 1) {m k : ℕ} (hk : k ≤ m)
    (hjet : ∀ u p : Amb n, ‖u‖ = 1 → ‖p‖ = 1 → ∀ c, 1 ≤ c → c ≤ m →
      ‖iteratedFDeriv ℝ c (fun u => cap w u p) u‖ ≤ (A / w ^ 2) ^ c) :
    (∫ p : Config X n, ‖iteratedFDeriv ℝ k
        (fun v => capKernel w v (fun x => (p x : Amb n))) q‖ ∂productUnif X n) ≤
      (Fintype.card X * (A * L / w ^ (n + 2))) ^ k := by
  classical
  have := isProbabilityMeasure_sphUnif hn
  have hZ0 := capMass_pos hn hw hw1
  set b : X → ℕ → Sph n → ℝ := fun x c p =>
    if c = 0 then cap w (q x) p / capMass n w else (A / w ^ 2) ^ c / capMass n w with hb
  have hbc : ∀ x c, Continuous (b x c) := by
    intro x c
    by_cases hc : c = 0
    · have : b x c = fun p : Sph n => cap w (q x) p / capMass n w := by
        funext p; simp only [hb, hc, ite_true]
      rw [this]
      exact (continuous_cap_sph w (q x)).div_const _
    · have : b x c = fun _ : Sph n => (A / w ^ 2) ^ c / capMass n w := by
        funext p; simp only [hb, hc, ite_false]
      rw [this]
      exact continuous_const
  have hbi : ∀ x c, (∫ p, b x c p ∂sphUnif n) ≤ (A * L / w ^ (n + 2)) ^ c := by
    intro x c
    by_cases hc : c = 0
    · have h1 : (∫ p, b x c p ∂sphUnif n) = 1 := by
        have hx : (q x) ∈ Metric.sphere (0 : Amb n) 1 := mem_sphere_zero_iff_norm.mpr (hq x)
        have h2 := integral_cap w (⟨q x, hx⟩ : Sph n)
        change (∫ p : Sph n, cap w (q x) (p : Amb n) ∂sphUnif n) = capMass n w at h2
        simp only [hb, hc, ite_true]
        rw [integral_div, h2, div_self hZ0.ne']
      rw [h1, hc, pow_zero]
    · have h1 : (∫ p, b x c p ∂sphUnif n) = (A / w ^ 2) ^ c / capMass n w := by
        simp only [hb, hc, ite_false]
        rw [integral_const, probReal_univ, one_smul]
      have h2 : L / w ^ n ≤ (L / w ^ n) ^ c :=
        le_self_pow₀ ((one_le_div₀ (pow_pos hw n)).mpr ((pow_le_one₀ hw.le hw1).trans hL)) hc
      have h3 : A * L / w ^ (n + 2) = A / w ^ 2 * (L / w ^ n) := by
        rw [pow_add, div_mul_div_comm, mul_comm (w ^ 2)]
      rw [h1, h3, mul_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (hZ.trans h2)
        (pow_nonneg (div_nonneg (by linarith) (sq_nonneg _)) _)
  have hfac : ∀ (x : X) (p : Sph n) (c : ℕ), c ≤ m →
      ‖iteratedFDeriv ℝ c (fun v : X → Amb n => cap w (v x) p / capMass n w) q‖ ≤ b x c p := by
    intro x p c hc
    have hcap : ContDiff ℝ (⊤ : ℕ∞) fun u : Amb n => cap w u (p : Amb n) := contDiff_cap_left w _
    have hci : ((c : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    have he : (fun v : X → Amb n => cap w (v x) p / capMass n w) =
        (capMass n w)⁻¹ • ((fun u : Amb n => cap w u (p : Amb n)) ∘
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x) := by
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        div_eq_inv_mul]
    have hcomp := hcap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x).contDiff
    have h1 : ‖iteratedFDeriv ℝ c ((fun u : Amb n => cap w u (p : Amb n)) ∘
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x) q‖ ≤
        ‖iteratedFDeriv ℝ c (fun u : Amb n => cap w u (p : Amb n)) (q x)‖ := by
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hcap q hci]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
        (fun _ _ => norm_nonneg _) fun _ _ => ?_)
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      exact norm_le_pi_norm v x
    rw [he, iteratedFDeriv_const_smul_apply ((hcomp.of_le hci).contDiffAt), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hZ0.le)]
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZ0.le)).trans ?_
    by_cases hc0 : c = 0
    · subst hc0
      simp only [hb, ite_true, norm_iteratedFDeriv_zero,
        Real.norm_of_nonneg (cap_nonneg _ _ _), div_eq_inv_mul, le_refl]
    · simp only [hb, hc0, ite_false, div_eq_inv_mul _ (capMass n w)]
      exact mul_le_mul_of_nonneg_left
        (hjet _ _ (hq x) (norm_eq_of_mem_sphere p) c (Nat.one_le_iff_ne_zero.mpr hc0) hc)
        (inv_nonneg.mpr hZ0.le)
  have hpt : ∀ p : Config X n,
      ‖iteratedFDeriv ℝ k (fun v => capKernel w v (fun x => (p x : Amb n))) q‖ ≤
        ∑ s ∈ (Finset.univ : Finset X).sym k, ((s : Multiset X).countPerms : ℝ) *
          ∏ x, b x ((s : Multiset X).count x) (p x) := by
    intro p
    have hf : ∀ x ∈ (Finset.univ : Finset X), ContDiff ℝ (⊤ : ℕ∞)
        fun v : X → Amb n => cap w (v x) (p x : Amb n) / capMass n w := fun x _ =>
      ((contDiff_cap_left w _).comp (contDiff_apply ℝ (Amb n) x)).div_const _
    have h := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (u := Finset.univ)
      (f := fun x (v : X → Amb n) => cap w (v x) (p x : Amb n) / capMass n w)
      (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
      hf (x := q) (n := k) (WithTop.coe_le_coe.mpr le_top)
    refine h.trans (Finset.sum_le_sum fun s _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => ?_
    exact hfac x (p x) _ (((Multiset.count_le_card _ _).trans_eq s.2).trans hk)
  have hterm : ∀ s ∈ (Finset.univ : Finset X).sym k,
      Integrable (fun p : Config X n => ((s : Multiset X).countPerms : ℝ) *
        ∏ x, b x ((s : Multiset X).count x) (p x)) (productUnif X n) := by
    intro s _
    have := isProb_productUnif (X := X) hn
    have hc : Continuous fun p : Config X n => ((s : Multiset X).countPerms : ℝ) *
        ∏ x, b x ((s : Multiset X).count x) (p x) :=
      continuous_const.mul (continuous_finsetProd _ fun x _ => (hbc x _).comp (continuous_apply x))
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    exact Integrable.of_bound hc.aestronglyMeasurable C
      (ae_of_all _ fun p => hC _ (mem_range_self p))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_finsetSum _ hterm) (ae_of_all _ hpt)).trans ?_
  rw [integral_finsetSum _ hterm]
  have hsum : ∀ s ∈ (Finset.univ : Finset X).sym k,
      (∫ p : Config X n, ((s : Multiset X).countPerms : ℝ) *
        ∏ x, b x ((s : Multiset X).count x) (p x) ∂productUnif X n) ≤
      ((s : Multiset X).countPerms : ℝ) * (A * L / w ^ (n + 2)) ^ k := by
    intro s _
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := X) (E := fun _ => Sph n)
      (fun x (p : Sph n) => b x ((s : Multiset X).count x) p) (μ := fun _ => sphUnif n)
    refine le_of_eq_of_le h ?_
    have hcount : ∑ x : X, (s : Multiset X).count x = k :=
      (Multiset.sum_count_eq_card fun x _ => Finset.mem_univ x).trans s.2
    refine le_of_le_of_eq (Finset.prod_le_prod₀ (fun x _ => integral_nonneg fun p => ?_)
      fun x _ => hbi x ((s : Multiset X).count x))
      (by rw [Finset.prod_pow_eq_pow_sum, hcount])
    by_cases hc : (s : Multiset X).count x = 0
    · simp only [hb, hc, ite_true, Pi.zero_apply]
      exact div_nonneg (cap_nonneg _ _ _) hZ0.le
    · simp only [hb, hc, ite_false, Pi.zero_apply]
      exact div_nonneg (pow_nonneg (div_nonneg (by linarith) (sq_nonneg _)) _) hZ0.le
  refine (Finset.sum_le_sum hsum).trans_eq ?_
  have h := Finset.sum_pow (s := (Finset.univ : Finset X)) (fun _ => (1 : ℝ)) k
  rw [mul_pow, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, nsmul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one]
  rfl

/-- The jets of the smoothed function at unit configurations. -/
theorem exists_smooth_jet_bound (hn : 0 < n) (m : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ (X : Type) [Fintype X] (w : ℝ), 0 < w → w ≤ 1 →
      ∀ F : Config X n → ℝ, Measurable F → (∀ p, |F p| ≤ 1) → ∀ q : X → Amb n,
        (∀ x, ‖q x‖ = 1) → ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun v => smooth w F v) q‖ ≤
            (Fintype.card X * (E / w ^ (n + 2))) ^ k := by
  obtain ⟨A, hA, hjet⟩ := exists_cap_jet_bound n m
  have hh := bump_half_pos
  set L : ℝ := max 1 (16 ^ n / bump (1 / 2)) with hLd
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨A * L, one_le_mul_of_one_le_of_one_le hA hL,
    fun X _ w hw hw1 F hF h1 q hq k hk => ?_⟩
  have hZ0 := capMass_pos hn hw hw1
  have hZ : (capMass n w)⁻¹ ≤ L / w ^ n := by
    have h2 := capMass_ge hn hw hw1
    have h3 : 0 < bump (1 / 2) * (w / 16) ^ n := mul_pos hh (pow_pos (by positivity) n)
    refine (inv_anti₀ h3 h2).trans ?_
    have h4 : (bump (1 / 2) * (w / 16) ^ n)⁻¹ = 16 ^ n / bump (1 / 2) / w ^ n := by
      rw [div_pow]
      field_simp
    rw [h4]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hw.le n)
  rw [(contDiff_smooth hn w hF h1).2 k q]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (integral_norm_jet_capKernel hn hw hw1 hA hL hZ hq hk
    (hjet w hw hw1))
  have := isProb_productUnif (X := X) hn
  have hk' : ∀ p : Config X n, ContDiff ℝ (⊤ : ℕ∞)
      fun v => capKernel w v (fun x => (p x : Amb n)) := fun p =>
    contDiff_capKernel_left w _
  have he : ∀ p : Config X n,
      ‖iteratedFDeriv ℝ k (fun v => F p * capKernel w v (fun x => (p x : Amb n))) q‖ =
        |F p| * ‖iteratedFDeriv ℝ k (fun v => capKernel w v (fun x => (p x : Amb n))) q‖ := by
    intro p
    have h2 : (fun v => F p * capKernel w v (fun x => (p x : Amb n))) =
        F p • fun v => capKernel w v (fun x => (p x : Amb n)) := rfl
    rw [h2, iteratedFDeriv_const_smul_apply
      (((hk' p).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt), norm_smul, Real.norm_eq_abs]
  have hc : Continuous fun p : Config X n =>
      ‖iteratedFDeriv ℝ k (fun v => capKernel w v (fun x => (p x : Amb n))) q‖ := by
    have h2 : ∀ p : Config X n,
        iteratedFDeriv ℝ k (fun v => capKernel w v (fun x => (p x : Amb n))) q =
          (iteratedFDeriv ℝ k (fun y : (X → Amb n) × (X → Amb n) => capKernel w y.1 y.2)
            (q, fun x => (p x : Amb n))).compContinuousLinearMap
              fun _ => ContinuousLinearMap.inl ℝ (X → Amb n) (X → Amb n) := by
      intro p
      set K := fun y : (X → Amb n) × (X → Amb n) => capKernel w y.1 y.2 with hK
      set z : X → Amb n := fun x => (p x : Amb n) with hz
      have h3 : (fun v => capKernel w v z) =
          (fun u => K (u + (0, z))) ∘ ContinuousLinearMap.inl ℝ (X → Amb n) (X → Amb n) := by
        funext a
        simp [hK]
      have hK' : ContDiff ℝ (⊤ : ℕ∞) fun u => K (u + (0, z)) :=
        (contDiff_capKernel w).comp (contDiff_id.add contDiff_const)
      rw [h3, (ContinuousLinearMap.inl ℝ (X → Amb n) (X → Amb n)).iteratedFDeriv_comp_right hK' q
        (WithTop.coe_le_coe.mpr le_top), iteratedFDeriv_comp_add_right]
      have h4 : (ContinuousLinearMap.inl ℝ (X → Amb n) (X → Amb n)) q + (0, z) = (q, z) := by
        simp
      rw [h4]
    simp only [h2]
    refine Continuous.norm ?_
    have h5 : Continuous fun p : Config X n => (q, fun x => (p x : Amb n)) :=
      continuous_const.prodMk (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x))
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
        fun _ : Fin k => ContinuousLinearMap.inl ℝ (X → Amb n) (X → Amb n)).continuous.comp
      (((contDiff_capKernel w).continuous_iteratedFDeriv
        (WithTop.coe_le_coe.mpr le_top)).comp h5)
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun p => hC _ (mem_range_self p)))
    (ae_of_all _ fun p => ?_)
  exact (he p).le.trans (mul_le_of_le_one_left (norm_nonneg _) (h1 p))

end SigmaModel.CapSmooth
