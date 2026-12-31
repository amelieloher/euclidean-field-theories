module

public import YMFlow.M2.Proofs.LocalExp.Calc
public import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Taylor.Taylor09

/-!
# p.local, the remark 04:345: the analytic core

Let `G` be smooth at `0` with `D^iG(0) = 0` for `1 ≤ i ≤ n`, and let `Φ(a, t)` be a smooth family of
changes of variables with `Φ(a, 0) = a`, `G(Φ(a, t)) = G(a)` and `Φ(0, t) = t w` near `0` (in the
application: a gauge transformation `exp(tφ)`). Differentiating in `t` gives `DG(a)[V(a)] = 0` with
`V(0) = w`, so `|DG(a)[w]| ≤ ‖DG(a)‖ ‖V(a) - V(0)‖ = O(|a|^{n+1})`; on the line `a = rb` Taylor's
theorem gives `D^{n+1}G(0)[b, …, b, w] = 0` (`core`).
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.LocalExp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem nat_ne_inf (k : ℕ) : (k : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  simp

omit [NormedSpace ℝ E] in
private theorem tendsto_pair : Tendsto (fun a : E => (a, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
  (continuous_id.prodMk continuous_const).tendsto' (0 : E) (0 : E × ℝ) rfl

/-- `DG(a)[V(a)] = 0` near `0`, with `V(a) = ∂_tΦ(a, 0)`. -/
private theorem fderiv_V_eq_zero [FiniteDimensional ℝ E] (G : E → ℝ) (hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G 0)
    (Φ : E × ℝ → E) (hΦ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ 0)
    (hΦ0 : ∀ᶠ a in 𝓝 (0 : E), Φ (a, 0) = a) (hinv : ∀ᶠ p in 𝓝 (0 : E × ℝ), G (Φ p) = G p.1) :
    ∀ᶠ a in 𝓝 (0 : E), fderiv ℝ G a (fderiv ℝ Φ (a, 0) (0, 1)) = 0 := by
  have hp : Tendsto (fun a : E => (a, (0 : ℝ))) (𝓝 0) (𝓝 0) := tendsto_pair
  have hG1 : ∀ᶠ a in 𝓝 (0 : E), ContDiffAt ℝ 1 G a :=
    (hG.of_le (by exact_mod_cast le_top)).eventually (by simp)
  have hΦ1 : ∀ᶠ a in 𝓝 (0 : E), ContDiffAt ℝ 1 Φ (a, 0) :=
    hp.eventually ((hΦ.of_le (by exact_mod_cast le_top)).eventually (by simp))
  have hinv' : ∀ᶠ a in 𝓝 (0 : E), ∀ᶠ t in 𝓝 (0 : ℝ), G (Φ (a, t)) = G a := by
    rw [show (0 : E × ℝ) = ((0 : E), (0 : ℝ)) from rfl, nhds_prod_eq] at hinv
    exact hinv.curry
  filter_upwards [hG1, hΦ1, hinv', hΦ0] with a ha1 ha2 ha3 ha4
  have hline : HasDerivAt (fun t : ℝ => (a, t)) ((0 : E), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) a).prodMk (hasDerivAt_id (0 : ℝ))
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (a, 0)) (a, 0) :=
    (ha2.differentiableAt one_ne_zero).hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ G a) (Φ (a, 0)) := by
    rw [ha4]
    exact (ha1.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => G (Φ (a, t))) (fderiv ℝ G a (fderiv ℝ Φ (a, 0) (0, 1))) 0 :=
    hGd.comp_hasDerivAt (0 : ℝ) (hΦd.comp_hasDerivAt (0 : ℝ) hline)
  have h2 : HasDerivAt (fun t : ℝ => G (Φ (a, t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (G a)).congr_of_eventuallyEq ha3
  exact h1.unique h2

/-- `V(0) = w`. -/
private theorem fderiv_V_zero (Φ : E × ℝ → E) (hΦ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ 0)
    (w : E) (hw : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (0, t) = t • w) : fderiv ℝ Φ (0, 0) (0, 1) = w := by
  have hline : HasDerivAt (fun t : ℝ => ((0 : E), t)) ((0 : E), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk (hasDerivAt_id (0 : ℝ))
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) ((0 : E), (0 : ℝ)) :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have h1 := hΦd.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => Φ (0, t)) w 0 := by
    have := (hasDerivAt_id (0 : ℝ)).smul_const w
    simp only [id, one_smul] at this
    exact this.congr_of_eventuallyEq hw
  exact h1.unique h2

/-- `‖V(a) - V(0)‖ ≤ K‖a‖` near `0`. -/
private theorem V_lipschitz [FiniteDimensional ℝ E] (Φ : E × ℝ → E) (hΦ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in 𝓝 (0 : E),
      ‖fderiv ℝ Φ (a, 0) (0, 1) - fderiv ℝ Φ (0, 0) (0, 1)‖ ≤ K * ‖a‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) 0 := hΦ.fderiv_right (m := 1) (by
    have := Lib.Taylor.le_smooth 2
    norm_num at this ⊢
    exact this)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hp : Tendsto (fun a : E => (a, (0 : ℝ))) (𝓝 0) (𝓝 0) := tendsto_pair
  refine ⟨K, K.2, ?_⟩
  filter_upwards [hp.eventually ht] with a ha
  have h0t : (0 : E × ℝ) ∈ t := mem_of_mem_nhds ht
  have h2 := hK.norm_sub_le ha h0t
  have h3 : ‖((a, (0 : ℝ)) : E × ℝ) - 0‖ = ‖a‖ := by
    simp [Prod.norm_def]
  rw [h3] at h2
  have h4 := ContinuousLinearMap.le_opNorm (fderiv ℝ Φ (a, 0) - fderiv ℝ Φ 0) ((0 : E), (1 : ℝ))
  have h5 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [h5, mul_one, sub_apply] at h4
  exact h4.trans h2

/-- `‖DG(a)‖ ≤ C‖a‖^n` near `0` when `D^iG(0) = 0` for `1 ≤ i ≤ n`. -/
private theorem fderiv_small [FiniteDimensional ℝ E] (G : E → ℝ) (hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G 0) (n : ℕ)
    (hlow : ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i G 0 = 0) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (0 : E), ‖fderiv ℝ G a‖ ≤ C * ‖a‖ ^ n := by
  have hGn : ∀ᶠ a in 𝓝 (0 : E), ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) G a :=
    (hG.of_le (Lib.Taylor.le_smooth (n + 2))).eventually (nat_ne_inf (n + 2))
  have hcont : ContinuousAt (iteratedFDeriv ℝ (n + 1) G) 0 :=
    ((hG.of_le (m := ((n + 2 : ℕ) : WithTop ℕ∞)) (Lib.Taylor.le_smooth (n + 2))).differentiableAt_iteratedFDeriv
      (m := n + 1) (by exact_mod_cast (by omega : n + 1 < n + 2))).continuousAt
  have hc1 : ∀ᶠ a in 𝓝 (0 : E), ‖iteratedFDeriv ℝ (n + 1) G a‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G 0‖ + 1 := by
    have := hcont.eventually (Metric.ball_mem_nhds (iteratedFDeriv ℝ (n + 1) G 0) one_pos)
    filter_upwards [this] with a ha
    rw [dist_eq_norm] at ha
    have := norm_sub_norm_le (iteratedFDeriv ℝ (n + 1) G a) (iteratedFDeriv ℝ (n + 1) G 0)
    linarith
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hGn.and hc1)
  set C₀ := ‖iteratedFDeriv ℝ (n + 1) G 0‖ + 1
  have hC₀ : 0 ≤ C₀ := by positivity
  -- by induction on `j`: `‖D^{n+1-j}G(x)‖ ≤ C₀‖x‖^j` on the ball
  have key : ∀ j, j ≤ n → ∀ x : E, ‖x‖ < ρ → ‖iteratedFDeriv ℝ (n + 1 - j) G x‖ ≤ C₀ * ‖x‖ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      simpa using (hball (by simpa using hx)).2
    | succ j ih =>
      intro hj x hx
      have hidx : n + 1 - (j + 1) = n - j := by omega
      rw [hidx]
      set f := iteratedFDeriv ℝ (n - j) G
      have hf0 : f 0 = 0 := hlow (n - j) (by omega) (by omega)
      have hsub : Metric.closedBall (0 : E) ‖x‖ ⊆ Metric.ball 0 ρ :=
        Metric.closedBall_subset_ball hx
      have hdiff : ∀ y ∈ Metric.closedBall (0 : E) ‖x‖, DifferentiableAt ℝ f y := by
        intro y hy
        have hy' := hsub hy
        rw [Metric.mem_ball, dist_zero_right] at hy'
        exact (hball (by simpa using hy')).1.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (by omega : n - j < n + 2))
      have hbd : ∀ y ∈ Metric.closedBall (0 : E) ‖x‖, ‖fderiv ℝ f y‖ ≤ C₀ * ‖x‖ ^ j := by
        intro y hy
        have hy' := hsub hy
        rw [Metric.mem_ball, dist_zero_right] at hy'
        rw [Metric.mem_closedBall, dist_zero_right] at hy
        rw [norm_fderiv_iteratedFDeriv]
        have : n - j + 1 = n + 1 - j := by omega
        rw [this]
        refine (ih (by omega) y hy').trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy j) hC₀
      have hmv := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
        (Metric.mem_closedBall_self (norm_nonneg x)) (show x ∈ Metric.closedBall (0 : E) ‖x‖ by simp)
      rw [hf0, sub_zero, sub_zero] at hmv
      rw [pow_succ]
      linarith [hmv]
  refine ⟨C₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hρ] with a ha
  rw [Metric.mem_ball, dist_zero_right] at ha
  have := key n le_rfl a ha
  rwa [show n + 1 - n = 1 by omega, norm_iteratedFDeriv_one] at this

/-- **The analytic core**: `D^{n+1}G(0)[b, …, b, w] = 0`. -/
theorem core [FiniteDimensional ℝ E] (G : E → ℝ) (hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G 0) (n : ℕ)
    (hlow : ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i G 0 = 0)
    (Φ : E × ℝ → E) (hΦ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ 0)
    (hΦ0 : ∀ᶠ a in 𝓝 (0 : E), Φ (a, 0) = a) (hinv : ∀ᶠ p in 𝓝 (0 : E × ℝ), G (Φ p) = G p.1)
    (w : E) (hw : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (0, t) = t • w) (b : E) :
    iteratedFDeriv ℝ (n + 1) G 0 (Fin.snoc (fun _ => b) w) = 0 := by
  have hV := fderiv_V_eq_zero G hG Φ hΦ hΦ0 hinv
  have hV0 := fderiv_V_zero Φ hΦ w hw
  obtain ⟨K, hK, hKb⟩ := V_lipschitz Φ hΦ
  obtain ⟨C, hC⟩ := fderiv_small G hG n hlow
  rw [hV0] at hKb
  -- `u(a) = DG(a)[w] = O(|a|^{n+1})`
  set u : E → ℝ := fun a => fderiv ℝ G a w with hu
  have hub : ∀ᶠ a in 𝓝 (0 : E), |u a| ≤ (|C| * K) * ‖a‖ ^ (n + 1) := by
    filter_upwards [hV, hKb, hC] with a h1 h2 h3
    have e1 : u a = fderiv ℝ G a (w - fderiv ℝ Φ (a, 0) (0, 1)) := by
      rw [map_sub, h1, sub_zero]
    rw [e1, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_sub_rev]
    have h4 : ‖fderiv ℝ G a‖ ≤ |C| * ‖a‖ ^ n := h3.trans (mul_le_mul_of_nonneg_right
      (le_abs_self C) (by positivity))
    calc ‖fderiv ℝ G a‖ * ‖fderiv ℝ Φ (a, 0) (0, 1) - w‖ ≤ (|C| * ‖a‖ ^ n) * (K * ‖a‖) :=
          mul_le_mul h4 h2 (norm_nonneg _) (by positivity)
      _ = (|C| * K) * ‖a‖ ^ (n + 1) := by ring
  -- smoothness of `u` and of `r ↦ u (r b)`
  have hu_sm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u 0 := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ G) 0 :=
      hG.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by
        rw [← WithTop.coe_one, ← WithTop.coe_add]; exact_mod_cast le_top)
    exact h1.clm_apply contDiffAt_const
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) b with hL
  have hLr : ∀ r : ℝ, L r = r • b := fun r => by simp [hL]
  set f : ℝ → ℝ := u ∘ L with hf
  have hL0 : L 0 = 0 := map_zero L
  have hf_sm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0 := by
    have := hu_sm
    rw [← hL0] at this
    exact this.comp 0 L.contDiff.contDiffAt
  have hfb : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      |f r| ≤ (|C| * K * ‖b‖ ^ (n + 1)) * r ^ (n + 1) := by
    have hcL : Tendsto L (𝓝 0) (𝓝 0) := by
      have := L.continuous.tendsto 0
      rwa [hL0] at this
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp (hcL.eventually hub)
    refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
    have := hδb (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ)
    simp only [hf, Function.comp, hLr] at this ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow] at this
    linarith
  obtain ⟨δ, hδ, hfb⟩ := hfb
  have hzero := iteratedDeriv_eq_zero_of_bound f n hf_sm _ δ hδ hfb
  -- identify `f^{(n)}(0)`
  rw [iteratedDeriv_eq_iteratedFDeriv, hf,
    YMFlow.Lib.Torus.iteratedFDeriv_comp_clm_of_contDiffAt u L
      (by rw [hL0]; exact hu_sm.of_le (by exact_mod_cast le_top))] at hzero
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0] at hzero
  have hb1 : L 1 = b := by rw [hLr, one_smul]
  simp only [hb1] at hzero
  have hcomp : u = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ G := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left _
    ((hG.fderiv_right (m := ((n : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top))) le_rfl] at hzero
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp,
    ContinuousLinearMap.apply_apply] at hzero
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact hzero

end YMFlow.M2.Proofs.LocalExp
