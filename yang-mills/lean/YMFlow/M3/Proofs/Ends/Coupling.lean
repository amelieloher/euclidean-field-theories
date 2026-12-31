module

public import YMFlow.M3.Proofs.Ends.WardJet
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Taylor.PI1
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Haar.Haar01

/-!
# l.ends, helper: the coupling `h(x,y) = ρ(eˣe⁻ʸ)` and the Haar density (B:586-600)

In the transport coordinates the coupling of a coarse link is `h(B, β(A))`, `β` the coordinate of `Q`. Here are the jets of `h` at `0`:

- `h` is even and invariant under `(eˣ, eʸ) ↦ (eˣeˢʷ, eʸeˢʷ)` (`hq_neg`, `hq_ward`); the derivatives of the orders 1 and 3 vanish;
- the second derivative is `⟨x - y, x' - y'⟩` (`hq_two`);
- the fourth derivative vanishes if three of its arguments lie on the diagonal (`hq_four_diag`);
- **the cancellation with Haar measure**: `Σ_β D⁴h[(w,w),(w',w'),(e_β,0),(e_β,0)] = -2 D²(-log J)[w',w]` (`casimir`). Hence at `ϑ = 0` the
  contraction of the gapped line at the coupling cancels the Haar density of the coarse field.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow YMFlow.Lib.Taylor
open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-- The coupling `h(x,y) = ρ(eˣe⁻ʸ)`. -/
@[expose] def hq (p : Lie N × Lie N) : ℝ := rho (expSU p.1 * (expSU p.2)⁻¹)

theorem hq_neg (p : Lie N × Lie N) : hq (-p) = hq p := by
  unfold hq
  rw [Prod.fst_neg, Prod.snd_neg, YMFlow.Lib.SUChart.expSU_neg, YMFlow.Lib.SUChart.expSU_neg, inv_inv,
    ← YMFlow.Lib.Misc.rho_inv, mul_inv_rev, inv_inv, ← YMFlow.Lib.Haar.rho_conj (expSU p.2)]
  congr 1; group

/-- The normalised real part of the trace. -/
private def trN (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.trace.re / N
      map_add' := fun M M' => by simp [Matrix.trace_add, add_div]
      map_smul' := fun r M => by simp [Matrix.trace_smul, mul_div_assoc] }

private theorem trN_apply (M : Matrix (Fin N) (Fin N) ℂ) : trN N M = M.trace.re / N := rfl

private theorem hq_eq (p : Lie N × Lie N) : hq p = 1 - trN N (EL p.1 * EL (-p.2)) := by
  unfold hq rho
  rw [trN_apply, ← YMFlow.Lib.SUChart.expSU_neg, EL_eq, EL_eq]; rfl

theorem contDiff_hq {n : WithTop ℕ∞} : ContDiff ℝ n (hq (N := N)) := by
  have e : (hq (N := N)) = fun p => 1 - trN N (EL p.1 * EL (-p.2)) := funext hq_eq
  rw [e]
  exact contDiff_const.sub ((trN N).contDiff.comp
    ((contDiff_EL.comp contDiff_fst).mul (contDiff_EL.comp contDiff_snd.neg)))

/-- The field of the flow `(eˣ, eʸ) ↦ (eˣeˢʷ, eʸeˢʷ)`. -/
@[expose] def vq (w : Lie N) (p : Lie N × Lie N) : Lie N × Lie N := (ww (0, w) p.1, ww (0, w) p.2)

theorem contDiffAt_vq (w : Lie N) (n : ℕ) : ContDiffAt ℝ n (vq w) (0 : Lie N × Lie N) :=
  ((contDiffAt_ww (0, w) n).comp (0 : Lie N × Lie N) contDiffAt_fst).prodMk
    ((contDiffAt_ww (0, w) n).comp (0 : Lie N × Lie N) contDiffAt_snd)

theorem vq_zero (w : Lie N) : vq w 0 = (w, w) := by
  unfold vq
  rw [Prod.fst_zero, Prod.snd_zero, ww_at_zero]; simp

/-- **The invariance of `h`.** -/
theorem hq_ward (w : Lie N) : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), lieD (vq w) hq p = 0 := by
  have g1 : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), GoodA p.1 :=
    (continuous_fst.tendsto (0 : Lie N × Lie N)).eventually eventually_good
  have g2 : ∀ᶠ p in 𝓝 (0 : Lie N × Lie N), GoodA p.2 :=
    (continuous_snd.tendsto (0 : Lie N × Lie N)).eventually eventually_good
  filter_upwards [g1, g2] with p h1 h2
  -- the curves `log(e^Ae^{sw})`
  let c (A : Lie N) (s : ℝ) : Lie N := YMFlow.Lib.SUChart.skewL N (logSeries ((cZ (0, w) A s : SU N) : YMFlow.Lib.SUChart.Mat N))
  have hc {A : Lie N} (h : GoodA A) : c A 0 = A := by
    show YMFlow.Lib.SUChart.skewL N (logSeries _) = A
    rw [cZ_zero]; exact h.1.self_of_nhds
  have he {A : Lie N} (h : GoodA A) : ∀ᶠ s in 𝓝 (0 : ℝ), expSU (c A s) = expSU A * expSU (s • w) := by
    have t : Tendsto (fun s => ((cZ (0, w) A s : SU N) : YMFlow.Lib.SUChart.Mat N)) (𝓝 0) (𝓝 (EL A)) := by
      have := (hasDerivAt_cZ (0, w) A).continuousAt.tendsto
      simp only [cZ_zero] at this
      exact this
    filter_upwards [t.eventually h.2.2] with s hs
    have e := hs (cZ (0, w) A s).2
    rw [EL_eq] at e
    have e' : expSU (c A s) = cZ (0, w) A s := Subtype.ext e
    rw [e', cZ, smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul]
  have d : HasDerivAt (fun s => (c p.1 s, c p.2 s)) (vq w p) 0 :=
    (h1.hasDerivAt_log (0, w)).prodMk (h2.hasDerivAt_log (0, w))
  have hp : (c p.1 0, c p.2 0) = p := by rw [hc h1, hc h2]
  have hd : HasFDerivAt hq (fderiv ℝ hq p) (c p.1 0, c p.2 0) := by
    rw [hp]; exact ((contDiff_hq (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have d2 : HasDerivAt (fun s => hq (c p.1 s, c p.2 s)) (fderiv ℝ hq p (vq w p)) 0 := by
    have := hd.comp_hasDerivAt (0 : ℝ) d
    exact this
  have d3 : HasDerivAt (fun s => hq (c p.1 s, c p.2 s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (hq p)).congr_of_eventuallyEq ?_
    filter_upwards [he h1, he h2] with s e1 e2
    show rho (expSU (c p.1 s) * (expSU (c p.2 s))⁻¹) = rho (expSU p.1 * (expSU p.2)⁻¹)
    rw [e1, e2]; congr 1; group
  exact d2.unique d3

/-! ## Parity -/

section Parity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem fderiv_neg_arg (F : E → G) (p : E) : fderiv ℝ (fun p => F (-p)) p = -fderiv ℝ F (-p) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := F) (x := p) (-1)
  simpa only [neg_smul, one_smul] using h

theorem dd_neg_of_even {F : E → G} (h : ∀ p, F (-p) = F p) (u p : E) : dd u F (-p) = -dd u F p := by
  have e : (fun p => F (-p)) = F := funext h
  have h1 := fderiv_neg_arg F p
  rw [e] at h1
  unfold dd
  rw [h1]; simp

theorem dd_neg_of_odd {F : E → G} (h : ∀ p, F (-p) = -F p) (u p : E) : dd u F (-p) = dd u F p := by
  have e : (fun p => F (-p)) = fun p => -F p := funext h
  have h1 := fderiv_neg_arg F p
  rw [e, fderiv_fun_neg] at h1
  unfold dd
  rw [neg_inj.1 h1]

theorem dd_zero_of_even {F : E → ℝ} (h : ∀ p, F (-p) = F p) (u : E) : dd u F 0 = 0 := by
  have := dd_neg_of_even h u 0
  rw [neg_zero] at this; linarith

end Parity

theorem hq_one (a : Lie N × Lie N) : dd a hq 0 = 0 := dd_zero_of_even hq_neg a

theorem hq_three (a b c : Lie N × Lie N) : dd a (dd b (dd c hq)) 0 = 0 :=
  dd_zero_of_even (fun p => dd_neg_of_odd (dd_neg_of_even hq_neg c) b p) a

/-! ## The second derivative -/

private theorem hq_line (a : Lie N × Lie N) (s : ℝ) : HasDerivAt (fun s : ℝ => hq (s • a))
    (-trN N (NormedSpace.exp (s • a.1.mat) * (a.1.mat - a.2.mat) * NormedSpace.exp (s • -a.2.mat))) s := by
  have e : (fun s : ℝ => hq (s • a)) = fun s => 1 - trN N (NormedSpace.exp (s • a.1.mat) * NormedSpace.exp (s • -a.2.mat)) := by
    funext s
    rw [hq_eq]
    have h1 : EL (s • a).1 = NormedSpace.exp (s • a.1.mat) := by
      unfold EL; rw [Prod.smul_fst, YMFlow.Lib.SUChart.mat_smul]
    have h2 : EL (-(s • a).2) = NormedSpace.exp (s • -a.2.mat) := by
      unfold EL; rw [Prod.smul_snd, ← smul_neg, YMFlow.Lib.SUChart.mat_smul, YMFlow.Lib.SUChart.lie_mat_neg]
    rw [h1, h2]
  rw [e]
  have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a.1.mat s
  have d2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a.2.mat) s
  have d := ((trN N).hasFDerivAt.comp_hasDerivAt s (d1.mul d2)).const_sub 1
  refine d.congr_deriv ?_
  congr 2
  noncomm_ring

private theorem hq_two_diag (a : Lie N × Lie N) : dd a (dd a hq) 0 = inner ℝ (a.1 - a.2) (a.1 - a.2) := by
  have l (s : ℝ) : HasDerivAt (fun s : ℝ => s • a) a s := by simpa using (hasDerivAt_id s).smul_const a
  have e (s : ℝ) : dd a hq (s • a) =
      -trN N (NormedSpace.exp (s • a.1.mat) * (a.1.mat - a.2.mat) * NormedSpace.exp (s • -a.2.mat)) := by
    have h := ((contDiff_hq (n := 1)).differentiable one_ne_zero (s • a)).hasFDerivAt.comp_hasDerivAt s (l s)
    have h' : HasDerivAt (fun s : ℝ => hq (s • a)) (fderiv ℝ hq (s • a) a) s := h
    exact h'.unique (hq_line a s)
  have hd : DifferentiableAt ℝ (dd a hq) ((0 : ℝ) • a) :=
    (contDiffAt_dd (m := 1) (n := 2) contDiff_hq.contDiffAt (by norm_num) a).differentiableAt (by norm_num)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (l 0)
  have h2 : HasDerivAt (fun s : ℝ => dd a hq (s • a)) (-trN N (a.1.mat * (a.1.mat - a.2.mat) + (a.1.mat - a.2.mat) * -a.2.mat)) 0 := by
    simp only [e]
    have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a.1.mat (0 : ℝ)
    have d2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a.2.mat) (0 : ℝ)
    have d := ((trN N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((d1.mul_const (a.1.mat - a.2.mat)).mul d2)).neg
    refine d.congr_deriv ?_
    rw [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, one_mul, mul_one]
    rfl
  have h3 := h1.unique h2
  rw [zero_smul] at h3
  refine Eq.trans h3 ?_
  rw [YMFlow.Lib.Misc.inner_eq, trN_apply, YMFlow.Lib.SUChart.lie_mat_sub]
  have t : (a.1.mat * (a.1.mat - a.2.mat) + (a.1.mat - a.2.mat) * -a.2.mat).trace =
      ((a.1.mat - a.2.mat) * (a.1.mat - a.2.mat)).trace := by
    simp only [mul_sub, sub_mul, mul_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
    rw [Matrix.trace_mul_comm a.2.mat a.1.mat]; ring
  rw [t, neg_div]

/-- **The second derivative of `h` at `0`.** -/
theorem hq_two (a b : Lie N × Lie N) : dd a (dd b hq) 0 = inner ℝ (a.1 - a.2) (b.1 - b.2) := by
  have hs : ContDiffAt ℝ 2 (hq (N := N)) 0 := contDiff_hq.contDiffAt
  have h1 := hq_two_diag (a + b)
  have h2 := hq_two_diag a
  have h3 := hq_two_diag b
  have h4 := dd_comm hs a b
  rw [dd_dd hs] at h1 h2 h3
  rw [dd_dd hs, dd_dd hs] at h4
  rw [dd_dd hs]
  simp only [map_add, add_apply, h2, h3, h4, Prod.fst_add, Prod.snd_add] at h1
  have e : a.1 + b.1 - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by abel
  rw [e, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (a.1 - a.2) (b.1 - b.2)] at h1
  linarith

/-! ## The fourth derivative -/

private theorem ev_diff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (h : ContDiffAt ℝ 1 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  filter_upwards [ev_smooth (n := 1) h] with y hy using hy.differentiableAt (by norm_num)

/-- The derivative of a pair of functions of the two components. -/
private theorem dd_pair {f : Lie N → Lie N} {p : Lie N × Lie N} (h1 : DifferentiableAt ℝ f p.1) (h2 : DifferentiableAt ℝ f p.2)
    (a : Lie N × Lie N) : dd a (fun p : Lie N × Lie N => (f p.1, f p.2)) p = (dd a.1 f p.1, dd a.2 f p.2) := by
  have d1 : HasFDerivAt (fun p : Lie N × Lie N => f p.1) ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
    h1.hasFDerivAt.comp p hasFDerivAt_fst
  have d2 : HasFDerivAt (fun p : Lie N × Lie N => f p.2) ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
    h2.hasFDerivAt.comp p hasFDerivAt_snd
  unfold dd
  rw [(d1.prodMk d2).fderiv]; rfl

/-- The second derivative of the field `v_w`. -/
theorem vq_two (w : Lie N) (a b : Lie N × Lie N) :
    dd a (dd b (vq w)) 0 = (dd a.1 (dd b.1 (ww (0, w))) 0, dd a.2 (dd b.2 (ww (0, w))) 0) := by
  have hw := contDiffAt_ww (N := N) (0, w) 2
  have e : dd b (vq w) =ᶠ[𝓝 0] fun p => (dd b.1 (ww (0, w)) p.1, dd b.2 (ww (0, w)) p.2) := by
    have g := ev_diff (hw.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    filter_upwards [(continuous_fst.tendsto (0 : Lie N × Lie N)).eventually g,
      (continuous_snd.tendsto (0 : Lie N × Lie N)).eventually g] with p h1 h2 using dd_pair h1 h2 b
  have d (u : Lie N) : DifferentiableAt ℝ (dd u (ww (0, w))) (0 : Lie N) :=
    (contDiffAt_dd (m := 1) (n := 2) hw (by norm_num) u).differentiableAt (by norm_num)
  rw [(dd_congr e a).self_of_nhds]
  have d1 : HasFDerivAt (fun p : Lie N × Lie N => dd b.1 (ww (0, w)) p.1)
      ((fderiv ℝ (dd b.1 (ww (0, w))) 0).comp (ContinuousLinearMap.fst ℝ _ _)) 0 :=
    HasFDerivAt.comp (0 : Lie N × Lie N) (g := dd b.1 (ww (0, w))) (f := Prod.fst) (d b.1).hasFDerivAt hasFDerivAt_fst
  have d2 : HasFDerivAt (fun p : Lie N × Lie N => dd b.2 (ww (0, w)) p.2)
      ((fderiv ℝ (dd b.2 (ww (0, w))) 0).comp (ContinuousLinearMap.snd ℝ _ _)) 0 :=
    HasFDerivAt.comp (0 : Lie N × Lie N) (g := dd b.2 (ww (0, w))) (f := Prod.snd) (d b.2).hasFDerivAt hasFDerivAt_snd
  show fderiv ℝ _ 0 a = _
  rw [(d1.prodMk d2).fderiv]; rfl

/-- **The fourth derivative of `h` in a diagonal direction.** -/
theorem hq_four (w : Lie N) (a b c : Lie N × Lie N) : dd (w, w) (dd a (dd b (dd c hq))) 0 =
    -(inner ℝ ((dd a (dd b (vq w)) 0).1 - (dd a (dd b (vq w)) 0).2) (c.1 - c.2) +
      inner ℝ ((dd a (dd c (vq w)) 0).1 - (dd a (dd c (vq w)) 0).2) (b.1 - b.2) +
      inner ℝ ((dd b (dd c (vq w)) 0).1 - (dd b (dd c (vq w)) 0).2) (a.1 - a.2)) := by
  have h := ward_third contDiff_hq.contDiffAt (contDiffAt_vq w 3) (hq_ward w) hq_one hq_three c b a
  rw [vq_zero, hq_two, hq_two, hq_two] at h
  exact h

/-- **The fourth derivative vanishes if three arguments lie on the diagonal.** -/
theorem hq_four_diag (w x y : Lie N) (c : Lie N × Lie N) : dd (w, w) (dd (x, x) (dd (y, y) (dd c hq))) 0 = 0 := by
  rw [hq_four, vq_two]
  simp

/-- The gapped directions: `D⁴h[(w,w),(w',w'),(g,0),(g,0)] = -2⟨D²w_w(0)[w',g], g⟩`. -/
theorem hq_four_gap (w w' g : Lie N) : dd (w, w) (dd (w', w') (dd (g, 0) (dd (g, 0) hq))) 0 =
    -2 * inner ℝ (dd w' (dd g (ww (0, w))) 0) g := by
  have z : dd w' (dd (0 : Lie N) (ww (0, w))) 0 = 0 := by
    have e : dd (0 : Lie N) (ww (0, w)) = fun _ => 0 := by funext p; simp [dd]
    rw [e]; simp [dd]
  rw [hq_four, vq_two]
  simp only [z, sub_zero, sub_self, inner_zero_right, add_zero]
  ring

/-! ## The Haar density -/

/-- The second derivative of `-log J` from the divergence identity. -/
theorem logJ_two (H : HaarChart N) (w w' : Lie N) : dd w (dd w' (logUpsilonNeg H)) 0 =
    ∑ β, inner ℝ (lieBasis N β) (dd w' (dd (lieBasis N β) (ww (0, w))) 0) := by
  have hl := YMFlow.Lib.Ward.contDiffAt_logUps H 2
  have hw := contDiffAt_ww (N := N) (0, w) 2
  have h1 : dd w' (lieD (ww (0, w)) (logUpsilonNeg H)) 0 = dd w (dd w' (logUpsilonNeg H)) 0 := by
    rw [dd_lie hl (hw.of_le (by norm_num))]
    have e1 : lieD (ww (0, w)) (dd w' (logUpsilonNeg H)) 0 = dd w (dd w' (logUpsilonNeg H)) 0 := by
      unfold lieD; rw [ww_at_zero]; simp [dd]
    have e2 : fderiv ℝ (logUpsilonNeg H) 0 = 0 := YMFlow.Lib.Ward.fderiv_eq_zero_of_even (by
      filter_upwards [Metric.ball_mem_nhds (0 : Lie N) H.r_pos] with A hA
      exact (YMFlow.Lib.Ward.logUpsilonNeg_neg H hA).symm)
    rw [e1]
    unfold lieD; rw [e2]; simp
  have h2 : lieD (ww (0, w)) (logUpsilonNeg H) =ᶠ[𝓝 0] fun A => ∑ β, inner ℝ (lieBasis N β) (dd (lieBasis N β) (ww (0, w)) A) :=
    YMFlow.Lib.Ward.haar_log H (0, w)
  rw [← h1, (dd_congr h2 w').self_of_nhds]
  have d (β : LieIdx N) : HasFDerivAt (dd (lieBasis N β) (ww (0, w))) (fderiv ℝ (dd (lieBasis N β) (ww (0, w))) 0) 0 :=
    ((contDiffAt_dd (m := 1) (n := 2) hw (by norm_num) _).differentiableAt (by norm_num)).hasFDerivAt
  have s : HasFDerivAt (fun A => ∑ β, inner ℝ (lieBasis N β) (dd (lieBasis N β) (ww (0, w)) A))
      (∑ β, (innerSL ℝ (lieBasis N β)).comp (fderiv ℝ (dd (lieBasis N β) (ww (0, w))) 0)) 0 :=
    HasFDerivAt.fun_sum fun β _ => (innerSL ℝ (lieBasis N β)).hasFDerivAt.comp (0 : Lie N) (d β)
  show fderiv ℝ _ 0 w' = _
  rw [s.fderiv, sum_apply]
  rfl

/-- **The cancellation between the coupling and Haar measure** (B:595-600). -/
theorem casimir (H : HaarChart N) (w w' : Lie N) :
    ∑ β, dd (w, w) (dd (w', w') (dd (lieBasis N β, 0) (dd (lieBasis N β, 0) hq))) 0 +
      2 * dd w (dd w' (logUpsilonNeg H)) 0 = 0 := by
  rw [logJ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hq_four_gap, real_inner_comm]; ring

end YMFlow.M3.Proofs.Ends
