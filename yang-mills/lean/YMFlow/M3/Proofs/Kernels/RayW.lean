module

public import YMFlow.M3.Proofs.Kernels.ExplD

/-!
# l.kernels, helper: weighted convolutions along the rays, moments at `k = 0`

Along `d + ne_2` the weights `w(u,d-u)^e/e!` do not depend on `n`. The moments of a kernel of orders `≤ 2` are the
derivatives of its symbol at `0`, hence known from the class of the symbol near `0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

variable {N : ℕ} {U : (Dir → ℝ) → ℂ} {s : ℝ}

lemma wE_ray (e : ℕ) (u d : Dir → ℝ) (n : ℕ) : wE e u (rayD d n - u) = wE e u d := by
  unfold wE wW rayD
  simp only [Pi.sub_apply, Function.update_of_ne (show (0 : Dir) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Dir) ≠ 2 by decide)]
  congr 2; ring

lemma Mom.mul_fun {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) {g : Pt ℤ → ℂ} {K : ℝ} {m : ℕ}
    (hg : ∀ y, ‖g y‖ ≤ K * (1 + ‖u y‖) ^ m) : Mom (fun y => c y * g y) u := fun M => by
  refine Summable.of_nonneg_of_le (fun y => by positivity) (fun y => ?_) ((hc (m + M)).mul_left K)
  rw [norm_mul, pow_add]
  calc ‖c y‖ * ‖g y‖ * (1 + ‖u y‖) ^ M ≤ ‖c y‖ * (K * (1 + ‖u y‖) ^ m) * (1 + ‖u y‖) ^ M := by gcongr; exact hg y
    _ = _ := by ring

lemma abs_wW_le (u d : Dir → ℝ) : |wW u d| ≤ ‖d‖ * (1 + ‖u‖) := by
  have a0 := norm_le_pi_norm u 0
  have a1 := norm_le_pi_norm u 1
  have b0 := norm_le_pi_norm d 0
  have b1 := norm_le_pi_norm d 1
  rw [Real.norm_eq_abs] at a0 a1 b0 b1
  unfold wW
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |u 0 * d 1 - u 1 * d 0| ≤ ‖u‖ * ‖d‖ + ‖u‖ * ‖d‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  nlinarith [norm_nonneg u, norm_nonneg d]

lemma Mom.mul_wE {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hc : Mom c u) (e : ℕ) (d : Dir → ℝ) :
    Mom (fun y => c y * (wE e (u y) d : ℂ)) u := by
  refine hc.mul_fun (K := ‖d‖ ^ e) (m := e) fun y => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, wE, abs_div, abs_pow]
  have h1 : (1 : ℝ) ≤ |(e.factorial : ℝ)| := by
    rw [abs_of_pos (by positivity)]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero e)
  refine (div_le_self (by positivity) h1).trans ?_
  rw [← mul_pow]
  gcongr
  exact abs_wW_le _ _

/-- The weighted sum along a ray. -/
def Inn (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (U : (Dir → ℝ) → ℂ) (e : ℕ) (d : Dir → ℝ) (n : ℕ) : ℂ :=
  ∑' y, c y * ((wE e (u y) (rayD d n - u y) : ℂ) * U (rayD d n - u y))

/-- The weighted kernel. -/
def cw (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (e : ℕ) (d : Dir → ℝ) : Pt ℤ → ℂ := fun y => c y * (wE e (u y) d : ℂ)

lemma cw_zero (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (d : Dir → ℝ) : cw c u 0 d = c := by
  funext y; simp [cw, wE]

lemma Inn_eq (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (U : (Dir → ℝ) → ℂ) (e : ℕ) (d : Dir → ℝ) (n : ℕ) :
    Inn c u U e d n = ∑' y, cw c u e d y * U (rayD d n - u y) := by
  unfold Inn cw; exact tsum_congr fun y => by rw [wE_ray]; ring

/-- The displacements met on a ray are `0` or of norm at least `1/4`. -/
def RayOK (u : Pt ℤ → Dir → ℝ) (d : Dir → ℝ) : Prop := ∀ (n : ℕ) y, rayD d n - u y = 0 ∨ 1 / 4 ≤ ‖rayD d n - u y‖

variable {c : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} {d : Dir → ℝ}

lemma inn_TS (hs : s ≤ 2) (hU : IsCl s 1 U) (hc : Mom c u) (hd : RayOK u d) (e : ℕ) :
    Tendsto (fun n => Inn c u U e d n - TS (cw c u e d) u U (rayD d n)) atTop (𝓝 0) := by
  simp only [Inn_eq]
  exact tendsto_conv_TS hs hU (hc.mul_wE e d) (tendsto_norm_rayD d) hd

lemma isCl_pd {m : ℕ} (hU : IsCl s m U) (b : Dir) : IsCl (s - 1) m (pd b U) :=
  hU.fderiv'.clm (ContinuousLinearMap.apply ℝ ℂ (Pi.single b 1))

lemma ray0 (hs : s < 0) (hU : IsCl s 1 U) (d : Dir → ℝ) : Tendsto (fun n => U (rayD d n)) atTop (𝓝 0) :=
  hU.tendsto hs (tendsto_norm_rayD d)

/-- The terms with the derivatives tend to `0` for `s < 1`. -/
lemma inn_lead (hs : s < 1) (hU : IsCl s 1 U) (hc : Mom c u) (hd : RayOK u d) (e : ℕ) :
    Tendsto (fun n => Inn c u U e d n - (∑' y, cw c u e d y) * U (rayD d n)) atTop (𝓝 0) := by
  have h1 := inn_TS (by linarith) hU hc hd e
  have h2 : Tendsto (fun n => ∑ a, (∑' y, cw c u e d y * (u y a : ℂ)) * pd a U (rayD d n)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (s := Finset.univ) (fun a _ =>
      (ray0 (by linarith) (isCl_pd hU a) d).const_mul (∑' y, cw c u e d y * (u y a : ℂ)))
    simpa using this
  have h3 : Tendsto (fun n => (1 / 2 : ℂ) * ∑ a, ∑ b, (∑' y, cw c u e d y * (u y a : ℂ) * (u y b : ℂ)) *
      pd a (pd b U) (rayD d n)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (s := Finset.univ) (fun a _ => tendsto_finsetSum (s := Finset.univ) (fun b _ =>
      (ray0 (by linarith) (isCl_pd (isCl_pd hU b) a) d).const_mul
        (∑' y, cw c u e d y * (u y a : ℂ) * (u y b : ℂ))))).const_mul (1 / 2 : ℂ)
    simpa using this
  have h := (h1.sub h2).add h3
  simp only [sub_zero, add_zero] at h
  refine h.congr fun n => ?_
  unfold TS; ring

lemma inn_zero (hs : s < 0) (hU : IsCl s 1 U) (hc : Mom c u) (hd : RayOK u d) (e : ℕ) :
    Tendsto (Inn c u U e d) atTop (𝓝 0) := by
  have h := (inn_lead (by linarith) hU hc hd e).add ((ray0 hs hU d).const_mul (∑' y, cw c u e d y))
  simpa using h

lemma inn_one (hs : s < 1) (hU : IsCl s 1 U) (hc : Mom c u) (hd : RayOK u d) (e : ℕ)
    (h0 : ∑' y, cw c u e d y = 0) : Tendsto (Inn c u U e d) atTop (𝓝 0) := by
  have h := inn_lead hs hU hc hd e
  simpa [h0] using h

/-! ## Moments at `k = 0` -/

lemma isSy_pd {a : ℝ} {f : (Dir → ℝ) → ℂ} (hf : IsSy a f) (b : Dir) : IsSy (a - 1) (pd b f) := by
  refine (hf.pdir (Pi.single b 1)).congr fun k hk => ?_
  simp only [pd]
  rw [fderivWithin_of_isOpen isOpen_Om hk]

/-- A continuous function in `S^a`, `a > 0`, vanishes at `0`. -/
lemma zero_of_isSy {a : ℝ} (ha : 0 < a) {f : (Dir → ℝ) → ℂ} (hc : Continuous f) (hf : IsSy a f) : f 0 = 0 := by
  obtain ⟨C, hC⟩ := hf.2 0
  have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun k : Dir → ℝ => C * ‖k‖ ^ a) (𝓝[≠] 0) (𝓝 0) := by
    have h3 : Tendsto (fun k : Dir → ℝ => C * ‖k‖ ^ a) (𝓝 0) (𝓝 (C * ‖(0 : Dir → ℝ)‖ ^ a)) :=
      ((continuous_norm.rpow_const fun _ => Or.inr ha.le).const_mul C).tendsto 0
    rw [norm_zero, Real.zero_rpow ha.ne', mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : Dir → ℝ) one_pos)]
      with k hk hk1
    have hk1' : ‖k‖ ≤ 1 := by simpa using hk1
    have := hC k ⟨hk, by linarith⟩ hk1'
    rwa [norm_iteratedFDerivWithin_zero, Nat.cast_zero, sub_zero] at this
  exact tendsto_nhds_unique h1 h4

lemma symb_zero (c : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) : symb c u 0 = ∑' y, c y := by
  unfold symb; exact tsum_congr fun y => by simp [M3.Extension.kdot]

lemma mom1_eq (hc : Mom c u) (a : Dir) : ∑' y, c y * (u y a : ℂ) = I * pd a (symb c u) 0 := by
  rw [← symb_mul_coord hc, symb_zero]

lemma mom2_eq (hc : Mom c u) (a b : Dir) : ∑' y, c y * (u y a : ℂ) * (u y b : ℂ) = -pd b (pd a (symb c u)) 0 := by
  have h := mom1_eq (hc.mul_coord a) b
  rw [h, show symb (fun z => c z * (u z a : ℂ)) u = fun k => I * pd a (symb c u) k from funext (symb_mul_coord hc a)]
  have hd : DifferentiableAt ℝ (pd a (symb c u)) 0 :=
    (((contDiff_symb hc).fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num) 0
  rw [pd_const_mul hd, ← mul_assoc, I_mul_I, neg_one_mul]

/-- The moments of `p` of order zero: `0`, `0`, `-2δ`. -/
lemma moments_sq (hc : Mom c u) {z : ℂ} (h : IsSy 4 fun k => symb c u k - esqC k * z) :
    ∑' y, c y = 0 ∧ (∀ a, ∑' y, c y * (u y a : ℂ) = 0) ∧
      ∀ a b, ∑' y, c y * (u y a : ℂ) * (u y b : ℂ) = if a = b then -2 * z else 0 := by
  have hs := contDiff_symb hc
  have he : ContDiff ℝ ∞ fun k => esqC k * z := contDiff_esqC.mul contDiff_const
  have hg : ContDiff ℝ ∞ fun k => symb c u k - esqC k * z := hs.sub he
  have hpc : ∀ {f : (Dir → ℝ) → ℂ} (_ : ContDiff ℝ ∞ f) (b : Dir), ContDiff ℝ ∞ (pd b f) := fun hf b =>
    (hf.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const
  have hsub : ∀ {f g : (Dir → ℝ) → ℂ} (_ : ContDiff ℝ ∞ f) (_ : ContDiff ℝ ∞ g) (b : Dir),
      (pd b fun k => f k - g k) = fun k => pd b f k - pd b g k := fun hf hg b => by
    funext k
    simp only [pd]
    rw [fderiv_fun_sub ((hf.differentiable (by norm_num)) k) ((hg.differentiable (by norm_num)) k)]
    rfl
  have hem : ∀ b, (pd b fun k => esqC k * z) = fun k => 2 * (k b : ℂ) * z := fun b => by
    funext k
    rw [pd_mul_const ((contDiff_esqC.differentiable (by norm_num)) k), pd_esqC]
  have e0 := zero_of_isSy (by norm_num) hg.continuous h
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · rw [← symb_zero c u]
    have : esqC 0 = 0 := by simp [esqC, esq]
    simpa [this] using e0
  · have e1 := zero_of_isSy (by norm_num) (hpc hg a).continuous (isSy_pd h a)
    rw [hsub hs he, hem] at e1
    rw [mom1_eq hc, show pd a (symb c u) 0 = 0 by simpa using e1, mul_zero]
  · have e2 := zero_of_isSy (by norm_num) (hpc (hpc hg a) b).continuous (isSy_pd (isSy_pd h a) b)
    rw [hsub hs he, hsub (hpc hs a) (hpc he a), hem] at e2
    have e3 : pd b (fun k : Dir → ℝ => 2 * (k a : ℂ) * z) 0 = if a = b then 2 * z else 0 := by
      rw [pd_mul_const (((differentiable_coordC a) 0).const_mul 2), pd_const_mul ((differentiable_coordC a) 0), pd_coord]
      split_ifs <;> simp
    beta_reduce at e2
    rw [e3] at e2
    rw [mom2_eq hc, sub_eq_zero.mp e2]
    split_ifs <;> ring

lemma moment_const (hc : Mom c u) {z : ℂ} (h : IsSy 2 fun k => symb c u k - z) : ∑' y, c y = z := by
  have e0 := zero_of_isSy (by norm_num) ((contDiff_symb hc).continuous.sub continuous_const) h
  rw [← symb_zero c u]
  exact sub_eq_zero.mp e0

/-- The total mass of the kernel with one weight. -/
lemma tsum_cw_one (hc : Mom c u) (d : Dir → ℝ) : ∑' y, cw c u 1 d y =
    (1 / 2) * ((∑' y, c y * (u y 0 : ℂ)) * (d 1 : ℂ) - (∑' y, c y * (u y 1 : ℂ)) * (d 0 : ℂ)) := by
  have h := (((hc.summ1 0).hasSum.mul_right (d 1 : ℂ)).sub ((hc.summ1 1).hasSum.mul_right (d 0 : ℂ))).mul_left (1 / 2 : ℂ)
  rw [← h.tsum_eq]
  refine tsum_congr fun y => ?_
  simp [cw, wE, wW]; ring

end YMFlow.M3.Proofs.Kernels
