module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Taylor coefficients for `RegularChartIdentity` (P2:L2709–2713, L2728–2735)

Nothing here depends on the model.

* `zero_of_isBigO`, `taylor_isBigO`, `iteratedDeriv_of_isBigO`: the Taylor coefficients of a
  smooth function of one variable are read from any polynomial approximation.
* `taylor_field`: the Taylor polynomial of a function on a normed space, with its remainder.
* `Jet2`: second order expansions at zero, closed under sums, products and polynomials.
-/

public section

open Filter Asymptotics Set MvPolynomial
open scoped Topology Nat

namespace SigmaModel.RegularChartIdentity

/-- A polynomial of degree below `n` which is of order `t ^ n` vanishes. -/
theorem zero_of_isBigO : ∀ (n : ℕ) (d : ℕ → ℝ),
    (fun t : ℝ => ∑ j ∈ Finset.range n, d j * t ^ j) =O[𝓝[≠] 0] (fun t => t ^ n) →
    ∀ j < n, d j = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro d h
    have hsplit (t : ℝ) : ∑ j ∈ Finset.range (n + 1), d j * t ^ j =
        t * (∑ j ∈ Finset.range n, d (j + 1) * t ^ j) + d 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      exact congrArg (· + d 0) (Finset.sum_congr rfl fun j _ => by ring)
    have h0 : d 0 = 0 := by
      have h1 : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), d j * t ^ j) (𝓝[≠] 0)
          (𝓝 (d 0)) := by
        have hc : Continuous (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), d j * t ^ j) := by
          fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        rwa [hsplit, zero_mul, zero_add] at this
      have h2 : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have := ((continuous_pow (n + 1)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        rwa [zero_pow n.succ_ne_zero] at this
      exact tendsto_nhds_unique h1 (h.trans_tendsto h2)
    have h3 : (fun t : ℝ => ∑ j ∈ Finset.range n, d (j + 1) * t ^ j) =O[𝓝[≠] 0]
        (fun t => t ^ n) := by
      obtain ⟨C, hC⟩ := h.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with t ht ht0
      rw [hsplit, h0, add_zero, norm_mul, pow_succ', norm_mul, mul_left_comm] at ht
      exact le_of_mul_le_mul_left ht (norm_pos_iff.2 ht0)
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact ih (fun j => d (j + 1)) h3 j (by omega)

/-- Taylor's theorem at zero with a remainder of order `t ^ n`. -/
theorem taylor_isBigO {k : ℝ → ℝ} {n : ℕ} (hk : ContDiffAt ℝ n k 0) :
    (fun t => k t - ∑ j ∈ Finset.range n, iteratedDeriv j k 0 / j ! * t ^ j)
      =O[𝓝 0] (fun t => t ^ n) := by
  obtain ⟨u, hu, hku⟩ := hk.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hu
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  have hs : ContDiffOn ℝ n k (Metric.ball 0 r) := hku.mono hsub
  have h := (taylor_isLittleO (convex_ball (0 : ℝ) r) h0 hs).isBigO
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds 0 hr)] at h
  have hT : (fun x => k x - taylorWithinEval k n (Metric.ball 0 r) 0 x) =ᶠ[𝓝 0]
      fun x => (k x - ∑ j ∈ Finset.range n, iteratedDeriv j k 0 / j ! * x ^ j) -
        iteratedDeriv n k 0 / n ! * x ^ n := by
    refine Eventually.of_forall fun x => ?_
    have he (j : ℕ) : iteratedDerivWithin j k (Metric.ball 0 r) 0 = iteratedDeriv j k 0 :=
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0
    have hsum : taylorWithinEval k n (Metric.ball 0 r) 0 x =
        ∑ j ∈ Finset.range (n + 1), iteratedDeriv j k 0 / j ! * x ^ j := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he, sub_zero, smul_eq_mul]
      ring
    simp only [hsum, Finset.sum_range_succ]
    ring
  have h1 : (fun x : ℝ => (x - 0) ^ n) = fun x => x ^ n := by simp
  rw [h1] at h
  have h2 := (h.congr' hT EventuallyEq.rfl).add
    ((isBigO_refl (fun x : ℝ => x ^ n) (𝓝 0)).const_mul_left (iteratedDeriv n k 0 / n !))
  exact h2.congr_left fun x => sub_add_cancel _ _

/-- The derivatives below order `n` are those of any polynomial approximation. -/
theorem iteratedDeriv_of_isBigO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (d : ℕ → ℝ)
    (h : (fun t => f t - ∑ j ∈ Finset.range n, d j * t ^ j) =O[𝓝 0] (fun t => t ^ n)) :
    ∀ j < n, iteratedDeriv j f 0 = (Nat.factorial j : ℝ) * d j := by
  intro j hj
  have h1 := h.sub (taylor_isBigO hf)
  have h2 : (fun t : ℝ => ∑ j ∈ Finset.range n,
      (iteratedDeriv j f 0 / (Nat.factorial j : ℝ) - d j) * t ^ j)
      =O[𝓝 0] (fun t => t ^ n) := by
    refine h1.congr_left fun t => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h3 := zero_of_isBigO n _ (h2.mono nhdsWithin_le_nhds) j hj
  have h4 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  rw [sub_eq_zero, div_eq_iff h4] at h3
  rw [h3, mul_comm]

/-- Taylor's theorem for a function on a normed space. -/
theorem taylor_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} {n : ℕ}
    (hH : ContDiffAt ℝ (n + 1 : ℕ) H 0) :
    (fun x => H x - ∑ m ∈ Finset.range (n + 1),
        iteratedFDeriv ℝ m H 0 (fun _ => x) / m !) =O[𝓝 0] (fun x => ‖x‖ ^ (n + 1)) := by
  obtain ⟨u, hu, hHu⟩ := hH.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hu
  have hs : ContDiffOn ℝ (n + 1 : ℕ) H (Metric.ball 0 r) := hHu.mono hsub
  have hat (y : E) (hy : y ∈ Metric.ball 0 r) : ContDiffAt ℝ (n + 1 : ℕ) H y :=
    hs.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hc : ContinuousAt (iteratedFDeriv ℝ (n + 1) H) 0 :=
    hH.continuousAt_iteratedFDeriv le_rfl
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  set B := ‖iteratedFDeriv ℝ (n + 1) H 0‖ + 1 with hB
  refine IsBigO.of_bound (B / n !) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr hδ)] with x hx
  rw [mem_ball_zero_iff] at hx
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • x‖ < min r δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL (t : ℝ) : L t = t • x := rfl
  have hLat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (n + 1 : ℕ) H (L t) := by
    refine hat _ (mem_ball_zero_iff.2 ?_)
    rw [hL]
    exact (hmem t ht).trans_le (min_le_left _ _)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (n + 1 : ℕ) (H ∘ L) t :=
    (hLat t ht).comp t L.contDiff.contDiffAt
  have hd (j : ℕ) (hj : j ≤ n + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j (H ∘ L) (Icc 0 1) t =
        iteratedFDeriv ℝ j H (t • x) (fun _ => x) := by
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc_zero_one)
      ((hg t ht).of_le hj') ht, iteratedDeriv_eq_iteratedFDeriv,
      DriftWard.iterated_linear_precomp L ((hLat t ht).of_le hj'),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
    congr 1
    funext i
    simp [hL]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) (H ∘ L) (Icc 0 1) t‖ ≤ B * ‖x‖ ^ (n + 1) := by
    intro t ht
    rw [hd _ le_rfl t ht]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h := hδb (show dist (t • x) 0 < δ by
      rw [dist_zero_right]; exact (hmem t ht).trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h
    have := norm_le_insert' (iteratedFDeriv ℝ (n + 1) H (t • x)) (iteratedFDeriv ℝ (n + 1) H 0)
    linarith
  have hon : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (H ∘ L) (Icc 0 1) := fun t ht => by
    have := (hg t ht).contDiffWithinAt (s := Icc (0 : ℝ) 1)
    exact_mod_cast this
  have h := taylor_mean_remainder_bound (f := H ∘ L) (a := 0) (b := 1) (n := n)
    zero_le_one hon h1 hbound
  have hT : taylorWithinEval (H ∘ L) n (Icc 0 1) 0 1 =
      ∑ m ∈ Finset.range (n + 1), iteratedFDeriv ℝ m H 0 (fun _ => x) / m ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j (by rw [Finset.mem_range] at hj; omega) 0 h0, zero_smul, sub_zero, one_pow,
      mul_one, smul_eq_mul, inv_mul_eq_div]
  rw [hT, sub_zero, one_pow, mul_one] at h
  have h2 : (H ∘ L) 1 = H x := by simp [hL]
  rw [h2] at h
  refine h.trans_eq ?_
  rw [Real.norm_of_nonneg (by positivity)]
  ring

/-! ## Second order expansions -/

/-- `k t = a + b t + c t² + O(t³)` at zero. -/
def Jet2 (k : ℝ → ℝ) (a b c : ℝ) : Prop :=
  (fun t => k t - (a + b * t + c * t ^ 2)) =O[𝓝 0] fun t => t ^ 3

namespace Jet2

variable {k l : ℝ → ℝ} {a b c a' b' c' : ℝ}

theorem congr (h : Jet2 k a b c) (he : ∀ t, l t = k t) : Jet2 l a b c := by
  have : l = k := funext he
  rwa [this]

theorem const (a : ℝ) : Jet2 (fun _ => a) a 0 0 :=
  (isBigO_zero _ _).congr_left fun t => by ring

theorem id : Jet2 (fun t => t) 0 1 0 :=
  (isBigO_zero _ _).congr_left fun t => by ring

theorem add (h : Jet2 k a b c) (h' : Jet2 l a' b' c') :
    Jet2 (fun t => k t + l t) (a + a') (b + b') (c + c') :=
  (IsBigO.add h h').congr_left fun t => by ring

theorem sub (h : Jet2 k a b c) (h' : Jet2 l a' b' c') :
    Jet2 (fun t => k t - l t) (a - a') (b - b') (c - c') :=
  (IsBigO.sub h h').congr_left fun t => by ring

theorem sum {ι : Type*} (s : Finset ι) {k : ι → ℝ → ℝ} {a b c : ι → ℝ}
    (h : ∀ i ∈ s, Jet2 (k i) (a i) (b i) (c i)) :
    Jet2 (fun t => ∑ i ∈ s, k i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  refine (IsBigO.sum h).congr_left fun t => ?_
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]

private theorem poly_isBigO (a b c : ℝ) :
    (fun t : ℝ => a + b * t + c * t ^ 2) =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  have h : Continuous (fun t : ℝ => a + b * t + c * t ^ 2) := by fun_prop
  exact (h.tendsto 0).isBigO_one ℝ

theorem isBigO_one (h : Jet2 k a b c) : k =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  have h3 : (fun t : ℝ => t ^ 3) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    ((continuous_pow 3).tendsto (0 : ℝ)).isBigO_one ℝ
  exact ((IsBigO.trans h h3).add (poly_isBigO a b c)).congr_left fun t => sub_add_cancel _ _

theorem mul (h : Jet2 k a b c) (h' : Jet2 l a' b' c') :
    Jet2 (fun t => k t * l t) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  have h1 : (fun t => (k t - (a + b * t + c * t ^ 2)) * l t) =O[𝓝 0] (fun t => t ^ 3) := by
    have := IsBigO.mul h h'.isBigO_one
    simpa only [mul_one] using this
  have h2 : (fun t => (a + b * t + c * t ^ 2) * (l t - (a' + b' * t + c' * t ^ 2)))
      =O[𝓝 0] (fun t => t ^ 3) := by
    have := (poly_isBigO a b c).mul h'
    simpa only [one_mul] using this
  have h3 : (fun t : ℝ => t ^ 3 * ((b * c' + c * b') + c * c' * t + 0 * t ^ 2))
      =O[𝓝 0] (fun t => t ^ 3) := by
    have := (isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)).mul
      (poly_isBigO (b * c' + c * b') (c * c') 0)
    simpa only [mul_one] using this
  exact ((h1.add h2).add h3).congr_left fun t => by ring

theorem const_mul (r : ℝ) (h : Jet2 k a b c) :
    Jet2 (fun t => r * k t) (r * a) (r * b) (r * c) :=
  (IsBigO.const_mul_left h r).congr_left fun t => by ring

theorem unique (h : Jet2 k a b c) (h' : Jet2 k a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  let d : ℕ → ℝ := fun j => if j = 0 then a - a' else if j = 1 then b - b' else c - c'
  have h1 : (fun t : ℝ => ∑ j ∈ Finset.range 3, d j * t ^ j) =O[𝓝 0] (fun t => t ^ 3) := by
    refine (IsBigO.sub h' h).congr_left fun t => ?_
    simp [d, Finset.sum_range_succ]
    ring
  have h2 := zero_of_isBigO 3 d (h1.mono nhdsWithin_le_nhds)
  have h3 := h2 0 (by norm_num)
  have h4 := h2 1 (by norm_num)
  have h5 := h2 2 (by norm_num)
  simp [d, sub_eq_zero] at h3 h4 h5
  exact ⟨h3, h4, h5⟩

theorem of_contDiffAt (h : ContDiffAt ℝ 3 k 0) :
    Jet2 k (k 0) (deriv k 0) (iteratedDeriv 2 k 0 / 2) := by
  have h' := taylor_isBigO (n := 3) (k := k) (by exact_mod_cast h)
  refine h'.congr_left fun t => ?_
  simp [Finset.sum_range_succ, iteratedDeriv_one]

theorem isBigO (h : Jet2 k a b c) :
    (fun t => k t - (a + b * t + c * t ^ 2)) =O[𝓝 0] fun t => t ^ 3 := h

theorem of_isBigO (h : (fun t => k t - (a + b * t + c * t ^ 2)) =O[𝓝 0] fun t => t ^ 3) :
    Jet2 k a b c := h

theorem congr' (h : Jet2 k a b c) (he : l =ᶠ[𝓝 0] k) : Jet2 l a b c :=
  IsBigO.congr' h (he.mono fun t ht => show k t - _ = l t - _ by rw [ht]) EventuallyEq.rfl

theorem sqrt_one_add (h : Jet2 k 0 b c) (hk : ContDiffAt ℝ 3 k 0) :
    Jet2 (fun t => √(1 + k t)) 1 (b / 2) (c / 2 - b ^ 2 / 8) := by
  have h0 : k 0 = 0 := (h.unique (of_contDiffAt hk)).1.symm
  have h1 : (0 : ℝ) < 1 + k 0 := by rw [h0, add_zero]; exact one_pos
  have hs : ContDiffAt ℝ 3 (fun t => √(1 + k t)) 0 :=
    (contDiffAt_const.add hk).sqrt h1.ne'
  have hj := of_contDiffAt hs
  have hsq : Jet2 (fun t => √(1 + k t) * √(1 + k t)) (1 + 0) (0 + b) (0 + c) := by
    refine ((const 1).add h).congr' ?_
    have : ∀ᶠ t in 𝓝 0, 0 < 1 + k t :=
      (continuousAt_const.add hk.continuousAt).eventually_const_lt h1
    filter_upwards [this] with t ht using Real.mul_self_sqrt ht.le
  obtain ⟨-, e1, e2⟩ := (hj.mul hj).unique hsq
  have e0 : √(1 + k 0) = 1 := by rw [h0, add_zero, Real.sqrt_one]
  rw [e0] at hj e1 e2
  have eb : deriv (fun t => √(1 + k t)) 0 = b / 2 := by linarith
  have ec : iteratedDeriv 2 (fun t => √(1 + k t)) 0 / 2 = c / 2 - b ^ 2 / 8 := by
    rw [eb] at e2
    linear_combination e2 / 2
  rwa [eb, ec] at hj

/-- A polynomial of expansions. The second coefficient is not named. -/
theorem polynomial {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℝ) (a b c : ι → ℝ)
    (h : ∀ i, Jet2 (γ i) (a i) (b i) (c i)) (p : MvPolynomial ι ℝ) :
    ∃ e : ℝ, Jet2 (fun t => eval (fun i => γ i t) p) (eval a p)
      (∑ i, eval a (pderiv i p) * b i) e := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, ?_⟩
    simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero] using const r
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨e', he'⟩ := hq
    refine ⟨e + e', ?_⟩
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using he.add he'
  | mul_X p j hp =>
    obtain ⟨e, he⟩ := hp
    have hb : ∑ i, eval a (pderiv i (p * X j)) * b i =
        eval a p * b j + (∑ i, eval a (pderiv i p) * b i) * a j := by
      have hi (i : ι) : eval a (pderiv i (p * X j)) * b i =
          eval a (pderiv i p) * b i * a j + (if i = j then eval a p * b i else 0) := by
        rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, eval_X, Pi.single_apply]
        by_cases hij : i = j
        · rw [ite_eq_left hij.symm, ite_eq_left hij, map_one]
          ring
        · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, map_zero]
          ring
      simp only [hi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_mul]
      ring
    refine ⟨eval a p * c j + (∑ i, eval a (pderiv i p) * b i) * b j + e * a j, ?_⟩
    rw [hb]
    simpa only [map_mul, eval_X] using he.mul (h j)

end Jet2

/-- A homogeneous form along an affine map is a polynomial. -/
theorem multilinear_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}
    [Fintype κ] {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (x₀ : E)
    (e : κ → E) :
    ∃ p : MvPolynomial κ ℝ, ∀ y : κ → ℝ,
      eval y p = M (fun _ => x₀ + ∑ c, y c • e c) := by
  classical
  refine ⟨∑ r : Fin m → Option κ, C (M fun i => (r i).elim x₀ e) *
    ∏ i, (r i).elim 1 MvPolynomial.X, fun y => ?_⟩
  have h : x₀ + ∑ c, y c • e c = ∑ o : Option κ, o.elim 1 y • o.elim x₀ e := by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, one_smul]
  rw [h, M.map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [M.map_smul_univ, smul_eq_mul, map_mul, eval_C, map_prod, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases r i <;> simp

/-! ## An even function along a path whose direction depends on the square of the time -/

/-- If `H` is even and `f s = H (s • Γ (s²))`, then the odd derivatives of `f` below order seven
vanish, and the even ones are read from the second order expansion of the three homogeneous
terms along `Γ`. -/
theorem even_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hH : ContDiffAt ℝ (7 : ℕ) H 0) (heven : (fun x => H (-x)) =ᶠ[𝓝 0] H) {Γ : ℝ → E}
    (hΓ : ContDiffAt ℝ (7 : ℕ) Γ 0) {a₀ a₁ a₂ : ℝ}
    (ha : Jet2 (fun t => iteratedFDeriv ℝ 2 H 0 (fun _ => Γ t) / 2 ! +
        t * (iteratedFDeriv ℝ 4 H 0 (fun _ => Γ t) / 4 !) +
        t ^ 2 * (iteratedFDeriv ℝ 6 H 0 (fun _ => Γ t) / 6 !)) a₀ a₁ a₂)
    {f : ℝ → ℝ} (hf : f =ᶠ[𝓝 0] fun s => H (s • Γ (s ^ 2))) :
    (iteratedDeriv 1 f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 ∧ iteratedDeriv 5 f 0 = 0) ∧
      iteratedDeriv 2 f 0 / 2 ! = a₀ ∧ iteratedDeriv 4 f 0 / 4 ! = a₁ ∧
      iteratedDeriv 6 f 0 / 6 ! = a₂ := by
  set D : ℕ → E → ℝ := fun m u => iteratedFDeriv ℝ m H 0 (fun _ => u) / m ! with hD
  have hsmul (m : ℕ) (c : ℝ) (u : E) : D m (c • u) = c ^ m * D m u := by
    have h := (iteratedFDeriv ℝ m H 0).map_smul_univ (fun _ => c) (fun _ => u)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    simp only [hD, h, mul_div_assoc]
  have hodd (m : ℕ) (hm : Odd m) (hm7 : m ≤ 7) (u : E) : D m u = 0 := by
    let L : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    have hL : L 0 = 0 := map_zero _
    have h1 := DriftWard.iterated_linear_precomp L (f := H) (x := 0) (j := m)
      (by rw [hL]; exact hH.of_le (by exact_mod_cast hm7))
    have h2 := (heven.iteratedFDeriv ℝ m).self_of_nhds
    rw [show (fun x => H (-x)) = H ∘ L from rfl, h1, hL] at h2
    have h3 := DFunLike.congr_fun h2 (fun _ => u)
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h3
    have h4 : D m ((-1 : ℝ) • u) = D m u := by
      rw [neg_one_smul]
      exact congrArg (· / (m ! : ℝ)) h3
    rw [hsmul, hm.neg_one_pow] at h4
    linarith
  have h7 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
    have := (continuous_pow 2).tendsto (0 : ℝ)
    rwa [zero_pow two_ne_zero] at this
  have hΓc : Tendsto (fun s : ℝ => Γ (s ^ 2)) (𝓝 0) (𝓝 (Γ 0)) :=
    hΓ.continuousAt.tendsto.comp h7
  have hx : Tendsto (fun s : ℝ => s • Γ (s ^ 2)) (𝓝 0) (𝓝 0) := by
    have := (tendsto_id (α := ℝ) (x := 𝓝 0)).smul hΓc
    rwa [zero_smul] at this
  have hF : ContDiffAt ℝ (7 : ℕ) (fun s : ℝ => H (s • Γ (s ^ 2))) 0 := by
    have hs : ContDiffAt ℝ (7 : ℕ) (fun s : ℝ => Γ (s ^ 2)) 0 := by
      have hp : ContDiffAt ℝ (7 : ℕ) (fun s : ℝ => s ^ 2) 0 := contDiffAt_id.pow 2
      have hg : ContDiffAt ℝ (7 : ℕ) Γ ((fun s : ℝ => s ^ 2) 0) := by
        simpa only [zero_pow two_ne_zero] using hΓ
      exact ContDiffAt.comp (g := Γ) (f := fun s : ℝ => s ^ 2) (0 : ℝ) hg hp
    have hH' : ContDiffAt ℝ (7 : ℕ) H ((fun s : ℝ => s • Γ (s ^ 2)) 0) := by
      simpa only [zero_smul] using hH
    exact hH'.comp (0 : ℝ) (contDiffAt_id.smul hs)
  have hT : (fun s : ℝ => H (s • Γ (s ^ 2)) - ∑ m ∈ Finset.range 7, D m (s • Γ (s ^ 2)))
      =O[𝓝 0] (fun s => s ^ 7) := by
    have h := (taylor_field (n := 6) hH).comp_tendsto hx
    refine h.trans ?_
    have hb : (fun s : ℝ => ‖Γ (s ^ 2)‖ ^ 7) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      (hΓc.norm.pow 7).isBigO_one ℝ
    have h1 := (isBigO_refl (fun s : ℝ => ‖s‖ ^ 7) (𝓝 0)).mul hb
    simp only [mul_one] at h1
    refine (h1.congr_left fun s => ?_).trans ?_
    · simp only [Function.comp_apply, norm_smul, mul_pow]
    · exact IsBigO.of_bound 1 (Eventually.of_forall fun s => by
        rw [norm_pow, norm_pow, norm_norm, one_mul])
  set a : ℝ → ℝ := fun t => D 2 (Γ t) + t * D 4 (Γ t) + t ^ 2 * D 6 (Γ t) with hadef
  have hA : (fun s : ℝ => s ^ 2 * (a (s ^ 2) - (a₀ + a₁ * s ^ 2 + a₂ * (s ^ 2) ^ 2)))
      =O[𝓝 0] (fun s => s ^ 7) := by
    have h := (Jet2.isBigO ha).comp_tendsto h7
    have h1 := (isBigO_refl (fun s : ℝ => s ^ 2) (𝓝 0)).mul h
    refine h1.trans ?_
    have h8 : (fun s : ℝ => s) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
      (tendsto_id (α := ℝ) (x := 𝓝 0)).isBigO_one ℝ
    have h9 := (isBigO_refl (fun s : ℝ => s ^ 7) (𝓝 0)).mul h8
    simp only [mul_one] at h9
    refine h9.congr_left fun s => ?_
    simp only [Function.comp_apply]
    ring
  set d : ℕ → ℝ := fun j => if j = 0 then H 0 else if j = 2 then a₀ else if j = 4 then a₁
    else if j = 6 then a₂ else 0 with hd
  have hmain : (fun s : ℝ => H (s • Γ (s ^ 2)) - ∑ j ∈ Finset.range 7, d j * s ^ j)
      =O[𝓝 0] (fun s => s ^ 7) := by
    refine (hT.add hA).congr_left fun s => ?_
    have h0 : D 0 (s • Γ (s ^ 2)) = H 0 := by
      simp [hD]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h0, hodd 1 (by decide) (by norm_num), hodd 3 (by decide) (by norm_num),
      hodd 5 (by decide) (by norm_num), hsmul 2, hsmul 4, hsmul 6]
    simp only [hd, hadef, ite_true, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, ite_false,
      one_ne_zero, Nat.reduceEqDiff]
    ring
  have key := iteratedDeriv_of_isBigO hF d hmain
  have hfd (j : ℕ) : iteratedDeriv j f 0 = iteratedDeriv j (fun s => H (s • Γ (s ^ 2))) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (Filter.EventuallyEq.iteratedFDeriv ℝ hf j).self_of_nhds]
  have hfact (j : ℕ) (hj : j < 7) : iteratedDeriv j f 0 / j ! = d j := by
    rw [hfd, key j hj, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hz (j : ℕ) (hj : j < 7) (h : d j = 0) : iteratedDeriv j f 0 = 0 := by
    rw [hfd, key j hj, h, mul_zero]
  refine ⟨⟨hz 1 (by norm_num) ?_, hz 3 (by norm_num) ?_, hz 5 (by norm_num) ?_⟩,
    (hfact 2 (by norm_num)).trans ?_, (hfact 4 (by norm_num)).trans ?_,
    (hfact 6 (by norm_num)).trans ?_⟩ <;> simp [hd]

end SigmaModel.RegularChartIdentity
