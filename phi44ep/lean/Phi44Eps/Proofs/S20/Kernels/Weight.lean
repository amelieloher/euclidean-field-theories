module

public import Phi44Eps.Statements.S9.Amplitude
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Weighted sums of kernels on the torus

`wt r x = 1 + |x|/r` is submultiplicative, so `wsum r M f = ∑ₓ |f(x)| (1+|x|/r)^M` is submultiplicative under convolutions (`wsum_conv`), and the convolution with a kernel keeps a
pointwise bound with the weight (`abs_conv_le`). For `r ≥ 1` the sum of `(1+|x|/r)^{-6}` is at most `64 r³` on every torus (`sum_inv_wt_le`). Bounds of a derivative in a
parameter are integrated by monotonicity (`abs_sub_le_of_deriv`, `wsum_sub_le_of_deriv`).
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

variable {N : ℕ}

/-! ### The periodic distance -/

theorem torusNorm_nonneg (x : TorusSite N) : 0 ≤ torusNorm x := norm_nonneg _

theorem torusNorm_zero : torusNorm (0 : TorusSite N) = 0 := by
  simp [torusNorm, siteNorm_eq, torusRep]

theorem torusNorm_add_le (u v : TorusSite N) : torusNorm (u + v) ≤ torusNorm u + torusNorm v := by
  have hrep (i : Fin 3) : (torusRep (u + v) i).natAbs ≤ (torusRep u i + torusRep v i).natAbs := by
    simp only [torusRep, Pi.add_apply, Int.natAbs_neg, ← neg_add]
    simpa only [neg_add, add_comm (-v i) (-u i)] using ZMod.natAbs_valMinAbs_add_le (-u i) (-v i)
  have hcoord (i : Fin 3) : |(torusRep (u + v) i : ℝ)| ≤ |((torusRep u i + torusRep v i : ℤ) : ℝ)| := by
    exact_mod_cast (show |torusRep (u + v) i| ≤ |torusRep u i + torusRep v i| by
      simp only [Int.abs_eq_natAbs]
      exact_mod_cast hrep i)
  have hmin : torusNorm (u + v) ≤ siteNorm (torusRep u + torusRep v) := by
    unfold torusNorm
    rw [siteNorm_eq, siteNorm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hcoord i))
  refine hmin.trans ?_
  have hsum : siteToSpace (torusRep u + torusRep v) = siteToSpace (torusRep u) + siteToSpace (torusRep v) := by
    ext i
    simp [siteToSpace]
  simpa only [torusNorm, siteNorm, hsum] using norm_add_le (siteToSpace (torusRep u)) (siteToSpace (torusRep v))

/-- The representative is the shortest one. -/
theorem torusNorm_torusProj_le [NeZero N] (z : Site) : torusNorm (torusProj N z) ≤ siteNorm z := by
  unfold torusNorm
  rw [siteNorm_eq, siteNorm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr ?_)
  have h : (torusRep (torusProj N z) i).natAbs ≤ (z i).natAbs := by
    simp only [torusRep, torusProj, Int.natAbs_neg]
    have h2 := ZMod.natAbs_min_of_le_div_two N ((-((z i : ℤ) : ZMod N)).valMinAbs) (-(z i)) (by simp)
      (ZMod.natAbs_valMinAbs_le _)
    rwa [Int.natAbs_neg] at h2
  exact_mod_cast (show |torusRep (torusProj N z) i| ≤ |z i| by
    simp only [Int.abs_eq_natAbs]
    exact_mod_cast h)

theorem abs_torusRep_le (x : TorusSite N) (i : Fin 3) : |(torusRep x i : ℝ)| ≤ torusNorm x := by
  rw [torusNorm, siteNorm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (torusRep x k : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))

theorem torusNorm_le_sum (x : TorusSite N) : torusNorm x ≤ ∑ i, |(torusRep x i : ℝ)| := by
  rw [torusNorm, siteNorm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three]
  nlinarith [sq_abs (torusRep x 0 : ℝ), sq_abs (torusRep x 1 : ℝ), sq_abs (torusRep x 2 : ℝ),
    mul_nonneg (abs_nonneg (torusRep x 0 : ℝ)) (abs_nonneg (torusRep x 1 : ℝ)),
    mul_nonneg (abs_nonneg (torusRep x 0 : ℝ)) (abs_nonneg (torusRep x 2 : ℝ)), mul_nonneg (abs_nonneg (torusRep x 1 : ℝ)) (abs_nonneg (torusRep x 2 : ℝ))]

theorem two_mul_abs_torusRep_le [NeZero N] (x : TorusSite N) (i : Fin 3) : 2 * |(torusRep x i : ℝ)| ≤ N := by
  have h := ZMod.natAbs_valMinAbs_le (-(x i))
  have h2 : 2 * (torusRep x i).natAbs ≤ N := by
    simp only [torusRep, Int.natAbs_neg]
    omega
  have h3 : ((2 * (torusRep x i).natAbs : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
  simpa [Nat.cast_natAbs] using h3

theorem torusNorm_le_side [NeZero N] (x : TorusSite N) : torusNorm x ≤ 2 * N := by
  have h := torusNorm_le_sum x
  simp only [Fin.sum_univ_three] at h
  linarith [two_mul_abs_torusRep_le x 0, two_mul_abs_torusRep_le x 1, two_mul_abs_torusRep_le x 2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem torusNorm_single_le [NeZero N] (i : Fin 3) : torusNorm (Pi.single i 1 : TorusSite N) ≤ 1 := by
  have h := torusNorm_torusProj_le (N := N) (Pi.single i 1)
  have h1 : torusProj N (Pi.single i 1) = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [torusProj]
    · simp [torusProj, hk]
  have h2 : siteNorm (Pi.single i 1) = 1 := by
    rw [siteNorm_eq, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rwa [h1, h2] at h

/-! ### The weight -/

/-- The weight `1 + |x|/r`. -/
@[expose] noncomputable def wt (r : ℝ) (x : TorusSite N) : ℝ := 1 + torusNorm x / r

theorem one_le_wt {r : ℝ} (hr : 0 < r) (x : TorusSite N) : 1 ≤ wt r x :=
  le_add_of_nonneg_right (div_nonneg (torusNorm_nonneg x) hr.le)

theorem wt_pos {r : ℝ} (hr : 0 < r) (x : TorusSite N) : 0 < wt r x := one_pos.trans_le (one_le_wt hr x)

theorem wt_add_le {r : ℝ} (hr : 0 < r) (x y : TorusSite N) : wt r (x + y) ≤ wt r x * wt r y := by
  have hx : 0 ≤ torusNorm x / r := div_nonneg (torusNorm_nonneg x) hr.le
  have hy : 0 ≤ torusNorm y / r := div_nonneg (torusNorm_nonneg y) hr.le
  have h : torusNorm (x + y) / r ≤ torusNorm x / r + torusNorm y / r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (torusNorm_add_le x y) hr.le
  unfold wt
  nlinarith [mul_nonneg hx hy]

theorem wt_le_mul_sub {r : ℝ} (hr : 0 < r) (x y : TorusSite N) : wt r x ≤ wt r y * wt r (x - y) := by
  have h := wt_add_le hr y (x - y)
  rwa [add_sub_cancel] at h

theorem wt_anti {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (x : TorusSite N) : wt r' x ≤ wt r x := by
  unfold wt
  gcongr
  exact torusNorm_nonneg x

theorem wt_le_mul {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (x : TorusSite N) : wt r x ≤ r' / r * wt r' x := by
  have hr' : 0 < r' := hr.trans_le h
  have h1 : r' / r * wt r' x = r' / r + torusNorm x / r := by
    unfold wt
    field_simp
  rw [h1, wt]
  gcongr
  exact (one_le_div hr).mpr h

theorem wt_single_le [NeZero N] {r : ℝ} (hr : 1 ≤ r) (i : Fin 3) : wt r (Pi.single i 1 : TorusSite N) ≤ 2 := by
  have h : torusNorm (Pi.single i 1 : TorusSite N) / r ≤ 1 :=
    (div_le_one (one_pos.trans_le hr)).mpr ((torusNorm_single_le i).trans hr)
  unfold wt
  linarith

/-! ### The sum of the inverse weight -/

private theorem sum_range_inv_sq_le {r : ℝ} (hr : 1 ≤ r) (K : ℕ) :
    ∑ m ∈ range (K + 1), ((1 + (m : ℝ) / r) ^ 2)⁻¹ ≤ 1 + r - r ^ 2 / (r + K) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have he (m : ℕ) : ((1 + (m : ℝ) / r) ^ 2)⁻¹ = r ^ 2 / (r + m) ^ 2 := by
    have : 0 < r + m := by positivity
    field_simp
  simp_rw [he]
  induction K with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, add_zero]
    refine le_of_eq ?_
    field_simp
    ring
  | succ K ih =>
    rw [sum_range_succ]
    have h1 : 0 < r + K := by positivity
    have h2 : r ^ 2 / (r + ((K + 1 : ℕ) : ℝ)) ^ 2 ≤ r ^ 2 / (r + K) - r ^ 2 / (r + ((K + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ r ^ 2 * (r + (K + 1)) := by positivity
      nlinarith
    linarith

private theorem sum_int_le {r : ℝ} (hr : 1 ≤ r) (s : Finset ℤ) (hs : Set.InjOn Int.natAbs (s : Set ℤ)) :
    ∑ n ∈ s, ((1 + |(n : ℝ)| / r) ^ 2)⁻¹ ≤ 2 * r := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : ∑ n ∈ s, ((1 + |(n : ℝ)| / r) ^ 2)⁻¹ = ∑ m ∈ s.image Int.natAbs, ((1 + (m : ℝ) / r) ^ 2)⁻¹ := by
    rw [sum_image hs]
    exact sum_congr rfl fun n _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 : s.image Int.natAbs ⊆ range ((s.image Int.natAbs).sup id + 1) := fun m hm =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hm))
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity).trans ((sum_range_inv_sq_le hr _).trans ?_)
  have : 0 ≤ r ^ 2 / (r + (((s.image Int.natAbs).sup id : ℕ) : ℝ)) := by positivity
  linarith

private theorem sum_line_le [NeZero N] {r : ℝ} (hr : 1 ≤ r) :
    ∑ a : ZMod N, ((1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ 2)⁻¹ ≤ 4 * r := by
  classical
  have hinj : Function.Injective fun a : ZMod N => -(-a).valMinAbs := fun a b h => by
    have h' := ZMod.valMinAbs_inj.mp (neg_injective h)
    exact neg_injective h'
  have h1 : ∑ a : ZMod N, ((1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ 2)⁻¹ =
      ∑ n ∈ univ.image (fun a : ZMod N => -(-a).valMinAbs), ((1 + |(n : ℝ)| / r) ^ 2)⁻¹ :=
    (sum_image (f := fun n : ℤ => ((1 + |(n : ℝ)| / r) ^ 2)⁻¹) hinj.injOn).symm
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun n : ℤ => 0 ≤ n)]
  have h2 := sum_int_le hr ((univ.image (fun a : ZMod N => -(-a).valMinAbs)).filter fun n : ℤ => 0 ≤ n) fun a ha b hb h => by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  have h3 := sum_int_le hr ((univ.image (fun a : ZMod N => -(-a).valMinAbs)).filter fun n : ℤ => ¬ 0 ≤ n) fun a ha b hb h => by
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  linarith

/-- For `r ≥ 1` the sum of `(1+|x|/r)^{-6}` over the torus is at most `64 r³`. -/
theorem sum_inv_wt_le [NeZero N] {r : ℝ} (hr : 1 ≤ r) : ∑ x : TorusSite N, (wt r x ^ 6)⁻¹ ≤ 64 * r ^ 3 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 (x : TorusSite N) : (wt r x ^ 6)⁻¹ ≤ ∏ i, ((1 + |((-(-x i).valMinAbs : ℤ) : ℝ)| / r) ^ 2)⁻¹ := by
    rw [prod_inv_distrib]
    refine inv_anti₀ (prod_pos fun i _ => by positivity) ?_
    refine (prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_).trans_eq
      (show ∏ _i : Fin 3, wt r x ^ 2 = wt r x ^ 6 by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul])
    have := abs_torusRep_le x i
    unfold wt
    gcongr
    exact this
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  have h2 := Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset (ZMod N)))
    fun _ a => ((1 + |((-(-a).valMinAbs : ℤ) : ℝ)| / r) ^ 2)⁻¹
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_const, card_univ, Fintype.card_fin]
  calc _ ≤ (4 * r) ^ 3 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_line_le hr) 3
    _ = _ := by ring

/-! ### Weighted sums -/

variable [NeZero N]

/-- The weighted sum `∑ₓ |f(x)| (1+|x|/r)^M`. -/
@[expose] noncomputable def wsum (r : ℝ) (M : ℕ) (f : TorusField N) : ℝ := ∑ x, |f x| * wt r x ^ M

theorem wsum_nonneg {r : ℝ} (hr : 0 < r) (M : ℕ) (f : TorusField N) : 0 ≤ wsum r M f :=
  sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (pow_nonneg (wt_pos hr x).le _)

theorem wsum_add_le {r : ℝ} (hr : 0 < r) (M : ℕ) (f g : TorusField N) : wsum r M (fun x => f x + g x) ≤ wsum r M f + wsum r M g := by
  unfold wsum
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (wt_pos hr x).le _)

theorem wsum_const_mul (r : ℝ) (M : ℕ) (c : ℝ) (f : TorusField N) : wsum r M (fun x => c * f x) = |c| * wsum r M f := by
  simp only [wsum, abs_mul, mul_assoc, mul_sum]

theorem wsum_mono_pow {r : ℝ} (hr : 0 < r) {M M' : ℕ} (h : M ≤ M') (f : TorusField N) : wsum r M f ≤ wsum r M' f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_wt hr x) h) (abs_nonneg _)

/-- A larger length gives a smaller weight. -/
theorem wsum_anti {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (M : ℕ) (f : TorusField N) : wsum r' M f ≤ wsum r M f :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos (hr.trans_le h) x).le (wt_anti hr h x) M) (abs_nonneg _)

theorem wsum_le_mul {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (M : ℕ) (f : TorusField N) : wsum r M f ≤ (r' / r) ^ M * wsum r' M f := by
  unfold wsum
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wt_pos hr x).le (wt_le_mul hr h x) M) (abs_nonneg _)

/-- A pointwise bound with six more powers of the weight. -/
theorem wsum_le_of_abs_le {r : ℝ} (hr : 1 ≤ r) (M : ℕ) {f : TorusField N} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, |f x| ≤ B * (wt r x ^ (M + 6))⁻¹) :
    wsum r M f ≤ 64 * B * r ^ 3 := by
  have hr0 : 0 < r := one_pos.trans_le hr
  calc wsum r M f ≤ ∑ x, B * (wt r x ^ 6)⁻¹ := sum_le_sum fun x _ => by
        have hw := wt_pos hr0 x
        refine (mul_le_mul_of_nonneg_right (h x) (pow_nonneg hw.le M)).trans_eq ?_
        rw [pow_add]
        field_simp
    _ = B * ∑ x : TorusSite N, (wt r x ^ 6)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ B * (64 * r ^ 3) := mul_le_mul_of_nonneg_left (sum_inv_wt_le hr) hB
    _ = _ := by ring

/-! ### Convolutions -/

theorem conv_comm (a b : TorusField N) (x : TorusSite N) : ∑ y, a (x - y) * b y = ∑ y, a y * b (x - y) := by
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  exact sum_congr rfl fun y _ => by simp

/-- The weighted sum of a convolution. -/
theorem wsum_conv {r : ℝ} (hr : 0 < r) (M : ℕ) (a b : TorusField N) :
    wsum r M (fun x => ∑ y, a (x - y) * b y) ≤ wsum r M a * wsum r M b := by
  calc _ ≤ ∑ x, ∑ y, |a (x - y)| * wt r (x - y) ^ M * (|b y| * wt r y ^ M) := by
        refine sum_le_sum fun x _ => ?_
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg (wt_pos hr x).le _)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul]
        have h := pow_le_pow_left₀ (wt_pos hr x).le (wt_le_mul_sub hr x y) M
        rw [mul_pow] at h
        calc _ ≤ |a (x - y)| * |b y| * (wt r y ^ M * wt r (x - y) ^ M) := by gcongr
          _ = _ := by ring
    _ = ∑ y, ∑ x, |a (x - y)| * wt r (x - y) ^ M * (|b y| * wt r y ^ M) := sum_comm
    _ = _ := by
        have hs (y : TorusSite N) : ∑ x, |a (x - y)| * wt r (x - y) ^ M * (|b y| * wt r y ^ M) = wsum r M a * (|b y| * wt r y ^ M) := by
          rw [← sum_mul]
          congr 1
          exact Equiv.sum_comp (Equiv.subRight y) fun z => |a z| * wt r z ^ M
        rw [sum_congr rfl fun y _ => hs y, ← mul_sum]
        rfl

/-- The convolution with a kernel of finite weighted sum keeps a pointwise bound. -/
theorem abs_conv_le {r : ℝ} (hr : 0 < r) (M : ℕ) (a b : TorusField N) {B : ℝ} (hb : ∀ x, |b x| ≤ B * (wt r x ^ M)⁻¹) (x : TorusSite N) :
    |∑ y, a y * b (x - y)| ≤ wsum r M a * B * (wt r x ^ M)⁻¹ := by
  have hw := wt_pos hr x
  have hB : 0 ≤ B := by
    have h := (abs_nonneg _).trans (hb x)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [wsum, sum_mul, sum_mul]
  refine sum_le_sum fun y _ => ?_
  have hy := wt_pos hr y
  have hxy := wt_pos hr (x - y)
  rw [abs_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (abs_nonneg _)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have h := pow_le_pow_left₀ hw.le (wt_le_mul_sub hr x y) M
  rw [mul_pow] at h
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp
  linarith

theorem torusDiff_conv (i : Fin 3) (a b : TorusField N) (x : TorusSite N) :
    torusDiff i (fun x => ∑ y, a y * b (x - y)) x = ∑ y, a y * torusDiff i b (x - y) := by
  simp only [torusDiff, mul_sub, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun y _ => by rw [add_sub_right_comm]

/-! ### Integration of bounds in a parameter -/

/-- If `|g'| ≤ B'`, then `|g(c) - g(a)| ≤ B(c) - B(a)`. -/
theorem abs_sub_le_of_deriv {g g' B B' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hg : ∀ τ ∈ Set.Icc a c, HasDerivAt g (g' τ) τ)
    (hB : ∀ τ ∈ Set.Icc a c, HasDerivAt B (B' τ) τ) (h : ∀ τ ∈ Set.Icc a c, |g' τ| ≤ B' τ) : |g c - g a| ≤ B c - B a := by
  have key (σ : ℝ) (hσ : |σ| = 1) : σ * (g c - g a) ≤ B c - B a := by
    have hd (τ : ℝ) (hτ : τ ∈ Set.Icc a c) : HasDerivAt (fun τ => B τ - σ * g τ) (B' τ - σ * g' τ) τ := (hB τ hτ).sub ((hg τ hτ).const_mul σ)
    have hm : MonotoneOn (fun τ => B τ - σ * g τ) (Set.Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
      rw [(hd τ (interior_subset hτ)).deriv, sub_nonneg]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]
      exact h τ (interior_subset hτ)
    have := hm (Set.left_mem_Icc.mpr hac) (Set.right_mem_Icc.mpr hac) hac
    simp only at this
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [key (-1) (by simp)]
  · linarith [key 1 (by simp)]

/-- The same for weighted sums. -/
theorem wsum_sub_le_of_deriv {r : ℝ} (hr : 0 < r) (M : ℕ) {f f' : ℝ → TorusField N} {B B' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hf : ∀ τ ∈ Set.Icc a c, ∀ x, HasDerivAt (fun τ => f τ x) (f' τ x) τ) (hB : ∀ τ ∈ Set.Icc a c, HasDerivAt B (B' τ) τ)
    (h : ∀ τ ∈ Set.Icc a c, wsum r M (f' τ) ≤ B' τ) : wsum r M (fun x => f c x - f a x) ≤ B c - B a := by
  set σ : TorusField N := fun x => SignType.sign (f c x - f a x) with hσ
  have hσ1 (x : TorusSite N) : |σ x| ≤ 1 := by
    simp only [hσ]
    rcases lt_trichotomy (f c x - f a x) 0 with h | h | h <;> simp [h]
  have h1 := abs_sub_le_of_deriv (g := fun τ => ∑ x, σ x * wt r x ^ M * f τ x) (g' := fun τ => ∑ x, σ x * wt r x ^ M * f' τ x) hac
    (fun τ hτ => HasDerivAt.fun_sum fun x _ => (hf τ hτ x).const_mul _) hB fun τ hτ => by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans (h τ hτ))
      have hw := pow_nonneg (wt_pos hr x).le M
      rw [abs_mul, abs_mul, abs_of_nonneg hw, mul_comm |f' τ x|]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw (hσ1 x)) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  rw [← sum_sub_distrib, wsum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sub, mul_right_comm]
  congr 1
  simp only [hσ]
  exact (sign_mul_self _).symm

end Phi44Eps.Proofs.LowerKernel
