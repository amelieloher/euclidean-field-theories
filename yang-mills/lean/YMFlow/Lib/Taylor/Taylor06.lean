module

public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Taylor.Taylor04

/-!
# YMFlow.Lib.Taylor.Taylor06

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Extension.Bracket`
- `YMFlow.M3.Proofs.Scaling.Taylor`
- `YMFlow.M3.Proofs.TwoVertices.Sites`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open Complex

/-- The truncated exponential series `Σ_{d<n} z^d/d!`. -/
def texp (n : ℕ) (z : ℂ) : ℂ := ∑ d ∈ Finset.range n, z ^ d / (d.factorial : ℂ)

/-- The number of Taylor terms subtracted for the order `a`: `(a-3)⁺`. -/
def nT (a : ℤ) : ℕ := (a - 3).toNat

/-- The bracket of the extension, for an integer order `a`. -/
def br (χ : ℝ → ℝ) (a : ℤ) (k x : Dir → ℝ) : ℂ :=
  exp (I * (M3.Extension.kdot k x : ℂ)) - (χ (4 * esq k) : ℂ) * texp (nT a) (I * (M3.Extension.kdot k x : ℂ))

lemma nT_sub_one (a : ℤ) : nT (a - 1) = nT a - 1 := by unfold nT; omega

lemma extIntegrand_eq (χ : ℝ → ℝ) (a : ℕ) (f : (Dir → ℝ) → ℂ) (x k : Dir → ℝ) :
    M3.Extension.extIntegrand χ a f x k = br χ a k x • f k := by
  unfold M3.Extension.extIntegrand br nT texp
  rw [smul_eq_mul, mul_comm]
  congr 2
  split_ifs with h
  · have : ((a : ℤ) - 3).toNat = a - 3 := by omega
    rw [this]
  · have : ((a : ℤ) - 3).toNat = 0 := by omega
    rw [this]; simp

lemma abs_kdot_le (k x : Dir → ℝ) : |M3.Extension.kdot k x| ≤ 4 * (‖k‖ * ‖x‖) := by
  unfold M3.Extension.kdot
  calc |∑ i, k i * x i| ≤ ∑ i, |k i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Dir, ‖k‖ * ‖x‖ := by
        gcongr with i
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm k i) (norm_le_pi_norm x i) (abs_nonneg _) (norm_nonneg _)
    _ = 4 * (‖k‖ * ‖x‖) := by simp

lemma hasDerivAt_texp_succ (n : ℕ) (w : ℂ) : HasDerivAt (texp (n + 1)) (texp n w) w := by
  have h : ∀ d ∈ Finset.range (n + 1), HasDerivAt (fun z : ℂ => z ^ d / (d.factorial : ℂ))
      ((d : ℂ) * w ^ (d - 1) / (d.factorial : ℂ)) w := fun d _ =>
    (hasDerivAt_pow d w).div_const _
  show HasDerivAt (fun z => ∑ d ∈ Finset.range (n + 1), z ^ d / (d.factorial : ℂ)) _ w
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  unfold texp
  rw [Finset.sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  have : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast d.succ_ne_zero
  field_simp

lemma hasDerivAt_texp (n : ℕ) (w : ℂ) : HasDerivAt (texp n) (texp (n - 1) w) w := by
  cases n with
  | zero =>
    have : texp 0 = fun _ => 0 := by ext z; simp [texp]
    rw [this]; simp; exact hasDerivAt_const _ _
  | succ n => simpa using hasDerivAt_texp_succ n w

lemma norm_texp_le (n : ℕ) (t : ℝ) (B : ℝ) (hB : 1 ≤ B) (ht : |t| ≤ B) :
    ‖texp n (I * t)‖ ≤ n * B ^ n := by
  unfold texp
  calc ‖∑ d ∈ Finset.range n, (I * t) ^ d / (d.factorial : ℂ)‖
      ≤ ∑ d ∈ Finset.range n, ‖(I * t) ^ d / (d.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.range n, B ^ n := by
        gcongr with d hd
        rw [norm_div, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
        calc |t| ^ d / d.factorial ≤ |t| ^ d := div_le_self (by positivity) h1
          _ ≤ B ^ d := pow_le_pow_left₀ (abs_nonneg _) ht d
          _ ≤ B ^ n := pow_le_pow_right₀ hB (Finset.mem_range.1 hd).le
    _ = n * B ^ n := by simp

/-- The Taylor remainder of `e^{it}`: `|e^{it} - T_n(it)| ≤ (n+2)|t|^n`, `n ≥ 1`. -/
lemma norm_exp_sub_texp_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖exp (I * t) - texp n (I * t)‖ ≤ (n + 2) * |t| ^ n := by
  rcases le_or_gt |t| 1 with ht | ht
  · have hx : ‖I * (t : ℂ)‖ = |t| := by
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have := Complex.exp_bound (x := I * t) (by rw [hx]; exact ht) (n := n) (by omega)
    unfold texp
    refine this.trans ?_
    rw [hx]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
    have : ((n.succ : ℝ) * ((n.factorial : ℝ) * n)⁻¹) ≤ n + 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      push_cast
      have : (1 : ℝ) ≤ (n.factorial : ℝ) * n := one_le_mul_of_one_le_of_one_le hf hn'
      nlinarith
    calc |t| ^ n * ((n.succ : ℝ) * ((n.factorial : ℝ) * n)⁻¹) ≤ |t| ^ n * (n + 2) := by gcongr
      _ = (n + 2) * |t| ^ n := by ring
  · have h1 := norm_texp_le n t |t| ht.le le_rfl
    calc ‖exp (I * t) - texp n (I * t)‖ ≤ ‖exp (I * t)‖ + ‖texp n (I * t)‖ := norm_sub_le _ _
      _ ≤ 1 + n * |t| ^ n := by rw [norm_exp_I_mul_ofReal]; linarith
      _ ≤ (n + 2) * |t| ^ n := by
        have : 1 ≤ |t| ^ n := one_le_pow₀ ht.le
        nlinarith

/-- The constant of `norm_br_le`. -/
def cB (n : ℕ) : ℝ := (n + 2) * 4 ^ n + n * 16 ^ n

lemma one_le_cB (n : ℕ) : 1 ≤ cB n := by
  unfold cB
  have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ n * 16 ^ n := by positivity
  nlinarith

lemma norm_br_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) (a : ℤ) (k x : Dir → ℝ) :
    ‖br χ a k x‖ ≤ cB (nT a) * (‖k‖ * max 1 ‖x‖) ^ nT a := by
  set n := nT a
  set t := M3.Extension.kdot k x
  have ht : |t| ≤ 4 * (‖k‖ * max 1 ‖x‖) :=
    (abs_kdot_le k x).trans (by gcongr; exact le_max_right _ _)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · unfold br; rw [← show n = nT a from rfl, hn]
    simp [texp, cB, norm_exp_I_mul_ofReal]
  have hχ0 : 0 ≤ χ (4 * esq k) ∧ χ (4 * esq k) ≤ 1 :=
    hχ.2.1 _ (by unfold esq; positivity)
  have e1 : br χ a k x = (exp (I * t) - texp n (I * t)) + (1 - (χ (4 * esq k) : ℂ)) * texp n (I * t) := by
    unfold br; ring
  have h1 := norm_exp_sub_texp_le n hn t
  have h1' : ‖exp (I * t) - texp n (I * t)‖ ≤ (n + 2) * 4 ^ n * (‖k‖ * max 1 ‖x‖) ^ n := by
    refine h1.trans ?_
    rw [mul_assoc, ← mul_pow]; gcongr
  have h2 : ‖(1 - (χ (4 * esq k) : ℂ)) * texp n (I * t)‖ ≤ n * 16 ^ n * (‖k‖ * max 1 ‖x‖) ^ n := by
    by_cases hc : χ (4 * esq k) = 1
    · rw [hc]; simp only [Complex.ofReal_one, sub_self, zero_mul, norm_zero]; positivity
    have hk : 1 / 4 ≤ ‖k‖ := by
      by_contra hk
      apply hc
      apply hχ.2.2.1 _ (by unfold esq; positivity)
      have := YMFlow.Lib.Poly.esq_le k
      have h0 : 0 ≤ ‖k‖ := norm_nonneg _
      nlinarith
    have hm : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
    have hB1 : 1 ≤ 16 * (‖k‖ * max 1 ‖x‖) := by nlinarith
    have hB : |t| ≤ 16 * (‖k‖ * max 1 ‖x‖) := by
      have : 0 ≤ ‖k‖ * max 1 ‖x‖ := by positivity
      linarith
    have h3 := norm_texp_le n t _ hB1 hB
    have h4 : ‖(1 - (χ (4 * esq k) : ℂ))‖ ≤ 1 := by
      rw [show (1 - (χ (4 * esq k) : ℂ)) = ((1 - χ (4 * esq k) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [norm_mul]
    calc ‖(1 - (χ (4 * esq k) : ℂ))‖ * ‖texp n (I * t)‖ ≤ 1 * (n * (16 * (‖k‖ * max 1 ‖x‖)) ^ n) := by
          gcongr
      _ = n * 16 ^ n * (‖k‖ * max 1 ‖x‖) ^ n := by rw [mul_pow]; ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  unfold cB
  linarith

/-- The dot product as a continuous bilinear map. -/
def dotL : (Dir → ℝ) →L[ℝ] (Dir → ℝ) →L[ℝ] ℝ :=
  ∑ i : Dir, (ContinuousLinearMap.proj i : (Dir → ℝ) →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : (Dir → ℝ) →L[ℝ] ℝ)

lemma dotL_apply (k x : Dir → ℝ) : dotL k x = M3.Extension.kdot k x := by
  simp [dotL, M3.Extension.kdot]

lemma norm_dotL_apply_le (k : Dir → ℝ) : ‖dotL k‖ ≤ 4 * ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [dotL_apply, Real.norm_eq_abs]
  exact (abs_kdot_le k x).trans (by ring_nf; rfl)

lemma norm_dotL_le : ‖dotL‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_dotL_apply_le

/-- The derivative of `x ↦ ik·x`: `v ↦ i(k·v)`. -/
def dC (k : Dir → ℝ) : (Dir → ℝ) →L[ℝ] ℂ := I • (Complex.ofRealCLM.comp (dotL k))

lemma dC_apply (k v : Dir → ℝ) : dC k v = I * (M3.Extension.kdot k v : ℂ) := by
  simp [dC, dotL_apply]

lemma hasFDerivAt_br (χ : ℝ → ℝ) (a : ℤ) (k x : Dir → ℝ) :
    HasFDerivAt (fun y => br χ a k y) (br χ (a - 1) k x • dC k) x := by
  set z : (Dir → ℝ) → ℂ := fun y => I * (M3.Extension.kdot k y : ℂ)
  have hz : HasFDerivAt z (dC k) x := by
    have h1 : HasFDerivAt (fun y => Complex.ofRealCLM (dotL k y))
        (Complex.ofRealCLM.comp (dotL k)) x := (Complex.ofRealCLM.comp (dotL k)).hasFDerivAt
    have h2 := h1.const_mul I
    simp only [Complex.ofRealCLM_apply, dotL_apply] at h2
    exact h2
  have he := hz.cexp
  have ht := (hasDerivAt_texp (nT a) (z x)).comp_hasFDerivAt x hz
  have hc := ht.const_mul (χ (4 * esq k) : ℂ)
  have := he.sub hc
  refine this.congr_fderiv ?_
  unfold br
  rw [nT_sub_one]
  ext v
  simp only [sub_apply, smul_apply, smul_eq_mul, z]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow

/-- The coefficient `[tⁿ]` of a matrix function, entry by entry. -/
def tcM_Scaling {ι κ : Type} (n : ℕ) (M : ℝ → Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun a c => taylorCoeff n (fun t => M t a c)

/-- The entries of a matrix function are `C²`. -/
def SmM {ι κ : Type} (M : ℝ → Matrix ι κ ℝ) : Prop := ∀ a c, ContDiff ℝ 2 (fun t => M t a c)

theorem iteratedDeriv_comp_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => f (c * t)) = fun t => c ^ n * iteratedDeriv n f (c * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    rw [deriv_const_mul_field']
    have := deriv_comp_mul_left c (iteratedDeriv n f) t
    simp only [smul_eq_mul] at this
    beta_reduce
    rw [this, pow_succ]
    ring

/-- `[tⁿ]f(ct) = cⁿ[tⁿ]f`, without hypothesis. -/
theorem taylorCoeff_comp_mul (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    taylorCoeff n (fun t => f (c * t)) = c ^ n * taylorCoeff n f := by
  simp only [taylorCoeff, iteratedDeriv_comp_mul, mul_zero]
  ring

theorem tcM_comp_mul {ι κ : Type} (c : ℝ) (M : ℝ → Matrix ι κ ℝ) (n : ℕ) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M (c * t)) = c ^ n • YMFlow.Lib.Taylor.tcM_Scaling n M := by
  funext a b
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.smul_apply, smul_eq_mul]
  exact taylorCoeff_comp_mul c (fun t => M t a b) n

theorem contDiffAt_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {n : ℕ} (hn : n ≤ 2) (x : ℝ) :
    ContDiffAt ℝ n f x :=
  (hf.of_le (by exact_mod_cast hn)).contDiffAt

theorem taylorCoeff_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun t => f t + g t) = taylorCoeff n f + taylorCoeff n g := by
  simp only [taylorCoeff]
  rw [iteratedDeriv_fun_add (contDiffAt_of_two hf hn 0) (contDiffAt_of_two hg hn 0), add_div]

theorem taylorCoeff_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) {n : ℕ}
    (hn : n ≤ 2) : taylorCoeff n (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, taylorCoeff n (f i) := by
  simp only [taylorCoeff]
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_of_two (hf i) hn 0), Finset.sum_div]

/-- The Leibniz rule for `[tⁿ]`. -/
theorem taylorCoeff_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {n : ℕ} (hn : n ≤ 2) :
    taylorCoeff n (fun t => f t * g t) =
      ∑ k ∈ Finset.range (n + 1), taylorCoeff k f * taylorCoeff (n - k) g := by
  simp only [taylorCoeff]
  have h := iteratedDeriv_mul (x := (0 : ℝ)) (contDiffAt_of_two hf hn 0) (contDiffAt_of_two hg hn 0)
  have hfg : (fun t => f t * g t) = f * g := rfl
  rw [hfg, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc := Nat.choose_mul_factorial_mul_factorial hk'
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  have hc' : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by exact_mod_cast hc
  have h3 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← hc']
  field_simp

theorem taylorCoeff_pow (k m : ℕ) : taylorCoeff k (fun t => t ^ m) = if k = m then 1 else 0 := by
  simp only [taylorCoeff]
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  · simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SmM

open Matrix
open YMFlow
variable {ι κ μ : Type} [Fintype κ]

theorem add {M M' : ℝ → Matrix ι μ ℝ} (h : SmM M) (h' : SmM M') : SmM (fun t => M t + M' t) :=
  fun a c => (h a c).add (h' a c)

theorem sub {M M' : ℝ → Matrix ι μ ℝ} (h : SmM M) (h' : SmM M') : SmM (fun t => M t - M' t) :=
  fun a c => (h a c).sub (h' a c)

theorem neg {M : ℝ → Matrix ι μ ℝ} (h : SmM M) : SmM (fun t => -M t) :=
  fun a c => (h a c).neg

theorem const (M : Matrix ι μ ℝ) : SmM (fun _ : ℝ => M) := fun _ _ => contDiff_const

theorem smul {f : ℝ → ℝ} {M : ℝ → Matrix ι μ ℝ} (hf : ContDiff ℝ 2 f) (h : SmM M) :
    SmM (fun t => f t • M t) :=
  fun a c => by simpa only [Matrix.smul_apply, smul_eq_mul] using hf.mul (h a c)

theorem mul {M : ℝ → Matrix ι κ ℝ} {M' : ℝ → Matrix κ μ ℝ} (h : SmM M) (h' : SmM M') :
    SmM (fun t => M t * M' t) := fun a c => by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun j _ => (h a j).mul (h' j c)

theorem sum {ν : Type} (s : Finset ν) {M : ν → ℝ → Matrix ι μ ℝ} (h : ∀ i, SmM (M i)) :
    SmM (fun t => ∑ i ∈ s, M i t) := fun a c => by
  simp only [Matrix.sum_apply]
  exact ContDiff.sum fun i _ => h i a c

end YMFlow.Lib.Taylor.SmM

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {ι κ μ : Type} [Fintype κ]

theorem tcM_add_Scaling {M M' : ℝ → Matrix ι μ ℝ} (h : SmM M) (h' : SmM M') {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t + M' t) = YMFlow.Lib.Taylor.tcM_Scaling n M + YMFlow.Lib.Taylor.tcM_Scaling n M' := by
  funext a c
  exact taylorCoeff_add (h a c) (h' a c) hn

theorem tcM_const_Scaling (M : Matrix ι μ ℝ) {n : ℕ} (hn : n ≠ 0) : YMFlow.Lib.Taylor.tcM_Scaling n (fun _ : ℝ => M) = 0 := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, taylorCoeff, iteratedDeriv_const, hn, if_false, zero_div]
  rfl

theorem tcM_zero_const (M : Matrix ι μ ℝ) : YMFlow.Lib.Taylor.tcM_Scaling 0 (fun _ : ℝ => M) = M := by
  funext a c
  simp [YMFlow.Lib.Taylor.tcM_Scaling, taylorCoeff]

theorem tcM_zero (M : ℝ → Matrix ι μ ℝ) : YMFlow.Lib.Taylor.tcM_Scaling 0 M = M 0 := by
  funext a c
  simp [YMFlow.Lib.Taylor.tcM_Scaling, taylorCoeff]

/-- The Leibniz rule for `tcM`. -/
theorem tcM_mul_Scaling {M : ℝ → Matrix ι κ ℝ} {M' : ℝ → Matrix κ μ ℝ} (h : SmM M) (h' : SmM M') {n : ℕ}
    (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t * M' t) = ∑ k ∈ Finset.range (n + 1), YMFlow.Lib.Taylor.tcM_Scaling k M * YMFlow.Lib.Taylor.tcM_Scaling (n - k) M' := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.mul_apply, Matrix.sum_apply]
  rw [taylorCoeff_sum _ (fun j => (h a j).mul (h' j c)) hn]
  simp only [taylorCoeff_mul (h a _) (h' _ c) hn]
  rw [Finset.sum_comm]

theorem tcM_const_mul (A : Matrix ι κ ℝ) {M : ℝ → Matrix κ μ ℝ} (h : SmM M) {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => A * M t) = A * YMFlow.Lib.Taylor.tcM_Scaling n M := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling (SmM.const A) h hn, Finset.sum_eq_single 0]
  · simp [tcM_zero_const]
  · intro k _ hk
    rw [YMFlow.Lib.Taylor.tcM_const_Scaling A hk, Matrix.zero_mul]
  · simp

theorem tcM_mul_const {M : ℝ → Matrix ι κ ℝ} (h : SmM M) (A : Matrix κ μ ℝ) {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t * A) = YMFlow.Lib.Taylor.tcM_Scaling n M * A := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling h (SmM.const A) hn, Finset.sum_eq_single n]
  · simp [tcM_zero_const]
  · intro k hk hkn
    have : n - k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    rw [YMFlow.Lib.Taylor.tcM_const_Scaling A this, Matrix.mul_zero]
  · simp

/-- Two functions with the same coefficients up to `n` have products with the same coefficient `n`. -/
theorem tcM_mul_congr_right {M : ℝ → Matrix ι κ ℝ} {B B' : ℝ → Matrix κ μ ℝ} (h : SmM M) (hB : SmM B)
    (hB' : SmM B') {n : ℕ} (hn : n ≤ 2) (hk : ∀ k ≤ n, YMFlow.Lib.Taylor.tcM_Scaling k B = YMFlow.Lib.Taylor.tcM_Scaling k B') :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t * B t) = YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t * B' t) := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling h hB hn, YMFlow.Lib.Taylor.tcM_mul_Scaling h hB' hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hk (n - k) (Nat.sub_le n k)]

theorem tcM_mul_congr_left {M M' : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ} (h : SmM M) (h' : SmM M')
    (hB : SmM B) {n : ℕ} (hn : n ≤ 2) (hk : ∀ k ≤ n, YMFlow.Lib.Taylor.tcM_Scaling k M = YMFlow.Lib.Taylor.tcM_Scaling k M') :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M t * B t) = YMFlow.Lib.Taylor.tcM_Scaling n (fun t => M' t * B t) := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling h hB hn, YMFlow.Lib.Taylor.tcM_mul_Scaling h' hB hn]
  refine Finset.sum_congr rfl fun k hk' => ?_
  rw [hk k (by have := Finset.mem_range.mp hk'; omega)]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {N : ℕ} {S S' : Type}

theorem smM_eval (F : TKer N S S') (s : S) (s' : S') : SmM (fun t => F.eval t s s') := fun a c => by
  simp only [TKer.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun n _ => (contDiff_id.pow _).mul contDiff_const

/-- The coefficients of `eval F` are those of `F`. -/
theorem tcM_eval_Scaling (F : TKer N S S') (s : S) (s' : S') (k : Fin 3) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t => F.eval t s s') = F k s s' := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, TKer.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [taylorCoeff_sum (f := fun (n : Fin 3) (t : ℝ) => t ^ (n : ℕ) * F n s s' a c) _
    (fun n => by fun_prop) (by omega)]
  rw [Finset.sum_eq_single k]
  · rw [taylorCoeff_pow_mul, if_pos rfl]
  · intro n _ hn
    have : (k : ℕ) ≠ n := fun h => hn (Fin.ext h).symm
    rw [taylorCoeff_pow_mul, if_neg this]
  · simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem contDiff_exp_matR {n : WithTop ℕ∞} : ContDiff ℝ n
    (NormedSpace.exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

/-- The entry `(a,c)` as a continuous linear map (Frobenius norm). -/
def entryL (a c : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M a c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem smM_exp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (M : Matrix ι ι ℝ) :
    SmM (fun t => NormedSpace.exp (f t • M)) := fun a c => by
  have h1 : ContDiff ℝ 2 (fun t => NormedSpace.exp (f t • M)) :=
    contDiff_exp_matR.comp (hf.smul contDiff_const)
  exact (entryL a c).contDiff.comp h1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.M3
variable {N : ℕ} {b : ℕ}

theorem enorm4_eq_norm (x : Dir → ℝ) : enorm4 x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ Dir)‖ := by
  rw [EuclideanSpace.norm_eq, enorm4, esq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem enorm4_add_le (x y : Dir → ℝ) : enorm4 (x + y) ≤ enorm4 x + enorm4 y := by
  simp only [enorm4_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

end YMFlow.Lib.Taylor
