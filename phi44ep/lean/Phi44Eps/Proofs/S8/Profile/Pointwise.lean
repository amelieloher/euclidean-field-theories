module

public import Phi44Eps.Statements.S8.GaussianComparison
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S8.Profile.Kernel
import Phi44Eps.Proofs.S8.Profile.Range

/-!
# Proposition 8.4, the pointwise bounds

Paper `paper/phi44eps.tex`, lines 2563–2571. With `u = G_R/χ_R`, `u⁰ = d_R G_R⁰` and `v = u - u⁰` one has `u^j - (u⁰)^j = q_j v` with a kernel `q_j` whose weighted norms are bounded, and
`(K_R q_j v)(x) = ∑ₓ v(z) (K_R q_j)(x-z)`. As a function of `z`, `R³ (1+|x|/R)^k (K_R q_j)(x-z)` is in the class (e.crit.class) with the power `2k`, up to a constant. The powers of `y_R = d_R χ_R` give the last term.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Comparison

variable {R N : ℝ} {k : ℕ} {a b f q : Site → ℝ}

/-! ### Powers -/

private theorem normLE_pow (hR : 0 < R) (hf : NormLE R k f N) (j : ℕ) : NormLE R k (siteConvPow f j) (N ^ j) := by
  induction j with
  | zero =>
    have h (x : Site) (hx : x ≠ 0) : |siteConvPow f 0 x| * wt R k x = 0 := by simp [siteConvPow, hx]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun x hx => h x (by simpa using hx), ?_⟩
    rw [tsum_eq_single 0 h]
    simp [siteConvPow, wt, siteNorm_eq]
  | succ j ih => exact ih.conv hR hf

private theorem siteConvPow_const_mul (c : ℝ) (f : Site → ℝ) (j : ℕ) : siteConvPow (fun x => c * f x) j = fun x => c ^ j * siteConvPow f j x := by
  induction j with
  | zero => funext x; simp [siteConvPow]
  | succ j ih =>
    funext x
    rw [siteConvPow, ih, siteConv_const_mul_left, siteConv_const_mul_right, siteConvPow]
    ring

/-- The kernel `q_j` with `a^j - b^j = q_j (a - b)`. -/
private noncomputable def quot (a b : Site → ℝ) : ℕ → Site → ℝ
  | 0 => fun _ => 0
  | j + 1 => fun x => siteConvPow a j x + siteConv (quot a b j) b x

/-- The bound of the norm of `q_j`. -/
private noncomputable def quotNorm (N : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => N ^ j + quotNorm N j * N

private theorem quotNorm_nonneg (hN : 0 ≤ N) (j : ℕ) : 0 ≤ quotNorm N j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [quotNorm]; positivity

private theorem normLE_quot (hR : 0 < R) (ha : NormLE R k a N) (hb : NormLE R k b N) (j : ℕ) : NormLE R k (quot a b j) (quotNorm N j) := by
  induction j with
  | zero => exact ⟨by simp [quot], by simp [quot, quotNorm]⟩
  | succ j ih => exact (normLE_pow hR ha j).add hR (ih.conv hR hb)

private theorem pow_sub_pow (hR : 0 < R) (ha : NormLE R k a N) (hb : NormLE R k b N) (j : ℕ) :
    (fun x => siteConvPow a j x - siteConvPow b j x) = siteConv (quot a b j) fun x => a x - b x := by
  have sa := ha.summable' hR
  have sb := hb.summable' hR
  induction j with
  | zero => funext x; simp [siteConvPow, quot, siteConv]
  | succ j ih =>
    have s1 := (normLE_pow hR ha j).summable' hR
    have s2 := (normLE_pow hR hb j).summable' hR
    have s3 := (normLE_quot hR ha hb j).summable' hR
    have s4 := sa.sub sb
    have e1 : siteConv (siteConv (quot a b j) b) (fun x => a x - b x) = siteConv (siteConv (quot a b j) fun x => a x - b x) b := by
      rw [siteConv_assoc s3 sb s4, siteConv_comm b, ← siteConv_assoc s3 s4 sb]
    have e2 : siteConv (fun x => siteConvPow a j x - siteConvPow b j x) b = fun x => siteConv (siteConvPow a j) b x - siteConv (siteConvPow b j) b x := by
      rw [siteConv_comm, siteConv_sub_right s1 s2 sb, siteConv_comm b, siteConv_comm b]
    funext x
    have e3 := congrFun (siteConv_add_left s1 (summable_siteConv s3 sb) s4) x
    have e4 := congrFun (siteConv_sub_right sa sb s1) x
    rw [e1, ← ih, e2, e4] at e3
    refine Eq.trans ?_ e3.symm
    rw [siteConvPow, siteConvPow]
    ring

/-! ### Convolutions with the smoothing kernel -/

private theorem wt_shift (hR : 0 < R) (x w : Site) : wt R k x ≤ wt R k (x - w) * wt R k w := by
  simpa using wt_add hR k (x - w) w

/-- `K_R q` decays if the moments of `q` are bounded. -/
private theorem conv_decay {D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (hK : ∀ x, R ^ 3 * |smoothingKernel R x| * wt R k x ≤ D) (hq : NormLE R k q N) (x : Site) :
    R ^ 3 * |siteConv (smoothingKernel R) q x| * wt R k x ≤ D * N := by
  have hx := wt_pos hR k x
  have h1 := hq.abs_tsum_le (ψ := fun w => R ^ 3 * wt R k x * smoothingKernel R (x - w)) hD fun w => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < R ^ 3 * wt R k x)]
    calc R ^ 3 * wt R k x * |smoothingKernel R (x - w)| ≤ R ^ 3 * (wt R k (x - w) * wt R k w) * |smoothingKernel R (x - w)| := by gcongr; exact wt_shift hR x w
      _ = R ^ 3 * |smoothingKernel R (x - w)| * wt R k (x - w) * wt R k w := by ring
      _ ≤ D * wt R k w := mul_le_mul_of_nonneg_right (hK _) (wt_pos hR k w).le
  have h2 : ∑' w, R ^ 3 * wt R k x * smoothingKernel R (x - w) * q w = R ^ 3 * wt R k x * siteConv (smoothingKernel R) q x := by
    rw [siteConv_comm, siteConv, ← tsum_mul_left]
    exact tsum_congr fun w => by ring
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < R ^ 3 * wt R k x)] at h1
  linarith

/-- The kernel `K_R q` as a test function. -/
private theorem conv_inClass {D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hK : ∀ x z, R ^ 3 * |smoothingKernel R (x + z) + smoothingKernel R (x - z) - 2 * smoothingKernel R x| * wt R k x ≤ D * (siteNorm z ^ 2 / R ^ 2 * wt R k z))
    (hq : NormLE R k q N) (x : Site) : InClass R (2 * k) (D * N) fun u => R ^ 3 * wt R k x * siteConv (smoothingKernel R) q (x - u) := fun u z => by
  have hx := wt_pos hR k x
  have hP : 0 < R ^ 3 * wt R k x := by positivity
  have sq := hq.summable' hR
  have h0 (y : Site) : siteConv (smoothingKernel R) q y = ∑' w, q w * smoothingKernel R (y - w) := by rw [siteConv_comm, siteConv]
  have hs (y : Site) := summable_conv_term sq (summable_kernel R) y
  set B : ℝ := D * (siteNorm z ^ 2 / R ^ 2 * wt R k z) * wt R k u with hB
  have hB0 : 0 ≤ B := by
    have := wt_pos hR k z
    have := wt_pos hR k u
    positivity
  have h1 := hq.abs_tsum_le (ψ := fun w => R ^ 3 * wt R k x * (smoothingKernel R (x - u - w + z) + smoothingKernel R (x - u - w - z) - 2 * smoothingKernel R (x - u - w))) hB0 fun w => by
    rw [abs_mul, abs_of_pos hP]
    have h2 : wt R k x ≤ wt R k (x - u - w) * wt R k w * wt R k u :=
      (wt_shift hR x u).trans (mul_le_mul_of_nonneg_right (wt_shift hR (x - u) w) (wt_pos hR k u).le)
    have h3 := wt_pos hR k u
    have h4 := wt_pos hR k w
    set S := |smoothingKernel R (x - u - w + z) + smoothingKernel R (x - u - w - z) - 2 * smoothingKernel R (x - u - w)| with hS
    calc R ^ 3 * wt R k x * S ≤ R ^ 3 * (wt R k (x - u - w) * wt R k w * wt R k u) * S := by gcongr
      _ = R ^ 3 * S * wt R k (x - u - w) * (wt R k w * wt R k u) := by ring
      _ ≤ D * (siteNorm z ^ 2 / R ^ 2 * wt R k z) * (wt R k w * wt R k u) := mul_le_mul_of_nonneg_right (hK _ _) (by positivity)
      _ = B * wt R k w := by rw [hB]; ring
  have e1 : ∑' w, R ^ 3 * wt R k x * (smoothingKernel R (x - u - w + z) + smoothingKernel R (x - u - w - z) - 2 * smoothingKernel R (x - u - w)) * q w =
      R ^ 3 * wt R k x * siteConv (smoothingKernel R) q (x - (u + z)) + R ^ 3 * wt R k x * siteConv (smoothingKernel R) q (x - (u - z)) -
        2 * (R ^ 3 * wt R k x * siteConv (smoothingKernel R) q (x - u)) := by
    have h5 := (((hs (x - (u + z))).hasSum.add (hs (x - (u - z))).hasSum).sub ((hs (x - u)).hasSum.mul_left 2)).mul_left (R ^ 3 * wt R k x)
    rw [← h0, ← h0, ← h0] at h5
    refine Eq.trans (tsum_congr fun w => ?_) (h5.tsum_eq.trans (by ring))
    have h6 : x - (u + z) - w = x - u - w - z := by abel
    have h7 : x - (u - z) - w = x - u - w + z := by abel
    rw [h6, h7]
    ring
  rw [e1] at h1
  refine h1.trans ?_
  have hN := hq.nonneg hR
  have h8 : wt R k z * wt R k u ≤ (1 + (siteNorm u + siteNorm z) / R) ^ (2 * k) := by
    have h9 := ratio_nonneg hR u
    have h10 := ratio_nonneg hR z
    rw [two_mul, pow_add, add_div]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) k) (pow_le_pow_left₀ (by linarith) (by linarith) k) (wt_pos hR k u).le (by positivity)
  calc B * N = D * N * (siteNorm z ^ 2 / R ^ 2 * (wt R k z * wt R k u)) := by rw [hB]; ring
    _ ≤ _ := by gcongr

/-! ### The bounds -/

/-- `|K_R(u^j - (u⁰)^j)(x)|` and `|K_R (u⁰)^j(x)|`, for `j ≤ 3`. -/
private theorem exists_unit_bounds {Ck : ℕ → ℝ} {Cnk : ℕ → ℕ → ℝ} {C₁ : ℝ} (h1 : ∀ k, 0 ≤ Ck k) (h2 : ∀ n k, 0 ≤ Cnk n k) (h3 : 0 ≤ C₁) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam T : ℝ}, CriticalRange Ck Cnk C₁ ε g lam T → ∀ R, T ≤ R → ∀ j ≤ 3, ∀ x : Site,
      R ^ 3 * |siteConv (smoothingKernel R) (fun y => siteConvPow (profileWeight ε g lam R) j y - siteConvPow (freeWeight ε R) j y) x| * wt R k x ≤
          C * (runningCoupling ε g lam R + (R / T) ^ (-(1 / 4) : ℝ)) ∧
        R ^ 3 * |siteConv (smoothingKernel R) (siteConvPow (freeWeight ε R) j) x| * wt R k x ≤ C := by
  obtain ⟨N, hN0, hN⟩ := exists_range_norms h1 h2 h3 k
  obtain ⟨A, hA0, hA⟩ := exists_test_bound h1 h2 h3 (2 * k)
  obtain ⟨D, hD0, hD⟩ := exists_kernel_decay k
  obtain ⟨E, hE0, hE⟩ := exists_kernel_second k
  have hQ (j : ℕ) := quotNorm_nonneg hN0 j
  set c : ℕ → ℝ := fun j => (E * quotNorm N j + 1) * A + D * N ^ j with hc
  have hc0 (j : ℕ) : 0 ≤ c j := by have := hQ j; positivity
  refine ⟨∑ j ∈ Finset.range 4, c j, Finset.sum_nonneg fun j _ => hc0 j, fun {ε g lam T} h R hR j hj x => ?_⟩
  have hcj : c j ≤ ∑ j ∈ Finset.range 4, c j := Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_range.2 (by omega))
  have hR1 : 1 ≤ R := h.one_lt.le.trans hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hT0 : 0 < T := one_pos.trans h.one_lt
  have hg := (scaledFlow ε g lam R h.param hR0 (h.finite R hR)).1.coupling_pos
  have hr : 0 ≤ runningCoupling ε g lam R + (R / T) ^ (-(1 / 4) : ℝ) := by positivity
  obtain ⟨na, nb, nv, -⟩ := hN h R hR
  have nq := normLE_quot hR0 na nb j
  have hx := wt_pos hR0 k x
  have hB : 0 < E * quotNorm N j + 1 := by have := hQ j; positivity
  constructor
  · have hψ := (conv_inClass hR0 hE0 (hE R hR1) nq x).div hB (by linarith) hR0
    have h4 := (hA h R hR _ hψ).2
    have sK := summable_kernel R
    have sq := nq.summable' hR0
    have sv := nv.summable' hR0
    have e1 : siteConv (smoothingKernel R) (fun y => siteConvPow (profileWeight ε g lam R) j y - siteConvPow (freeWeight ε R) j y) x =
        ∑' u, profileDifference ε g lam R u * siteConv (smoothingKernel R) (quot (profileWeight ε g lam R) (freeWeight ε R) j) (x - u) := by
      rw [pow_sub_pow hR0 na nb j, ← difference_eq, ← siteConv_assoc sK sq sv, siteConv_comm, siteConv]
    have e2 : ∑' u, (E * quotNorm N j + 1)⁻¹ * (R ^ 3 * wt R k x * siteConv (smoothingKernel R) (quot (profileWeight ε g lam R) (freeWeight ε R) j) (x - u)) * profileDifference ε g lam R u =
        (E * quotNorm N j + 1)⁻¹ * (R ^ 3 * wt R k x * siteConv (smoothingKernel R) (fun y => siteConvPow (profileWeight ε g lam R) j y - siteConvPow (freeWeight ε R) j y) x) := by
      rw [e1, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun u => by ring
    rw [e2, abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_le_iff₀ hB, abs_mul, abs_of_pos (by positivity : 0 < R ^ 3 * wt R k x)] at h4
    have h5 : (E * quotNorm N j + 1) * A ≤ ∑ j ∈ Finset.range 4, c j := le_trans (le_add_of_nonneg_right (by positivity)) hcj
    have h6 := mul_le_mul_of_nonneg_right h5 hr
    linarith
  · refine (conv_decay hR0 hD0 (hD R hR1) (normLE_pow hR0 nb j) x).trans (le_trans (le_add_of_nonneg_left ?_) hcj)
    exact mul_nonneg hB.le hA0

/-- The powers of a number near one. -/
private theorem pow_near_one {y e : ℝ} (h : |y - 1| ≤ 1 / 10) (h' : |y - 1| ≤ e) {j : ℕ} (hj : j ≤ 3) : |y ^ j| ≤ 2 ∧ |y ^ j - 1| ≤ 4 * e := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have he := (abs_nonneg _).trans h'
  have h0 : 0 ≤ y := by linarith
  have h3 : y ^ j ≤ 2 := by
    refine (pow_le_pow_left₀ h0 (by linarith : y ≤ 11 / 10) j).trans ((pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num))
  refine ⟨by rwa [abs_of_nonneg (pow_nonneg h0 j)], ?_⟩
  have h4 : |∑ i ∈ Finset.range j, y ^ i| ≤ 4 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg h0 i)]
    interval_cases j <;> simp [Finset.sum_range_succ] <;> nlinarith
  rw [← geom_sum_mul, abs_mul]
  exact mul_le_mul h4 h' (abs_nonneg _) (by norm_num)

end Comparison

open Comparison

/-- **Proposition 8.4** (`Phi44Eps.ProfileComparison.partPointwise.Stmt`, e.crit.gausspoint, line 2491). -/
theorem profileComparisonPointwise : Phi44Eps.ProfileComparison.partPointwise.Stmt := by
  filter_upwards [eventually_range] with Cw h
  obtain ⟨Ck, Cnk, C₁, h1, h2, h3, h⟩ := h
  choose C hC hbound using fun k => exists_unit_bounds h1 h2 h3 k
  obtain ⟨N, -, hN⟩ := exists_range_norms h1 h2 h3 0
  refine ⟨fun k => (2 + 4 * C₁) * C k, h.mono fun K _ ⟨εstar, hε, h⟩ => ⟨εstar, hε, fun ε h0 he g hg => ⟨(h ε h0 he g hg).1, fun R hR k j x hj hj3 => ?_⟩⟩⟩
  have hr := (h ε h0 he g hg).2
  have hR0 : 0 < R := one_pos.trans_le (hr.one_lt.le.trans hR)
  have hT0 : 0 < K.Rstar := one_pos.trans hr.one_lt
  have hs := (scaledFlow ε g _ R hr.param hR0 (hr.finite R hR)).1
  have hχ : cutChi ε g (criticalMass ε g) R ≠ 0 := hs.chi_pos.ne'
  obtain ⟨na, nb, -⟩ := hN hr R hR
  have sa := na.summable' hR0
  have sb := nb.summable' hR0
  set u := profileWeight ε g (criticalMass ε g) R with hu
  set y := runningMass ε g (criticalMass ε g) R with hy
  set r := runningCoupling ε g (criticalMass ε g) R + (R / K.Rstar) ^ (-(1 / 4) : ℝ) with hrr
  have hp : (0 : ℝ) ≤ (R / K.Rstar) ^ (-(1 / 4) : ℝ) := by positivity
  have eG : (fun z => cutMass ε R * twoPoint (criticalCutLaw ε g R 0) z) = fun z => y * u z := by
    funext z
    rw [hy, hu, runningMass, profileWeight]
    field_simp
  obtain ⟨b1, b2⟩ := hbound k hr R hR j hj3 x
  obtain ⟨p1, p2⟩ := pow_near_one (hr.strip R hR) (hr.mass R hR) hj3
  have hW := wt_pos hR0 k x
  have hCk := hC k
  have conv (Z B : ℝ) (hZ : R ^ 3 * |Z| * wt R k x ≤ B) : |Z| ≤ B * R ^ (-3 : ℝ) * (1 + siteNorm x / R) ^ (-(k : ℝ)) := by
    have e1 : R ^ (-3 : ℝ) = (R ^ 3)⁻¹ := by rw [Real.rpow_neg hR0.le]; norm_cast
    have e2 : (1 + siteNorm x / R) ^ (-(k : ℝ)) = (wt R k x)⁻¹ := by rw [Real.rpow_neg (by linarith [ratio_nonneg hR0 x]), Real.rpow_natCast, wt]
    rw [e1, e2, ← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hW, le_div_iff₀ (by positivity)]
    linarith
  intro G G₀
  have hG : G = fun z => y * u z := eG
  have hG₀ : G₀ = freeWeight ε R := rfl
  refine ⟨hG ▸ sa.mul_left y, hG₀ ▸ sb, ?_, ?_⟩
  · refine conv _ _ ?_
    have s1 := (normLE_pow hR0 na j).summable' hR0
    have s2 := (normLE_pow hR0 nb j).summable' hR0
    have e1 : siteConv (smoothingKernel R) (fun z => siteConvPow G j z - siteConvPow G₀ j z) x =
        y ^ j * siteConv (smoothingKernel R) (fun z => siteConvPow u j z - siteConvPow (freeWeight ε R) j z) x +
          (y ^ j - 1) * siteConv (smoothingKernel R) (siteConvPow (freeWeight ε R) j) x := by
      rw [hG, hG₀, siteConvPow_const_mul, siteConv_sub_right (s1.mul_left _) s2 (summable_kernel R), siteConv_sub_right s1 s2 (summable_kernel R), siteConv_const_mul_right]
      ring
    rw [e1]
    set X := siteConv (smoothingKernel R) (fun z => siteConvPow u j z - siteConvPow (freeWeight ε R) j z) x
    set Y := siteConv (smoothingKernel R) (siteConvPow (freeWeight ε R) j) x
    have hg := hs.coupling_pos
    calc R ^ 3 * |y ^ j * X + (y ^ j - 1) * Y| * wt R k x
        ≤ R ^ 3 * (|y ^ j| * |X| + |y ^ j - 1| * |Y|) * wt R k x := by
          gcongr
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ = |y ^ j| * (R ^ 3 * |X| * wt R k x) + |y ^ j - 1| * (R ^ 3 * |Y| * wt R k x) := by ring
      _ ≤ 2 * (C k * r) + 4 * (C₁ * runningCoupling ε g (criticalMass ε g) R) * C k := by gcongr
      _ ≤ 2 * (C k * r) + 4 * (C₁ * r) * C k := by gcongr; exact le_add_of_nonneg_right hp
      _ = (2 + 4 * C₁) * C k * r := by ring
  · refine (le_abs_self _).trans (conv _ _ (b2.trans ?_))
    nlinarith [mul_nonneg h3 hCk]

end Phi44Eps.Proofs
