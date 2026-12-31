module

public import YMFlow.M2.Proofs.BlockSymbols.Wt
public import YMFlow.M2.Proofs.BlockSymbols.Weighted
public import YMFlow.M2.Proofs.BlockSymbols.OrthSum
public import YMFlow.M2.Proofs.BlockSymbols.Cancel

/-!
# x.blocksymbols: the weighted estimate on the box and the trace (11:379-407)

`WIn` collects what is used of the two operators `□`: a family `𝒯 = 𝒮 + η²𝒩` with the inverse `𝒢`, uniformly bounded
symbols, `𝒮̂_0(k) ≥ a|k|²`, `𝒮̂_0(0) ≥ c₁(1-P)`, `𝒮̂_0(0)P = 0`, `𝒩̂_0 ≥ n₀`, and a family `ℳ` with `Pℳ̂_0(0)P = 0`, `P` a constant
orthogonal projection commuting with `ad_X`. Then (e.weighted) holds on the box (`WIn.low`), the orders of 11:392 follow, the
integrand of `[t²]Tr(𝒢ℳ)` is `O(⟨k⟩⁻⁵)`, and `|[t²]Tr(𝒢ℳ)| ≤ C/η` (`WIn.trace_bound`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 YMFlow.Lib.Torus MeasureTheory Matrix
open scoped ContDiff Matrix

variable {ι Λ : Type} [Fintype ι]

/-! ## Linear algebra -/

theorem qf_add_mat (M M' : Matrix ι ι ℂ) (v : ι → ℂ) : qf (M + M') v = qf M v + qf M' v := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_smul_mat (r : ℝ) (M : Matrix ι ι ℂ) (v : ι → ℂ) : qf ((r : ℂ) • M) v = r * qf M v := by
  simp [qf, smul_mulVec, dotProduct_smul]

/-- `|⟨v, Mv⟩| ≤ ‖M‖|v|²`. -/
theorem abs_qf_le (M : Matrix ι ι ℂ) (v : ι → ℂ) : |qf M v| ≤ YMFlow.Lib.Misc.mb M * nsq v := by
  have hv : ∀ i, ‖v i‖ ^ 2 ≤ nsq v := fun i => by
    rw [nsq_eq, ← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  have hvv : ∀ i j, ‖v i‖ * ‖v j‖ ≤ nsq v := fun i j => by nlinarith [hv i, hv j, sq_nonneg (‖v i‖ - ‖v j‖)]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, YMFlow.Lib.Misc.mb, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
  calc ‖v i‖ * (‖M i j‖ * ‖v j‖) = ‖M i j‖ * (‖v i‖ * ‖v j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hvv i j) (norm_nonneg _)

variable [DecidableEq ι]

/-- `|v|² = |Pv|² + |(1-P)v|²` for an orthogonal projection. -/
theorem nsq_split {P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) (v : ι → ℂ) :
    nsq v = nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v) := by
  have h : star (P *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = 0 := by
    rw [dot_mulVec_adj, conjTranspose_sub, conjTranspose_one, hPh, mulVec_mulVec, Matrix.sub_mul, hP,
      Matrix.one_mul, sub_self, zero_mulVec, star_zero, zero_dotProduct]
  have e : v = P *ᵥ v + (1 - P) *ᵥ v := by rw [← add_mulVec]; simp
  conv_lhs => rw [e, nsq_add, h]
  simp

omit [DecidableEq ι] in
/-- The two cases of 11:389: the weighted lower bound from the bounds for small and for all `r`. -/
theorem weighted_low_all {a c L M : ℝ} (ha : 0 < a) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (T : Matrix ι ι ℂ) (p q : ι → ℂ) (r : ℝ), 0 ≤ r → T.IsHermitian → (∀ v, 0 ≤ qf T v) →
      a * r ^ 2 * (nsq p + nsq q) ≤ qf T (p + q) → (c - L * r) * nsq q ≤ qf T q →
      qf T p ≤ M * r ^ 2 * nsq p → c' * (r ^ 2 * nsq p + nsq q) ≤ qf T (p + q) := by
  set L' := L + 1
  have hL' : 0 < L' := by positivity
  set r₀ := c / (2 * L')
  have hr₀ : 0 < r₀ := by positivity
  set c1 := a / (4 * (a + M)) * (c / 2)
  have hc1 : 0 < c1 := by positivity
  refine ⟨min (a / 2) (min c1 (a * r₀ ^ 2)), by positivity, fun T p q r hr hT h0 h1 h2 h3 => ?_⟩
  set m := min (a / 2) (min c1 (a * r₀ ^ 2))
  have m1 : m ≤ a / 2 := min_le_left _ _
  have m2 : m ≤ c1 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ a * r₀ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hp := nsq_nonneg p
  have hq := nsq_nonneg q
  have hrp : 0 ≤ r ^ 2 * nsq p := by positivity
  rcases le_total r r₀ with hr1 | hr1
  · have h := weighted_lower hT h0 ha hM p q h1 h2 h3
    have hl : c / 2 ≤ c - L * r := by
      have : L * r ≤ L' * r₀ := mul_le_mul (by simp [L']) hr1 hr hL'.le
      have e : L' * r₀ = c / 2 := by simp only [r₀]; field_simp
      linarith
    have h4 : c1 * nsq q ≤ a / (4 * (a + M)) * (c - L * r) * nsq q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hq
    nlinarith [mul_le_mul_of_nonneg_right m1 hrp, mul_le_mul_of_nonneg_right m2 hq]
  · have h5 : r₀ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₀.le hr1 2
    have h6 : a * r₀ ^ 2 * nsq q ≤ a * r ^ 2 * nsq q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 ha.le) hq
    nlinarith [mul_le_mul_of_nonneg_right m1 hrp, mul_le_mul_of_nonneg_right m3 hq]

theorem entry_of_nsq {M : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, nsq (M *ᵥ u) ≤ C ^ 2 * nsq u) (i j : ι) :
    ‖M i j‖ ≤ C := by
  have h1 := h (Pi.single j 1)
  have e : nsq (Pi.single j (1 : ℂ)) = 1 := by
    rw [nsq_eq, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]; simp
  rw [e, mul_one, nsq_eq] at h1
  have h2 := (Finset.single_le_sum (f := fun i => Complex.normSq ((M *ᵥ Pi.single j 1) i))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans h1
  simp only [mulVec_single_one, col_apply, Complex.normSq_eq_norm_sq] at h2
  exact le_of_sq_le_sq h2 hC

/-- The blocks of the inverse from (e.weighted): `‖ϖT⁻¹ϖ‖ ≤ c⁻¹`. -/
theorem block_inv_le {T Gm P : Matrix ι ι ℂ} (hP : P * P = P) (hPh : Pᴴ = P) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hT : ∀ v, c * (r ^ 2 * nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v)) ≤ qf T v) (hTG : T * Gm = 1) (s t : Bool) :
    YMFlow.Lib.Misc.mb (pj P s * Gm * pj P t) ≤ YMFlow.Lib.Misc.mb (pj P s) *
      (Fintype.card ι * (Fintype.card ι * c⁻¹)) * YMFlow.Lib.Misc.mb (pj P t) * r ^ (-(wz s) - wz t) := by
  set w : Matrix ι ι ℂ := ((r : ℝ) : ℂ) • P + (1 - P)
  have hwh : w.IsHermitian := by
    show wᴴ = w
    simp [w, hPh, conjTranspose_smul]
  have hw : ∀ v, nsq (w *ᵥ v) = r ^ 2 * nsq (P *ᵥ v) + nsq ((1 - P) *ᵥ v) := fun v => by
    rw [nsq_split hP hPh (w *ᵥ v), mulVec_mulVec, mulVec_mulVec]
    have e1 : P * w = ((r : ℝ) : ℂ) • P := by simp [w, Matrix.mul_add, hP, Matrix.mul_sub]
    have e2 : (1 - P) * w = 1 - P := by simp [w, Matrix.mul_add, hP, Matrix.mul_sub, Matrix.sub_mul]
    rw [e1, e2, smul_mulVec, nsq_smul]
  have hM : ∀ u, nsq ((w * Gm * w) *ᵥ u) ≤ c⁻¹ ^ 2 * nsq u := fun u => by
    have h := inv_weighted hwh hc (fun x => by rw [hw]; exact hT x) (Gm *ᵥ (w *ᵥ u)) u
      (by rw [mulVec_mulVec, hTG, one_mulVec])
    rw [← mulVec_mulVec, ← mulVec_mulVec, inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact h
  have hs1 : ∀ s, pj P s * w = ((r : ℝ) : ℂ) ^ (wz s) • pj P s := fun s => by
    cases s <;> simp [pj, wz, w, Matrix.mul_add, hP, Matrix.mul_sub, Matrix.sub_mul]
  have hs2 : ∀ s, w * pj P s = ((r : ℝ) : ℂ) ^ (wz s) • pj P s := fun s => by
    cases s <;> simp [pj, wz, w, Matrix.add_mul, hP, Matrix.mul_sub, Matrix.sub_mul]
  have hrc : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : pj P s * Gm * pj P t = ((r : ℝ) : ℂ) ^ (-(wz s) - wz t) • (pj P s * (w * Gm * w) * pj P t) := by
    have : pj P s * (w * Gm * w) * pj P t = (pj P s * w) * Gm * (w * pj P t) := by simp only [Matrix.mul_assoc]
    rw [this, hs1, hs2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← zpow_add₀ hrc,
      ← zpow_add₀ hrc, show -(wz s) - wz t + wz s + wz t = 0 by ring, zpow_zero, one_smul]
  rw [e, mN_smul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hr _).le
  refine (mN_mul _ _).trans (mul_le_mul_of_nonneg_right ((mN_mul _ _).trans ?_) (YMFlow.Lib.Misc.mb_nonneg _))
  exact mul_le_mul_of_nonneg_left (mN_le_of_entry _ fun i j => entry_of_nsq (inv_pos.2 hc).le hM i j)
    (YMFlow.Lib.Misc.mb_nonneg _)

/-! ## A nonnegative symbol with a zero -/

/-- `P∂_jS(0)P = 0` for a nonnegative smooth `S` with `S(0)P = 0` (11:389). -/
theorem deriv_zero_of_nonneg {S : MF ι ι} (hs : Sm S) (hh : ∀ k, (S k).IsHermitian) (h0 : ∀ k v, 0 ≤ qf (S k) v)
    {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hz : S 0 * P = 0) (j : Dir) : P * momDeriv S j 0 * P = 0 := by
  have hW : ∀ w ∈ LinearMap.range (mulVecLin P), star w ⬝ᵥ (momDeriv S j 0 *ᵥ w) = 0 := by
    rintro w ⟨u, rfl⟩
    set v := mulVecLin P u
    have hv : S 0 *ᵥ v = 0 := by simp only [v, mulVecLin_apply, mulVec_mulVec, hz, zero_mulVec]
    set e : Dir → ℝ := Pi.single j 1
    set φ : ℝ → ℂ := fun s => star v ⬝ᵥ (S (0 + s • e) *ᵥ v)
    have hφ : HasDerivAt φ (star v ⬝ᵥ (momDeriv S j 0 *ᵥ v)) 0 := by
      simp only [φ, dotProduct, mulVec]
      exact HasDerivAt.fun_sum fun a _ => (HasDerivAt.fun_sum fun b _ =>
        (hs.hd j 0 a b).mul_const (v b)).const_mul _
    have hre : ∀ s, φ s = ((qf (S (0 + s • e)) v : ℝ) : ℂ) := fun s => by
      have := herm_swap (hh (0 + s • e)) v v
      rw [Complex.star_def, eq_comm, Complex.conj_eq_iff_real] at this
      obtain ⟨r, hr⟩ := this
      simp only [φ, qf, hr, Complex.ofReal_re]
    have hφr : HasDerivAt (fun s : ℝ => qf (S (0 + s • e)) v) (star v ⬝ᵥ (momDeriv S j 0 *ᵥ v)).re 0 := by
      have := (Complex.reCLM.hasFDerivAt (x := φ 0)).comp_hasDerivAt (0 : ℝ) hφ
      exact this
    have hmin : IsLocalMin (fun s : ℝ => qf (S (0 + s • e)) v) 0 :=
      Filter.Eventually.of_forall fun s => by
        have : qf (S (0 + (0 : ℝ) • e)) v = 0 := by simp [qf, hv]
        exact this.le.trans (h0 _ _)
    have r0 := hmin.hasDerivAt_eq_zero hφr
    have hcast : HasDerivAt φ (((star v ⬝ᵥ (momDeriv S j 0 *ᵥ v)).re : ℝ) : ℂ) 0 := by
      rw [show φ = fun s => ((qf (S (0 + s • e)) v : ℝ) : ℂ) from funext hre]
      exact hφr.ofReal_comp
    rw [hφ.unique hcast, r0, Complex.ofReal_zero]
  ext a b
  have h := polar_zero _ _ hW (LinearMap.mem_range_self _ (Pi.single a 1)) (LinearMap.mem_range_self _ (Pi.single b 1))
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, star_mulVec, hPh, ← dotProduct_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc] at h
  simpa using h

end YMFlow.M2.Proofs.BlockSymbols
