module

public import YMFlow.M1.Proofs.Stability.Symb
public import YMFlow.M1.Proofs.Stability.Resolv
public import YMFlow.M1.Proofs.Stability.Conj
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Torus.Torus01

/-!
# Stability: consequences of Statement 4.4 for a kernel of the class
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem legendre_at (hL : Legendre.Stmt) {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η)
    (hν : 0 ≤ ν) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    TI (K.symbolK k) (K.transInv k) (hvec k) ∧ 0 ≤ K.transInv k ∧
      K.transInv k ≤ ((η⁻¹ * (hsq k)⁻¹ : ℝ) : ℂ) • piK k := by
  obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := (hL η hη K (cls_hyp h hη hν)).1 k hk hk0
  exact ⟨⟨hk1, hk2, hk3, hk4⟩, hk5, hk6⟩

theorem symbolK_psd (hL : Legendre.Stmt) {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η)
    (hν : 0 ≤ ν) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    (K.symbolK k).PosSemidef := by
  obtain ⟨t, h0, -⟩ := legendre_at hL h hη hν hk hk0
  have hC := Matrix.nonneg_iff_posSemidef.1 h0
  have := hC.conjTranspose_mul_mul_same (K.symbolK k)
  rw [symbolK_hermitian h.isSymm h.transInv, Matrix.mul_assoc, t.CK, t.K_pi] at this
  exact this

theorem symbolK_zero (hL : Legendre.Stmt) {η ν : ℝ} {K : Kern} (h : InClass η ν K) (hη : 0 < η)
    (hν : 0 ≤ ν) : K.symbolK 0 = 0 := by
  ext i a
  set g : ℝ → ℂ := fun t => K.symbolK (Pi.single a t) i a with hg
  have hcont : Continuous g := by
    have := symbolK_continuous h hη hν i a
    exact this.comp (continuous_pi fun b => by
      by_cases hb : b = a
      · subst hb; simp only [Pi.single_eq_same]; exact continuous_id
      · simp only [Pi.single_eq_of_ne hb]; exact continuous_const)
  have hz : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi, g t = 0 := by
    intro t ht
    have hk : (Pi.single a t : Dir → ℝ) ∈ kbox := by
      rw [Lib.Misc.mem_kbox_iff]
      intro b
      by_cases hb : b = a
      · subst hb; simp; constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
      · simp [hb, Real.pi_pos.le]
    have hk0 : (Pi.single a t : Dir → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 a
      simp at this
      linarith [ht.1]
    obtain ⟨tt, -, -⟩ := legendre_at hL h hη hν hk hk0
    have h1 := congrFun tt.Kh i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single a] at h1
    · have hne : hvec (Pi.single a t : Dir → ℝ) a ≠ 0 := by
        simp only [hvec, Pi.single_eq_same]
        intro h2
        have h3 : Complex.exp (Complex.I * (t : ℂ)) = 1 := sub_eq_zero.1 h2
        rw [Complex.exp_eq_one_iff] at h3
        obtain ⟨n, hn⟩ := h3
        have h4 : (t : ℂ) = (2 * Real.pi * n : ℝ) := by
          have : Complex.I * (t : ℂ) = Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) := by
            rw [hn]; push_cast; ring
          exact mul_left_cancel₀ Complex.I_ne_zero this
        have h5 : t = 2 * Real.pi * n := by exact_mod_cast h4
        have hpi := Real.pi_pos
        have : (0 : ℝ) < n := by
          by_contra hn0
          push Not at hn0
          nlinarith [ht.1]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by exact_mod_cast this)
        nlinarith [ht.2]
      exact (mul_eq_zero.1 h1).resolve_right hne
    · intro b _ hb
      have : hvec (Pi.single a t : Dir → ℝ) b = 0 := by simp [hvec, hb]
      rw [this, mul_zero]
    · simp
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => 0 :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT Real.pi_pos) hz
  have hlim2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' hev.symm
  have := tendsto_nhds_unique hlim hlim2
  simpa [hg] using this

theorem zn_sq_le {ν : ℝ} (hν : 0 < ν) (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * (ν ^ 2)⁻¹ * Real.exp (ν * n) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := ν * n) (by positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h2 : (ν * n) ^ 2 / 2 ≤ Real.exp (ν * n) := by nlinarith
  have h3 : (n : ℝ) ^ 2 = (ν ^ 2)⁻¹ * (ν * n) ^ 2 := by field_simp
  rw [h3]
  nlinarith [inv_pos.2 (pow_pos hν 2)]

theorem kdot_sq_le (k : Dir → ℝ) (z : Pt ℤ) : kdot k z ^ 2 ≤ kEuc k ^ 2 * (4 * (zn z : ℝ) ^ 2) := by
  have h1 : kdot k z ^ 2 ≤ (∑ a, k a ^ 2) * ∑ a, (z a : ℝ) ^ 2 := by
    unfold kdot
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : ∑ a, (z a : ℝ) ^ 2 ≤ 4 * (zn z : ℝ) ^ 2 := by
    calc ∑ a, (z a : ℝ) ^ 2 ≤ ∑ _a : Dir, (zn z : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_zn z a) 2
      _ = 4 * (zn z : ℝ) ^ 2 := by simp
  have h3 : kEuc k ^ 2 = ∑ a, k a ^ 2 := by
    unfold kEuc
    rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  rw [h3]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun a _ => sq_nonneg _))

theorem symbolK_diag_bound (hL : Legendre.Stmt) {η ν : ℝ} {K : Kern} (h : InClass η ν K)
    (hη : 0 < η) (hν : 0 < ν) (k : Dir → ℝ) (i : Dir) :
    ‖K.symbolK k i i‖ ≤ 4 * η⁻¹ * (ν ^ 2)⁻¹ * kEuc k ^ 2 := by
  set a : Pt ℤ → ℝ := fun z => K (0, i) (z, i) with ha
  have hsum := summable_row_z h hη i i
  have hsum2 : Summable fun z : Pt ℤ => |a z| * (zn z : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
      (hsum.1.mul_left (2 * (ν ^ 2)⁻¹))
    have := zn_sq_le hν (zn z)
    calc |a z| * (zn z : ℝ) ^ 2 ≤ |a z| * (2 * (ν ^ 2)⁻¹ * Real.exp (ν * (zn z : ℝ))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have hs1 : Summable a := by
    have := (summable_row_abs h hη hν.le i i).1
    exact this.of_abs
  have h0 : ∑' z, a z = 0 := by
    have := congrFun (congrFun (symbolK_zero hL h hη hν.le) i) i
    rw [Lib.Torus.symbolK_apply] at this
    have e : ∀ z : Pt ℤ, ((K (0, i) (z, i) : ℝ) : ℂ) * ewave 0 z = ((K (0, i) (z, i) : ℝ) : ℂ) := by
      intro z; simp [ewave, kdot]
    simp only [e, Matrix.zero_apply] at this
    have h3 : ((∑' z, a z : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_tsum]; exact this
    exact_mod_cast h3
  have hreal : (K.symbolK k i i).im = 0 := by
    have := congrFun (congrFun (symbolK_hermitian h.isSymm h.transInv k) i) i
    have h3 : (starRingEnd ℂ) (K.symbolK k i i) = K.symbolK k i i := by
      simpa [Matrix.conjTranspose_apply] using this
    exact Complex.conj_eq_iff_im.1 h3
  have habs : Summable fun z : Pt ℤ => |a z| := (summable_row_abs h hη hν.le i i).1
  have hf : Summable fun z : Pt ℤ => (a z : ℂ) * ewave k z :=
    Summable.of_norm_bounded habs (fun z => by
      rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have hcos : Summable fun z : Pt ℤ => a z * Real.cos (kdot k z) :=
    Summable.of_norm_bounded habs (fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hre : (K.symbolK k i i).re = ∑' z, (a z * Real.cos (kdot k z) - a z) := by
    rw [Lib.Torus.symbolK_apply, Complex.re_tsum hf, Summable.tsum_sub hcos hs1, h0, sub_zero]
    refine tsum_congr fun z => ?_
    simp [ewave, Complex.exp_ofReal_mul_I_re]
  have hb : ∀ z : Pt ℤ, ‖a z * Real.cos (kdot k z) - a z‖ ≤
      2 * kEuc k ^ 2 * (|a z| * (zn z : ℝ) ^ 2) := by
    intro z
    have h1 := Real.one_sub_sq_div_two_le_cos (x := kdot k z)
    have h2 := Real.cos_le_one (kdot k z)
    have h3 := kdot_sq_le k z
    have : a z * Real.cos (kdot k z) - a z = -(a z * (1 - Real.cos (kdot k z))) := by ring
    rw [this, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos (kdot k z))]
    have : 1 - Real.cos (kdot k z) ≤ 2 * kEuc k ^ 2 * (zn z : ℝ) ^ 2 := by nlinarith
    calc |a z| * (1 - Real.cos (kdot k z)) ≤ |a z| * (2 * kEuc k ^ 2 * (zn z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have hg := (hsum2.mul_left (2 * kEuc k ^ 2)).hasSum
  have hbound := tsum_of_norm_bounded hg hb
  have hS : ∑' z : Pt ℤ, |a z| * (zn z : ℝ) ^ 2 ≤ 2 * (ν ^ 2)⁻¹ * η⁻¹ := by
    refine le_trans (hsum2.tsum_le_tsum (g := fun z => 2 * (ν ^ 2)⁻¹ * (|a z| * Real.exp (ν * (zn z : ℝ))))
      (fun z => ?_) (hsum.1.mul_left _)) ?_
    · have := zn_sq_le hν (zn z)
      calc |a z| * (zn z : ℝ) ^ 2 ≤ |a z| * (2 * (ν ^ 2)⁻¹ * Real.exp (ν * (zn z : ℝ))) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hsum.2 (by positivity)
  have hnorm : ‖K.symbolK k i i‖ = |(K.symbolK k i i).re| := (Complex.abs_re_eq_norm.2 hreal).symm
  rw [hnorm, hre, ← Real.norm_eq_abs]
  refine hbound.trans ?_
  rw [tsum_mul_left]
  nlinarith [sq_nonneg (kEuc k)]

theorem symbolK_mnorm_le (hL : Legendre.Stmt) {η ν : ℝ} {K : Kern} (h : InClass η ν K)
    (hη : 0 < η) (hν : 0 < ν) {k : Dir → ℝ} (hk : k ∈ kbox) :
    mnorm (K.symbolK k) ≤ 4 * η⁻¹ * (ν ^ 2)⁻¹ * kEuc k ^ 2 := by
  have hB : 0 ≤ 4 * η⁻¹ * (ν ^ 2)⁻¹ * kEuc k ^ 2 := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    rw [symbolK_zero hL h hη hν.le, mnorm_zero', Lib.Misc.kEuc_zero]
    simp
  · have hP := symbolK_psd hL h hη hν.le hk hk0
    refine Lib.Misc.mnorm_le hB fun i j => ?_
    refine (psd_entry_le hP i j).trans ?_
    have h1 := symbolK_diag_bound hL h hη hν k i
    have h2 := symbolK_diag_bound hL h hη hν k j
    have h3 : (K.symbolK k i i).re ≤ ‖K.symbolK k i i‖ := Complex.re_le_norm _
    have h4 : (K.symbolK k j j).re ≤ ‖K.symbolK k j j‖ := Complex.re_le_norm _
    linarith

theorem hsq_ge (hLap : Facts.LaplacianStmt) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    4 / Real.pi ^ 2 * kEuc k ^ 2 ≤ hsq k ∧ 0 < hsq k := by
  obtain ⟨hpos, heq⟩ := hLap.2.2.2 k hk hk0
  refine ⟨?_, hpos⟩
  rw [heq]
  have h3 : kEuc k ^ 2 = ∑ a, k a ^ 2 := by
    unfold kEuc
    rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hka := (Lib.Misc.mem_kbox_iff k).1 hk a
  have hpi := Real.pi_pos
  have key : k a ^ 2 / Real.pi ^ 2 ≤ Real.sin (k a / 2) ^ 2 := by
    rcases le_total 0 (k a) with hp | hn
    · have := Real.mul_le_sin (x := k a / 2) (by linarith) (by linarith [hka.2])
      have h0 : 0 ≤ 2 / Real.pi * (k a / 2) := by positivity
      have e : 2 / Real.pi * (k a / 2) = k a / Real.pi := by field_simp
      rw [e] at this h0
      calc k a ^ 2 / Real.pi ^ 2 = (k a / Real.pi) ^ 2 := by rw [div_pow]
        _ ≤ _ := pow_le_pow_left₀ h0 this 2
    · have := Real.mul_le_sin (x := -k a / 2) (by linarith) (by linarith [hka.1])
      have h0 : 0 ≤ 2 / Real.pi * (-k a / 2) := by
        have : 0 ≤ -k a / 2 := by linarith
        positivity
      have e : 2 / Real.pi * (-k a / 2) = -k a / Real.pi := by field_simp
      rw [e] at this h0
      have e2 : Real.sin (-k a / 2) = -Real.sin (k a / 2) := by rw [← Real.sin_neg]; ring_nf
      rw [e2] at this
      calc k a ^ 2 / Real.pi ^ 2 = (-k a / Real.pi) ^ 2 := by rw [div_pow, neg_sq]
        _ ≤ (-Real.sin (k a / 2)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := neg_sq _
  calc 4 / Real.pi ^ 2 * k a ^ 2 = 4 * (k a ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ 4 * Real.sin (k a / 2) ^ 2 := by linarith

theorem transInv_mnorm_le (hL : Legendre.Stmt) (hLap : Facts.LaplacianStmt) {η ν : ℝ} {K : Kern}
    (h : InClass η ν K) (hη : 0 < η) (hν : 0 < ν) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    mnorm (K.transInv k) * kEuc k ^ 2 ≤ η⁻¹ * (Real.pi ^ 2 / 4) := by
  obtain ⟨t, h0, hle⟩ := legendre_at hL h hη hν.le hk hk0
  obtain ⟨hg, hpos⟩ := hsq_ge hLap hk hk0
  have hc : 0 ≤ η⁻¹ * (hsq k)⁻¹ := by positivity
  have hm := mnorm_le_of_le_pi hc (hvec k) h0 hle
  have hkp := Lib.Misc.kEuc_pos hk0
  have hpi := Real.pi_pos
  calc mnorm (K.transInv k) * kEuc k ^ 2 ≤ η⁻¹ * (hsq k)⁻¹ * kEuc k ^ 2 :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ η⁻¹ * (Real.pi ^ 2 / 4) := by
        have : (hsq k)⁻¹ * kEuc k ^ 2 ≤ Real.pi ^ 2 / 4 := by
          rw [inv_mul_le_iff₀ hpos]
          have : Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2 * kEuc k ^ 2) = kEuc k ^ 2 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 4)]
        calc η⁻¹ * (hsq k)⁻¹ * kEuc k ^ 2 = η⁻¹ * ((hsq k)⁻¹ * kEuc k ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

end YMFlow.M1.Stability
