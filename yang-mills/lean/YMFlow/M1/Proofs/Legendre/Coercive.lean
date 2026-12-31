module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Resolvent.Resolvent02

@[expose] public section

noncomputable section

open Matrix Filter Topology
open scoped ComplexConjugate

namespace YMFlow.M1.Legendre

open YMFlow

/-- The quadratic form of the symbol of the curl: `∑_{i<j} |h_i v_j - h_j v_i|²`. -/
def qform (k : Dir → ℝ) (v : Dir → ℂ) : ℝ :=
  ∑ ij : {ij : Dir × Dir // ij.1 < ij.2}, ‖hvec k ij.1.1 * v ij.1.2 - hvec k ij.1.2 * v ij.1.1‖ ^ 2

theorem lagrange4 (h v : Dir → ℂ) :
    ∑ ij : {ij : Dir × Dir // ij.1 < ij.2}, ‖h ij.1.1 * v ij.1.2 - h ij.1.2 * v ij.1.1‖ ^ 2 =
      (∑ i, Complex.normSq (h i)) * (star v ⬝ᵥ v).re - ‖star h ⬝ᵥ v‖ ^ 2 := by
  have e : ∑ ij : {ij : Dir × Dir // ij.1 < ij.2}, ‖h ij.1.1 * v ij.1.2 - h ij.1.2 * v ij.1.1‖ ^ 2 =
      ∑ ij ∈ (Finset.univ : Finset (Dir × Dir)).filter (fun ij => ij.1 < ij.2),
        ‖h ij.1 * v ij.2 - h ij.2 * v ij.1‖ ^ 2 :=
    (Finset.sum_subtype ((Finset.univ : Finset (Dir × Dir)).filter fun ij => ij.1 < ij.2)
      (by simp) (fun ij => ‖h ij.1 * v ij.2 - h ij.2 * v ij.1‖ ^ 2)).symm
  rw [e, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Complex.sq_norm]
  simp only [Fin.sum_univ_four, dotProduct, Pi.star_apply]
  simp [Fin.lt_def, Complex.normSq_apply]
  ring

theorem qform_eq (k : Dir → ℝ) (v : Dir → ℂ) :
    qform k v = hsq k * (star v ⬝ᵥ v).re - ‖star (hvec k) ⬝ᵥ v‖ ^ 2 :=
  lagrange4 (hvec k) v

/-! ## Test fields `v e^{ik·x} 1_{[0,n)⁴}` -/

/-- The plane wave field `e ↦ v_{e.2} e^{ik·e.1}`. -/
def wfun (k : Dir → ℝ) (v : Dir → ℂ) (e : Link ℤ) : ℂ := v e.2 * ewave k e.1

/-- Its real part cut off to `[0,n)⁴`. -/
def aRe (k : Dir → ℝ) (v : Dir → ℂ) (n : ℕ) : Link ℤ →₀ ℝ :=
  Lib.Torus.trunc (Lib.Misc.boxN n ×ˢ Finset.univ) fun e => (wfun k v e).re

/-- Its imaginary part cut off to `[0,n)⁴`. -/
def aIm (k : Dir → ℝ) (v : Dir → ℂ) (n : ℕ) : Link ℤ →₀ ℝ :=
  Lib.Torus.trunc (Lib.Misc.boxN n ×ˢ Finset.univ) fun e => (wfun k v e).im

theorem curl_wfun (k : Dir → ℝ) (v : Dir → ℂ) (p : Plaq ℤ) :
    curl (wfun k v) p = ewave k p.1 *
      (hvec k p.2.1.1 * v p.2.1.2 - hvec k p.2.1.2 * v p.2.1.1) := by
  simp only [curl, wfun, ewave_add, Lib.Torus.ewave_unit_Legendre]
  ring

theorem curl_aRe_add (k : Dir → ℝ) (v : Dir → ℂ) (m : ℕ) (p : Plaq ℤ) (hp : p.1 ∈ Lib.Misc.boxN m) :
    curl (⇑(aRe k v (m + 1))) p ^ 2 + curl (⇑(aIm k v (m + 1))) p ^ 2 =
      ‖hvec k p.2.1.1 * v p.2.1.2 - hvec k p.2.1.2 * v p.2.1.1‖ ^ 2 := by
  have hb : ∀ a, 0 ≤ p.1 a ∧ p.1 a < m := Lib.Misc.mem_boxN.1 hp
  have hu : ∀ i a, (unit i : Pt ℤ) a = 0 ∨ (unit i : Pt ℤ) a = 1 := by
    intro i a
    by_cases h : a = i <;> simp [unit, h]
  have hmem : ∀ i, p.1 + unit i ∈ Lib.Misc.boxN (m + 1) := fun i => by
    rw [Lib.Misc.mem_boxN]
    intro a
    have := hb a
    rcases hu i a with h | h <;> simp only [Pi.add_apply, h] <;> push_cast <;> omega
  have hmem0 : p.1 ∈ Lib.Misc.boxN (m + 1) := by
    rw [Lib.Misc.mem_boxN]
    intro a
    have := hb a
    push_cast
    omega
  have hre : curl (⇑(aRe k v (m + 1))) p = (curl (wfun k v) p).re := by
    simp only [curl, aRe, Lib.Torus.trunc_apply, Finset.mem_product, Finset.mem_univ, and_true, hmem,
      hmem0, if_true, Complex.sub_re, Complex.add_re]
  have him : curl (⇑(aIm k v (m + 1))) p = (curl (wfun k v) p).im := by
    simp only [curl, aIm, Lib.Torus.trunc_apply, Finset.mem_product, Finset.mem_univ, and_true, hmem,
      hmem0, if_true, Complex.sub_im, Complex.add_im]
  have hz : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hre, him, hz, curl_wfun, norm_mul, norm_ewave, one_mul]

/-- The interior plaquettes: `m⁴ ∑_{i<j}|h_i v_j - h_j v_i|²` is below the curls. -/
theorem curl_ge (k : Dir → ℝ) (v : Dir → ℂ) (m : ℕ) :
    (m : ℝ) ^ 4 * qform k v ≤ curlSq (aRe k v (m + 1)) + curlSq (aIm k v (m + 1)) := by
  have h1 := Lib.Resolvent.sum_curl_le_curlSq (aRe k v (m + 1)) ((Lib.Misc.boxN m) ×ˢ Finset.univ)
  have h2 := Lib.Resolvent.sum_curl_le_curlSq (aIm k v (m + 1)) ((Lib.Misc.boxN m) ×ˢ Finset.univ)
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun p hp => curl_aRe_add k v m p (Finset.mem_product.1 hp).1)]
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Lib.Graphs.card_boxN, nsmul_eq_mul, qform]
  push_cast
  rfl

theorem quad_eq_sum (K : Kern) (A : Link ℤ →₀ ℝ) (S : Finset (Link ℤ)) (hA : ∀ e ∉ S, A e = 0) :
    K.quad A = ∑ e ∈ S, ∑ e' ∈ S, A e * K e e' * A e' := by
  have hsub : A.support ⊆ S := fun e he => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 he) (hA e h)
  unfold Kern.quad
  rw [Finset.sum_subset hsub (fun e _ he => by
    simp [Finsupp.notMem_support_iff.1 he])]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Finset.sum_subset hsub (fun e' _ he' => by simp [Finsupp.notMem_support_iff.1 he'])

/-- The summand: `conj(v_i) v_{i'} K((0,i),(z,i')) e^{ik·z}`. -/
def Fz (K : Kern) (k : Dir → ℝ) (v : Dir → ℂ) (i i' : Dir) (z : Pt ℤ) : ℂ :=
  conj (v i) * v i' * ((K (0, i) (z, i') : ℂ) * ewave k z)

theorem Fz_eq (K : Kern) (hT : K.TransInv) (k : Dir → ℝ) (v : Dir → ℂ) (i i' : Dir)
    (x x' : Pt ℤ) :
    Fz K k v i i' (x' - x) =
      conj (wfun k v (x, i)) * (K (x, i) (x', i') : ℂ) * wfun k v (x', i') := by
  have h1 : K (x, i) (x', i') = K (0, i) (x' - x, i') := by
    have := hT (-x) (x, i) (x', i')
    simpa [sub_eq_add_neg] using this.symm
  unfold Fz wfun
  rw [h1, sub_eq_add_neg, ewave_add, ← Lib.Torus.conj_ewave]
  simp only [map_mul]
  ring

theorem quad_aRe_add (K : Kern) (hT : K.TransInv) (k : Dir → ℝ) (v : Dir → ℂ) (n : ℕ) :
    K.quad (aRe k v n) + K.quad (aIm k v n) =
      (∑ i, ∑ i', ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, Fz K k v i i' (x' - x)).re := by
  have hS : ∀ (c : Link ℤ → ℝ), ∀ e ∉ (Lib.Misc.boxN n ×ˢ (Finset.univ : Finset Dir)),
      Lib.Torus.trunc (Lib.Misc.boxN n ×ˢ (Finset.univ : Finset Dir)) c e = 0 := fun c e he => by simp [he]
  have hR : ∑ i, ∑ i', ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, Fz K k v i i' (x' - x) =
      ∑ e ∈ Lib.Misc.boxN n ×ˢ (Finset.univ : Finset Dir), ∑ e' ∈ Lib.Misc.boxN n ×ˢ (Finset.univ : Finset Dir),
        conj (wfun k v e) * (K e e' : ℂ) * wfun k v e' := by
    simp only [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Lib.Misc.boxN n) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun x' _ => Fz_eq K hT k v i i' x x'
  rw [hR]
  unfold aRe aIm
  rw [quad_eq_sum K _ _ (hS _), quad_eq_sum K _ _ (hS _), ← Finset.sum_add_distrib,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun e' he' => ?_
  simp only [Lib.Torus.trunc_apply, he, he', if_true, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem form_symbol (K : Kern) (k : Dir → ℝ) (v : Dir → ℂ) :
    star v ⬝ᵥ (K.symbolK k *ᵥ v) = ∑ i, ∑ i', ∑' z, Fz K k v i i' z := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Lib.Torus.symbolK_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  unfold Fz
  ring

theorem summable_Fz {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (k : Dir → ℝ) (v : Dir → ℂ) (i i' : Dir) :
    Summable fun z => ‖Fz K k v i i' z‖ := by
  refine ((Lib.Torus.symb_summable hK i i').mul_left (‖v i‖ * ‖v i'‖)).congr fun z => ?_
  unfold Fz
  rw [norm_mul, norm_mul, norm_mul, norm_ewave, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj]
  ring

/-- Coercivity of the symbol: `Re v* K̂(k) v ≥ η ∑_{i<j}|h_i v_j - h_j v_i|²`. -/
theorem coercive {η : ℝ} (hη : 0 ≤ η) {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (hT : K.TransInv)
    (hC : ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A) (k : Dir → ℝ) (v : Dir → ℂ) :
    η * qform k v ≤ (star v ⬝ᵥ (K.symbolK k *ᵥ v)).re := by
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) ^ 4)⁻¹ *
      (K.quad (aRe k v n) + K.quad (aIm k v n)))) atTop
      (𝓝 (star v ⬝ᵥ (K.symbolK k *ᵥ v)).re) := by
    rw [form_symbol]
    have h1 : Tendsto (fun n : ℕ => ((n : ℂ) ^ 4)⁻¹ *
        ∑ i, ∑ i', ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, Fz K k v i i' (x' - x)) atTop
        (𝓝 (∑ i, ∑ i', ∑' z, Fz K k v i i' z)) := by
      have e : (fun n : ℕ => ((n : ℂ) ^ 4)⁻¹ *
          ∑ i, ∑ i', ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, Fz K k v i i' (x' - x)) = fun n : ℕ =>
          ∑ i, ∑ i', ((n : ℂ) ^ 4)⁻¹ * ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, Fz K k v i i' (x' - x) := by
        funext n
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [e]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ =>
        Lib.Misc.tendsto_box_sum _ (summable_Fz hK k v i i')
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, quad_aRe_add K hT]
    have : ((n : ℂ) ^ 4)⁻¹ = (((n : ℝ) ^ 4)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hlow : Tendsto (fun m : ℕ => η * qform k v * ((m : ℝ) / ((m : ℝ) + 1)) ^ 4) atTop
      (𝓝 (η * qform k v * 1 ^ 4)) :=
    ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 4).const_mul _
  rw [one_pow, mul_one] at hlow
  refine le_of_tendsto_of_tendsto hlow ((tendsto_add_atTop_iff_nat 1).2 hlim) ?_
  refine Eventually.of_forall fun m => ?_
  have h1 := hC (aRe k v (m + 1))
  have h2 := hC (aIm k v (m + 1))
  have h3 := curl_ge k v m
  have hpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by positivity
  beta_reduce
  rw [div_pow]
  push_cast
  have hpos' : (0 : ℝ) < (((m : ℝ) + 1) ^ 4)⁻¹ := by positivity
  have key : η * qform k v * (m : ℝ) ^ 4 ≤ K.quad (aRe k v (m + 1)) + K.quad (aIm k v (m + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hη]
  calc η * qform k v * ((m : ℝ) ^ 4 * (((m : ℝ) + 1) ^ 4)⁻¹)
      = (((m : ℝ) + 1) ^ 4)⁻¹ * (η * qform k v * (m : ℝ) ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hpos'.le

end YMFlow.M1.Legendre
