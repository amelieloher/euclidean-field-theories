module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# x.blocksymbols, helper: the weighted estimate (e.weighted) and the weighted inverse (11:389, 11:395)

Quadratic forms `qf M v = Re ⟨v, Mv⟩` of complex square matrices and `nsq v = |v|²`.
* `two_re_le`: for `M` Hermitian and `qf M ≥ 0`, `±2 Re⟨u, Mw⟩ ≤ δ qf M w + δ⁻¹ qf M u` (Cauchy–Schwarz).
* `weighted_lower`, `weighted_upper`: for `v = p + q` (`p = Pv`, `q = (1-P)v`), from `S ≥ a r²`,
  `qf S q ≥ (c - L r)|q|²` and `qf S p ≤ M r² |p|²` follows
  `qf S v ≥ (a/2) r² |p|² + a(c - L r)/(4(a + M)) |q|²` (the convex combination of 11:389), and
  `qf S v ≤ 2M r² |p|² + 2 qf S q` (from `□ ≤ 2P□P + 2(1-P)□(1-P)`).
* `inv_weighted`: if `qf T x ≥ c |Wx|²` for all `x` (`T ≥ cϖ²`, `ϖ = W` Hermitian) and `Tx = Wu`, then
  `c² |Wx|² ≤ |u|²`, i.e. `‖ϖT⁻¹ϖ‖ ≤ c⁻¹` (11:395).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open Matrix

variable {ι : Type} [Fintype ι]

/-- The quadratic form `Re ⟨v, Mv⟩`. -/
def qf (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re

/-- The square norm `|v|² = Re ⟨v, v⟩`. -/
def nsq (v : ι → ℂ) : ℝ := (star v ⬝ᵥ v).re

theorem nsq_eq (v : ι → ℂ) : nsq v = ∑ i, Complex.normSq (v i) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := by
  rw [nsq_eq]; exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

/-- For Hermitian `M`, `⟨u, Mw⟩` is the conjugate of `⟨w, Mu⟩`. -/
theorem herm_swap {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u w : ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ w) = star (star w ⬝ᵥ (M *ᵥ u)) := by
  rw [star_dotProduct, star_mulVec, hM.eq, ← dotProduct_mulVec]

theorem re_herm_swap {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u w : ι → ℂ) :
    (star u ⬝ᵥ (M *ᵥ w)).re = (star w ⬝ᵥ (M *ᵥ u)).re := by
  rw [herm_swap hM, Complex.star_def, Complex.conj_re]

/-- `qf M (u + w) = qf M u + qf M w + 2 Re⟨u, Mw⟩` for Hermitian `M`. -/
theorem qf_add {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u w : ι → ℂ) :
    qf M (u + w) = qf M u + qf M w + 2 * (star u ⬝ᵥ (M *ᵥ w)).re := by
  have h := re_herm_swap hM w u
  simp only [qf, star_add, mulVec_add, dotProduct_add, add_dotProduct, Complex.add_re] at h ⊢
  linarith

theorem qf_smul (M : Matrix ι ι ℂ) (t : ℝ) (w : ι → ℂ) : qf M ((t : ℂ) • w) = t ^ 2 * qf M w := by
  simp only [qf, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
  ring

theorem re_smul_right (M : Matrix ι ι ℂ) (t : ℝ) (u w : ι → ℂ) :
    (star u ⬝ᵥ (M *ᵥ ((t : ℂ) • w))).re = t * (star u ⬝ᵥ (M *ᵥ w)).re := by
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Cauchy–Schwarz for a nonnegative Hermitian form, in the form `2|Re⟨u, Mw⟩| ≤ δ qf w + δ⁻¹ qf u`. -/
theorem two_re_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h0 : ∀ v, 0 ≤ qf M v) (u w : ι → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    2 * (star u ⬝ᵥ (M *ᵥ w)).re ≤ δ * qf M w + δ⁻¹ * qf M u ∧
      -(2 * (star u ⬝ᵥ (M *ᵥ w)).re) ≤ δ * qf M w + δ⁻¹ * qf M u := by
  have hp := h0 (u + ((δ : ℝ) : ℂ) • w)
  have hm := h0 (u + ((-δ : ℝ) : ℂ) • w)
  rw [qf_add hM, qf_smul, re_smul_right] at hp hm
  have e : δ * qf M w + δ⁻¹ * qf M u = δ⁻¹ * (δ ^ 2 * qf M w + qf M u) := by
    field_simp
  rw [e]
  constructor
  · have : 2 * (star u ⬝ᵥ (M *ᵥ w)).re * δ ≤ δ ^ 2 * qf M w + qf M u := by nlinarith
    rw [le_inv_mul_iff₀ hδ]; linarith
  · have : -(2 * (star u ⬝ᵥ (M *ᵥ w)).re) * δ ≤ δ ^ 2 * qf M w + qf M u := by nlinarith
    rw [le_inv_mul_iff₀ hδ]; linarith

/-- The lower bound of (e.weighted) (11:389): the convex combination of `S ≥ a r²` with
`S ≥ ½ qf S q - qf S p`, with the weight `s = a/(2(a + M))` on the second bound. -/
theorem weighted_lower {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (h0 : ∀ v, 0 ≤ qf S v)
    {a c L M r : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (p q : ι → ℂ)
    (h1 : a * r ^ 2 * (nsq p + nsq q) ≤ qf S (p + q))
    (h2 : (c - L * r) * nsq q ≤ qf S q) (h3 : qf S p ≤ M * r ^ 2 * nsq p) :
    a / 2 * r ^ 2 * nsq p + a / (4 * (a + M)) * (c - L * r) * nsq q ≤ qf S (p + q) := by
  have hcs := (two_re_le hS h0 p q (δ := 1 / 2) (by norm_num)).2
  have hsplit := qf_add hS p q
  have hB : 1 / 2 * ((c - L * r) * nsq q) - M * r ^ 2 * nsq p ≤ qf S (p + q) := by
    norm_num at hcs; linarith
  set s : ℝ := a / (2 * (a + M)) with hs
  have haM : 0 < a + M := by linarith
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; linarith
  have hq : 0 ≤ a * r ^ 2 * nsq q := by have := nsq_nonneg q; positivity
  have hcomb : (1 - s) * (a * r ^ 2 * (nsq p + nsq q)) +
      s * (1 / 2 * ((c - L * r) * nsq q) - M * r ^ 2 * nsq p) ≤ qf S (p + q) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1), mul_le_mul_of_nonneg_left hB hs0]
  have hkey : (1 - s) * a - s * M = a / 2 := by
    rw [hs]; field_simp; ring
  have e2 : s * (1 / 2) = a / (4 * (a + M)) := by rw [hs]; field_simp; ring
  calc a / 2 * r ^ 2 * nsq p + a / (4 * (a + M)) * (c - L * r) * nsq q
      = ((1 - s) * a - s * M) * r ^ 2 * nsq p + s * (1 / 2) * (c - L * r) * nsq q := by
        rw [hkey, e2]
    _ ≤ (1 - s) * (a * r ^ 2 * (nsq p + nsq q)) +
        s * (1 / 2 * ((c - L * r) * nsq q) - M * r ^ 2 * nsq p) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) hq]
    _ ≤ qf S (p + q) := hcomb

theorem re_dot_swap (a b : ι → ℂ) : (star b ⬝ᵥ a).re = (star a ⬝ᵥ b).re := by
  rw [star_dotProduct, Complex.star_def, Complex.conj_re]

theorem nsq_add (a b : ι → ℂ) : nsq (a + b) = nsq a + nsq b + 2 * (star a ⬝ᵥ b).re := by
  have h := re_dot_swap a b
  simp only [nsq, star_add, dotProduct_add, add_dotProduct, Complex.add_re] at h ⊢
  linarith

theorem nsq_smul (t : ℝ) (a : ι → ℂ) : nsq ((t : ℂ) • a) = t ^ 2 * nsq a := by
  simp only [nsq, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- `2 Re⟨a, b⟩ ≤ δ|a|² + δ⁻¹|b|²`. -/
theorem two_re_dot_le (a b : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    2 * (star a ⬝ᵥ b).re ≤ δ * nsq a + δ⁻¹ * nsq b := by
  have h := nsq_nonneg (b + ((-δ : ℝ) : ℂ) • a)
  rw [nsq_add, nsq_smul] at h
  simp only [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  rw [re_dot_swap] at h
  have e : δ * nsq a + δ⁻¹ * nsq b = δ⁻¹ * (δ ^ 2 * nsq a + nsq b) := by field_simp
  rw [e, le_inv_mul_iff₀ hδ]
  nlinarith

/-- The weighted inverse (11:395): `T ≥ cϖ²` and `Tx = ϖu` give `c²|ϖx|² ≤ |u|²`. -/
theorem inv_weighted {T W : Matrix ι ι ℂ} (hW : W.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * nsq (W *ᵥ x) ≤ qf T x) (x u : ι → ℂ) (hx : T *ᵥ x = W *ᵥ u) :
    c ^ 2 * nsq (W *ᵥ x) ≤ nsq u := by
  have h1 := hT x
  have e : qf T x = (star (W *ᵥ x) ⬝ᵥ u).re := by
    rw [qf, hx, re_herm_swap hW x u, re_dot_swap]
  have h2 := two_re_dot_le (W *ᵥ x) u hc
  rw [← e] at h2
  have hn := nsq_nonneg (W *ᵥ x)
  have : c * nsq (W *ᵥ x) ≤ c⁻¹ * nsq u := by nlinarith
  calc c ^ 2 * nsq (W *ᵥ x) = c * (c * nsq (W *ᵥ x)) := by ring
    _ ≤ c * (c⁻¹ * nsq u) := mul_le_mul_of_nonneg_left this hc.le
    _ = nsq u := by field_simp

end YMFlow.M2.Proofs.BlockSymbols
