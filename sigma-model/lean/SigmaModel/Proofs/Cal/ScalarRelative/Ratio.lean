module

public import SigmaModel.Statements.Cal.ScalarSteps
public import SigmaModel.Proofs.Cal.ProductLag.Elementary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `CalProductRatio`, P2:L5064–5069

The strengths are comparable to H + J - i, so the sum of 1/b_{k+1} between two levels is at most
a multiple of log (b_i / b_j) plus a constant. Each factor of the product is within Cz / b_{k+1}
of one. This gives the exponent A = 2 Cz C before any accuracy or moment order, where C is the
constant of the clock bounds.
-/

public section

namespace SigmaModel

open Compact Stiff Cal

namespace CalProductRatio

/-- The factors, indexed by natural numbers. They are one outside the range. -/
@[expose] def factor {J : ℕ} (z : Fin J → ℝ) (l : ℕ) : ℝ := if h : l < J then z ⟨l, h⟩ else 1

theorem factor_of_lt {J : ℕ} (z : Fin J → ℝ) {l : ℕ} (h : l < J) : factor z l = z ⟨l, h⟩ :=
  dite_eq_left h

theorem prod_filter_eq_prod_range {J : ℕ} (z : Fin J → ℝ) {m : ℕ} (hm : m ≤ J) :
    ∏ k ∈ Finset.univ.filter (fun k : Fin J => k.val < m), z k =
      ∏ l ∈ Finset.range m, factor z l := by
  refine Finset.prod_bij (fun k _ => k.val) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h)
    (fun l hl => ?_) (fun k _ => (factor_of_lt z k.isLt).symm)
  · exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
  · have hlm := Finset.mem_range.mp hl
    exact ⟨⟨l, hlm.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm⟩, rfl⟩

/-- The product in the range form. -/
theorem calProduct_eq (s : Schedule) (z : Fin s.J → ℝ) (i : Fin (s.J+1)) :
    calProduct s z i = s.β ^ spinNu s.n 1 * ∏ l ∈ Finset.range i.val, factor z l := by
  unfold calProduct
  rw [prod_filter_eq_prod_range z (Nat.lt_succ_iff.mp i.isLt)]

/-- The harmonic sum of the reciprocals of the strengths, P2:L5064–5067. -/
theorem sum_inv_le {K H : ℝ} (hK : 1 ≤ K) (hH : 2 ≤ H) {J : ℕ} {b : ℕ → ℝ}
    (hlow : ∀ i ≤ J, (H + (J - i : ℕ)) / K ≤ b i)
    (hup : ∀ i ≤ J, b i ≤ K * (H + (J - i : ℕ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    ∑ m ∈ Finset.Ico i j, (b (m + 1))⁻¹ ≤ K * (Real.log (b i / b j) + Real.log (2 * K ^ 2)) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  set y : ℕ → ℝ := fun m => H + J - m with hy
  have hcast : ∀ m ≤ J, H + ((J - m : ℕ) : ℝ) = y m := by
    intro m hm
    rw [hy, Nat.cast_sub hm]
    ring
  have hysucc : ∀ m, y (m + 1) = y m - 1 := by
    intro m
    simp only [hy, Nat.cast_add_one]
    ring
  have hy2 : ∀ m ≤ J, 2 ≤ y m := by
    intro m hm
    rw [← hcast m hm]
    exact le_add_of_le_of_nonneg hH (Nat.cast_nonneg _)
  have hpos : ∀ m ≤ J, 0 < b m := fun m hm =>
    lt_of_lt_of_le (div_pos (by rw [hcast m hm]; linarith [hy2 m hm]) hK0) (hlow m hm)
  have hterm : ∀ m ∈ Finset.Ico i j,
      (b (m + 1))⁻¹ ≤ K * (Real.log (y (m + 1)) - Real.log (y (m + 1 + 1))) := by
    intro m hm
    have hmJ : m + 1 ≤ J := (Nat.succ_le_of_lt (Finset.mem_Ico.mp hm).2).trans hj
    have h2 := hy2 (m + 1) hmJ
    have h0 : 0 < y (m + 1) := by linarith
    have h1 : 0 < y (m + 1 + 1) := by rw [hysucc]; linarith
    have hinv : (b (m + 1))⁻¹ ≤ K * (y (m + 1))⁻¹ := by
      have h := hlow (m + 1) hmJ
      rw [hcast _ hmJ] at h
      have h' := inv_anti₀ (div_pos h0 hK0) h
      rwa [inv_div, div_eq_mul_inv] at h'
    refine hinv.trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
    have h := Real.log_le_sub_one_of_pos (div_pos h1 h0)
    rw [Real.log_div h1.ne' h0.ne', hysucc (m + 1)] at h
    rw [hysucc (m + 1)]
    have e : (y (m + 1) - 1) / y (m + 1) - 1 = -(y (m + 1))⁻¹ := by
      field_simp
      ring
    rw [e] at h
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0.le
  have htel : ∑ m ∈ Finset.Ico i j, (Real.log (y (m + 1)) - Real.log (y (m + 1 + 1))) =
      Real.log (y (i + 1)) - Real.log (y (j + 1)) := by
    have h := Finset.sum_Ico_sub (fun m => -Real.log (y (m + 1))) hij
    simp only [neg_sub_neg] at h
    exact h
  rw [htel]
  have hiJ := hij.trans hj
  have hbi := hpos i hiJ
  have hbj := hpos j hj
  have h1 : y (i + 1) ≤ K * b i := by
    have h := hlow i hiJ
    rw [hcast i hiJ, div_le_iff₀ hK0] at h
    rw [hysucc]
    linarith
  have h2 : b j / (2 * K) ≤ y (j + 1) := by
    have h := hup j hj
    rw [hcast j hj] at h
    rw [div_le_iff₀ (by positivity), hysucc]
    nlinarith [hy2 j hj]
  have h3 : 0 < y (i + 1) := by
    rw [hysucc]
    linarith [hy2 i hiJ]
  have h4 : 0 < b j / (2 * K) := div_pos hbj (by positivity)
  have h5 := Real.log_le_log h3 h1
  have h6 := Real.log_le_log h4 h2
  rw [Real.log_mul hK0.ne' hbi.ne'] at h5
  rw [Real.log_div hbj.ne' (by positivity), Real.log_mul two_ne_zero hK0.ne'] at h6
  rw [Real.log_div hbi.ne' hbj.ne', Real.log_mul two_ne_zero (pow_ne_zero 2 hK0.ne'),
    Real.log_pow]
  push_cast
  linarith

/-- The quotient of two partial products of the factors. P2:L5064–5069. -/
theorem prod_div_prod_le {K H Cz : ℝ} (hK : 1 ≤ K) (hH : 2 ≤ H) (hCz : 0 ≤ Cz) {J : ℕ}
    {b w : ℕ → ℝ} (hlow : ∀ i ≤ J, (H + (J - i : ℕ)) / K ≤ b i)
    (hup : ∀ i ≤ J, b i ≤ K * (H + (J - i : ℕ)))
    (hw : ∀ l < J, 0 < w l ∧ |1 - w l| ≤ 1 / 2 ∧ |1 - w l| ≤ Cz / b (l + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    (∏ l ∈ Finset.range i, w l) / (∏ l ∈ Finset.range j, w l) ≤
      (2 * K ^ 2) ^ (2 * Cz * K) * (b i / b j) ^ (2 * Cz * K) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hpos : ∀ m ≤ J, 0 < b m := fun m hm => by
    refine lt_of_lt_of_le (div_pos ?_ hK0) (hlow m hm)
    have : (0 : ℝ) ≤ (J - m : ℕ) := Nat.cast_nonneg _
    linarith
  have hprod : ∀ m ≤ J, 0 < ∏ l ∈ Finset.range m, w l := fun m hm =>
    Finset.prod_pos fun l hl => (hw l ((Finset.mem_range.mp hl).trans_le hm)).1
  have hquot : (∏ l ∈ Finset.range i, w l) / (∏ l ∈ Finset.range j, w l) =
      ∏ l ∈ Finset.Ico i j, (w l)⁻¹ := by
    rw [← Finset.prod_range_mul_prod_Ico w hij, Finset.prod_inv_distrib,
      div_mul_cancel_left₀ (hprod i (hij.trans hj)).ne']
  have hfac : ∀ l ∈ Finset.Ico i j, (w l)⁻¹ ≤ Real.exp (2 * Cz * (b (l + 1))⁻¹) := by
    intro l hl
    obtain ⟨h0, h1, h2⟩ := hw l ((Finset.mem_Ico.mp hl).2.trans_le hj)
    have h3 := CalProductLag.abs_log_le_two_mul h0 h1
    rw [← Real.log_le_iff_le_exp (inv_pos.mpr h0), Real.log_inv]
    rw [div_eq_mul_inv] at h2
    linarith [neg_le_abs (Real.log (w l))]
  rw [hquot]
  refine (Finset.prod_le_prod₀ (fun l hl => ?_) hfac).trans ?_
  · exact inv_nonneg.mpr (hw l ((Finset.mem_Ico.mp hl).2.trans_le hj)).1.le
  have h2K : 0 < 2 * K ^ 2 := by positivity
  have hbb : 0 < b i / b j := div_pos (hpos i (hij.trans hj)) (hpos j hj)
  rw [← Real.exp_sum, ← Finset.mul_sum, Real.rpow_def_of_pos h2K, Real.rpow_def_of_pos hbb,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  refine (mul_le_mul_of_nonneg_left (sum_inv_le hK hH hlow hup hij hj)
    (by positivity)).trans (le_of_eq ?_)
  ring

/-- The signs of the constants of valid rules. -/
theorem CL_pos {r : Cal.Rules} (hr : r.Valid) : 0 < r.CL := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -⟩ := hr
  exact hCL

/-- The comparison of the strengths with H + J - i, with a constant at least one. -/
theorem clock_compare {s : Schedule} {hs : s.Valid} (D : Chain s hs) {C C₁ c ρ : ℝ}
    (hD : D.ClockBounds C C₁ c ρ) (hC : 0 < C) (hH : 0 ≤ s.H) :
    (∀ i ≤ s.J, (s.H + (s.J - i : ℕ)) / max C 1 ≤ D.b i) ∧
      ∀ i ≤ s.J, D.b i ≤ max C 1 * (s.H + (s.J - i : ℕ)) := by
  obtain ⟨-, -, -, -, hg, -⟩ := hD
  have h0 : ∀ i : ℕ, 0 ≤ s.H + (s.J - i : ℕ) := fun i => add_nonneg hH (Nat.cast_nonneg _)
  refine ⟨fun i hi => le_trans ?_ (hg i hi).2.1, fun i hi => (hg i hi).2.2.trans ?_⟩
  · exact div_le_div_of_nonneg_left (h0 i) hC (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 i)

/-- The statement for one choice of valid rules; the threshold for H is two. -/
theorem of_valid {r : Cal.Rules} (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ i j : Fin (s.J+1), i ≤ j →
      0 < calProduct s z j ∧ calProduct s z i / calProduct s z j ≤
        C*(D.b i.val/D.b j.val)^A := by
  have hCL := CL_pos hr
  set K : ℝ := max r.CL 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨2, one_le_two, fun b₀ Cz _ hCz => ⟨(2 * K ^ 2) ^ (2 * Cz * K), 2 * Cz * K,
    Real.rpow_pos_of_pos (by positivity) _, by positivity,
    fun s hs D hH E hE z hz i j hij => ?_⟩⟩
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlow, hup⟩ := clock_compare D hclock hCL (by linarith)
  have hβ : 0 < s.β := by
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
    linarith
  have hP : 0 < s.β ^ spinNu s.n 1 := Real.rpow_pos_of_pos hβ _
  have hw : ∀ l < s.J, 0 < factor z l ∧ |1 - factor z l| ≤ 1 / 2 ∧
      |1 - factor z l| ≤ Cz / D.b (l + 1 : ℕ) := by
    intro l hl
    rw [factor_of_lt z hl]
    have h := hz ⟨l, hl⟩
    exact ⟨h.1, h.2.1.trans (min_le_left _ _), h.2.1.trans (min_le_right _ _)⟩
  constructor
  · rw [calProduct_eq]
    exact mul_pos hP (Finset.prod_pos fun l hl =>
      (hw l ((Finset.mem_range.mp hl).trans_le (Nat.lt_succ_iff.mp j.isLt))).1)
  rw [calProduct_eq, calProduct_eq, mul_div_mul_left _ _ hP.ne']
  exact prod_div_prod_le (b := fun m : ℕ => D.b m) hK hH hCz.le hlow hup hw hij
    (Nat.lt_succ_iff.mp j.isLt)

end CalProductRatio

/-- The product ratio is at most a power of the quotient of the strengths, with the exponent fixed
before the accuracy and the moment order. P2:L5064–5069. -/
theorem CalProductRatio.proof : CalProductRatio.Stmt := by
  unfold CalProductRatio.Stmt ForLargeRules
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨2, le_rfl, fun L _ _ core _ _ hNoise kpen ζ _ _ _ _ => ⟨1, one_pos, fun τ _ _ =>
    ⟨1, one_pos, fun r _ hr _ _ _ _ _ _ _ => CalProductRatio.of_valid hr⟩⟩⟩

end SigmaModel
