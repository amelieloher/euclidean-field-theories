module

public import YMFlow.M2.Proofs.PertConv.JK
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Torus.Torus01

/-!
# x.pertconv, helper: convergence of `F_{m+1} = J_m^*F_m + F̃_m` (08:366-372)

If `F̃` converges, `F_0` is finite and all `F_m` satisfy a predicate `P` preserved by `J^*` with the
estimate of l.scaling, then `F` converges. First `‖F_m‖_{ν₁} ≤ B₁` (unrolled recursion); then the
differences `D_k = F_{k+1} - F_k` satisfy `D_{k+1} = J_{k+1}^*D_k + R_k`,
`R_k = (J_{k+1}^* - J_k^*)F_k + F̃_{k+1} - F̃_k`, small by l.scaling (iv) through `J_∞`; unrolled again,
`‖D_k‖ ≤ Ce^{-ck}`, and `F` is Cauchy.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `X_0 = F_0`, `X_{k+1} = G_k`. -/
def shiftIn {l : ℕ} (F0 : Form N l) (G : ℕ → Form N l) : ℕ → Form N l
  | 0 => F0
  | k + 1 => G k

theorem pullP_pres {l : ℕ} {p : BlockParams} {P : Form N l → Prop} (hPull : PullP p P) {F : Form N l}
    (hF : P F) (hfin : ∃ ν, 0 < ν ∧ F.wnorm ν ≠ ⊤) {j : ℕ} {J : Kern} (hJ : J ∈ M2.ScalingAll.JFam p j) :
    M2.ScalingAll.AbsConv J F ∧ P (formPullK J F) := by
  obtain ⟨ν, hν, hfin⟩ := hfin
  obtain ⟨c, ν', C, -, -, -, h⟩ := hPull ν hν
  obtain ⟨h1, h2, -⟩ := h j J hJ F hF hfin
  exact ⟨h1, h2⟩

theorem inv_pow_eq_exp {b : ℝ} (hb : 0 < b) (k : ℕ) : (b⁻¹) ^ k = Real.exp (-(Real.log b * k)) := by
  rw [show -(Real.log b * k) = k * (-Real.log b) by ring, Real.exp_nat_mul, ← Real.log_inv,
    Real.exp_log (inv_pos.2 hb)]

theorem log_b_pos (K : Construction N ε) : 0 < Real.log (K.params.b : ℝ) := by
  have := K.three_le_b
  refine Real.log_pos ?_
  show (1 : ℝ) < (K.b : ℝ)
  exact_mod_cast (show 1 < K.b by omega)

/-- Telescoping: `‖D_k‖ ≤ Be^{-ck}` makes `F` Cauchy. -/
theorem telescope {l : ℕ} {ν B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (F : ℕ → Form N l)
    (hD : ∀ k, (F (k + 1) - F k).wnorm ν ≤ ENNReal.ofReal (B * Real.exp (-(c * k)))) (m : ℕ) :
    ∀ d, (F (m + d) - F m).wnorm ν ≤
      ENNReal.ofReal (B * Real.exp (-(c * m)) * ∑ k ∈ Finset.range d, Real.exp (-(c * k)))
  | 0 => by simp [Lib.OneStep.wnorm_zero]
  | d + 1 => by
    have e : F (m + (d + 1)) - F m = (F (m + d + 1) - F (m + d)) + (F (m + d) - F m) := by
      rw [← add_assoc]; abel
    rw [e]
    refine (Lib.Taylor.wnorm_add_le _ _ ν).trans ((add_le_add (hD (m + d)) (telescope hB hc F hD m d)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Finset.sum_range_succ, mul_add, add_comm]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem telescope_le {l : ℕ} {ν B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (F : ℕ → Form N l)
    (hD : ∀ k, (F (k + 1) - F k).wnorm ν ≤ ENNReal.ofReal (B * Real.exp (-(c * k)))) (m n : ℕ)
    (hmn : m ≤ n) : (F n - F m).wnorm ν ≤
      ENNReal.ofReal (B * (1 / (1 - Real.exp (-c))) * Real.exp (-(c * m))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine (telescope hB hc F hD m d).trans (ENNReal.ofReal_le_ofReal ?_)
  have := geom_exp_le hc d
  have h0 : 0 ≤ B * Real.exp (-(c * m)) := by positivity
  calc B * Real.exp (-(c * m)) * ∑ k ∈ Finset.range d, Real.exp (-(c * k))
      ≤ B * Real.exp (-(c * m)) * (1 / (1 - Real.exp (-c))) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- Step A: the forms are bounded at a smaller rate. -/
theorem stepA {K : Construction N ε} {a : ℝ} (hJ : ∀ m, Lib.Torus.RowB (Jseq K.params m) a ∧ Lib.Torus.ColB (Jseq K.params m) a)
    {l : ℕ} (hl : 0 < l) {P : Form N l → Prop} (hPull : PullP K.params P) (F Ft : ℕ → Form N l)
    (hP0 : P (F 0)) (hPt : ∀ m, P (Ft m))
    (hrec : ∀ m, F (m + 1) = formPullK (Jseq K.params m) (F m) + Ft m) {ν0 : ℝ} (hν0 : 0 < ν0)
    (hF0 : (F 0).wnorm ν0 ≠ ⊤) {Ct ct : ℝ} (hFt : GoodF ν0 Ct ct Ft) :
    ∃ ν1 B1 : ℝ, 0 < ν1 ∧ 0 ≤ B1 ∧ ∀ m, (F m).wnorm ν1 ≤ ENNReal.ofReal B1 := by
  obtain ⟨c1, ν1, C1, hc1, hν1, hC1, h⟩ := hPull ν0 hν0
  set B := max ((F 0).wnorm ν0).toReal Ct
  have hB : 0 ≤ B := le_max_of_le_right hFt.1
  have hXb : ∀ i, (shiftIn (F 0) Ft i).wnorm ν0 ≤ ENNReal.ofReal (B * Real.exp (-(0 * (i : ℝ)))) := by
    intro i
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    cases i with
    | zero => exact (ENNReal.le_ofReal_iff_toReal_le hF0 hB).2 (le_max_left _ _)
    | succ k => exact (hFt.2.1 k).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hPX : ∀ i, P (shiftIn (F 0) Ft i) := fun i => by cases i with
    | zero => exact hP0
    | succ k => exact hPt k
  have hpull : ∀ i j, (formPullK (Jmulti K.params (0 + i) j) (shiftIn (F 0) Ft i)).wnorm ν1 ≤
      ENNReal.ofReal (C1 * Real.exp (-(c1 * j))) * (shiftIn (F 0) Ft i).wnorm ν0 := fun i j =>
    (h j _ (Lib.Misc.jmulti_mem _ _ _) _ (hPX i) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hXb i))).2.2
  have hb := fun m => solve_bound hl hJ 0 (shiftIn (F 0) Ft) F hν0.le hν1.le hc1 hC1.le hB le_rfl hXb
    hpull rfl (fun m => by rw [zero_add]; exact hrec m) m
  refine ⟨ν1, C1 * B * (1 / (1 - Real.exp (-(c1 / 2)))), hν1, ?_, fun m => (hb m).trans ?_⟩
  · have : 0 < 1 - Real.exp (-(c1 / 2)) := by
      have := Real.exp_lt_one_iff.2 (show -(c1 / 2) < 0 by linarith); linarith
    positivity
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [min_eq_right (by linarith : (0 : ℝ) ≤ c1 / 2), zero_mul, neg_zero, Real.exp_zero, mul_one]

end YMFlow.M2.Proofs.PertConv
