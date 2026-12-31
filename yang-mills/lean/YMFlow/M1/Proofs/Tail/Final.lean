module

public import YMFlow.M1.Proofs.Tail.ChessBound
public import YMFlow.M1.Statements.Basics
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc27

/-!
# The two cases of the tail bound (helper of Tail)

`n - m ≥ n₀`: translation to `p₀` (Statement 5.1(iii)), the chessboard bound and Markov's inequality.
`n - m < n₀`: `β_m` and `τ_m` are bounded (Statement 2.18 and the admissible data), `|U(p)| ≤ 2`, and the
right side is `≥ 1` for `C` large.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ}

/-- Markov's inequality for `G_q`. -/
theorem markov_step {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) {κ τ : ℝ} (hκ : 0 ≤ κ)
    (hτ : 0 ≤ τ) (q : Plaq (Torus L)) {Y : ℝ} (hY : ∫⁻ V, gq κ τ q V ∂μ ≤ ENNReal.ofReal Y) {t : ℝ}
    (ht : 0 < t) :
    μ {V | t < absSU (hol V q)} ≤ ENNReal.ofReal (Y * Real.exp (-(κ * psi τ t))) := by
  set e := Real.exp (κ * psi τ t) with he
  have hsub : {V : Field (Torus L) (SU N) | t < absSU (hol V q)} ⊆
      {V | ENNReal.ofReal e ≤ gq κ τ q V} := fun V hV =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (psi_mono hτ ht.le (le_of_lt hV)) hκ))
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) (measurable_gq κ τ q).aemeasurable (ENNReal.ofReal e)
  have h2 : μ {V | t < absSU (hol V q)} * ENNReal.ofReal e ≤ ENNReal.ofReal Y := by
    rw [mul_comm]
    exact (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans hY)
  have he0 : 0 < e := Real.exp_pos _
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using he0)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos he0] at h2
  rwa [Real.exp_neg, ← div_eq_mul_inv]

theorem exponent_eq {C₁ α : ℝ} (hα : 0 < α) {B d S : ℕ} (hB : 0 < B) (hS : 0 < S) :
    Real.exp (C₁ * ((S : ℝ) ^ 4) * Real.log α) ^ ((((B * d : ℕ) : ℝ) / ((B * S : ℕ) : ℝ)) ^ 4) =
      α ^ (C₁ * (d : ℝ) ^ 4) := by
  rw [← Real.exp_mul, Real.rpow_def_of_pos hα]
  congr 1
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  push_cast
  field_simp

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- Statement 5.1(iii): the law of `|U(p)|` does not depend on the position of `p`. -/
theorem transl_meas (hinv : _root_.YMFlow.Realise.InvStmt K) {m : ℕ} (hm : F.Def m)
    (p : Plaq (Torus (F.side m))) (y₀ : Pt (Torus (F.side m))) (t : ℝ) :
    F.law m hm {U | t < absSU (hol U p)} = F.law m hm {U | t < absSU (hol U (y₀, p.2))} := by
  set Θ : Sym (Torus (F.side m)) := transl (p.1 - y₀)
  have hpre : {U : Field (Torus (F.side m)) (SU N) | t < absSU (hol U p)} =
      (fun V => Θ.pull V) ⁻¹' {V | t < absSU (hol V (y₀, p.2))} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [Lib.Misc.absSU_hol_pull rfl, qPlaq_transl]
    simp only [add_sub_cancel]
  rw [hpre, ← Measure.map_apply (Lib.Misc.measurable_pull Θ)
    (measurableSet_lt measurable_const (Lib.Misc.measurable_absHol _)), (hinv F m hm Θ).1]

/-- `L₀ = 2 M ℓ_m b^{n₀}` when `m + n₀ ≤ n`. -/
theorem side_split {m n₀ : ℕ} (h : m + n₀ ≤ F.n) :
    ∃ M : ℕ, 0 < M ∧ (F.side 0 : ℕ) = 2 * M * (K.b ^ m * K.b ^ n₀) := by
  obtain ⟨k, hk⟩ := dvd_trans K.four_dvd_L₀ F.dvd_L'
  have hk0 : 0 < k := by
    have := F.L'.pos
    rw [hk] at this
    omega
  have hb : 0 < K.b := by have := K.three_le_b; omega
  refine ⟨2 * k * K.b ^ (F.n - m - n₀), Nat.mul_pos (by omega) (Nat.pow_pos hb), ?_⟩
  simp only [Flow.side, sideAt, PNat.mk_coe]
  rw [hk]
  have : F.n - 0 = m + n₀ + (F.n - m - n₀) := by omega
  rw [this, pow_add, pow_add]
  ring

/-- The case `n - m ≥ n₀`. -/
theorem large_case (hJ : _root_.YMFlow.Joint.Stmt N ε K) (hR : _root_.YMFlow.Realise.Stmt N ε K)
    (hS : _root_.YMFlow.SiteRP.Stmt N) (hC : _root_.YMFlow.Chessboard.Stmt N) {C₁ : ℝ}
    {m : ℕ} (hm : F.Def m)
    (hmom : ∫⁻ U, ENNReal.ofReal (Real.exp (K.c / 2 * F.βs m * psum (F.tau m hm) U)) ∂(F.law m hm) ≤
        ENNReal.ofReal (Real.exp (C₁ * (Fintype.card (Pt (Torus (F.side m))) : ℝ) *
          Real.log (F.βs m))))
    {h₀ M : ℕ} (hM : 0 < M) (hside : (F.side 0 : ℕ) = 2 * M * (K.b ^ m * (2 * h₀ + 1)))
    (hh : 3 * K.R₀ + 9 ≤ 2 * h₀) {C : ℝ} (hCge : C₁ * ((2 * h₀ + 1 : ℕ) : ℝ) ^ 4 ≤ C) :
    _root_.YMFlow.Tail.Body F m hm (K.c / 2) C := by
  intro p t ht
  have hα : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hτ : 0 < F.tau m hm := (Lib.Gaussian.tau_lower (F.adm m hm)).1
  have hκ : 0 ≤ K.c / 2 * F.βs m := by have := K.c_pos; positivity
  have hB : 0 < K.b ^ m := Nat.pow_pos (by have := K.three_le_b; omega)
  rw [transl_meas F hR.2.2 hm p (basePt (F.side m) h₀) t]
  have hb := chess_bound F hJ hR hS hC hm hκ hτ.le hM hside hh p.2 (Real.exp_pos _).le hmom
  rw [Lib.Graphs.card_pt, Lib.LatticeSym.side_zero F hm, exponent_eq (by linarith) hB (F.side m).pos] at hb
  refine (markov_step _ hκ hτ.le _ hb ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hCge)
    (Real.exp_pos _).le

/-- The case `n - m < n₀`: the right side is at least `1`. -/
theorem small_bound {α τ c A Cc C t : ℝ} (hα : 3 ≤ α) (hαA : α ≤ A) (hτ0 : 0 < τ)
    (hτ : τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ Cc) (hc : 0 < c)
    (hC : 2 * c * A * (Cc * Real.exp (A ^ 2)) ≤ C) (ht : 0 < t) (ht2 : t ≤ 2) :
    1 ≤ α ^ C * Real.exp (-(c * α * min (t ^ 2) (τ * t))) := by
  have hlog1 : 1 ≤ Real.log α := Lib.Gaussian.one_le_log hα
  have hll0 : 0 ≤ Real.log (Real.log α) := Real.log_nonneg hlog1
  have hll : Real.log (Real.log α) ≤ A := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log α by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < α by linarith)
    linarith
  have hsq : Real.log (Real.log α) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hll0 hll 2
  have hsqrt : 1 ≤ α ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h1 : τ * Real.exp (-(A ^ 2)) ≤ Cc := by
    refine le_trans ?_ hτ
    have he : Real.exp (-(A ^ 2)) ≤ Real.exp (-(Real.log (Real.log α) ^ 2)) :=
      Real.exp_le_exp.2 (neg_le_neg hsq)
    have hτ1 : τ ≤ τ * α ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hτ0.le hsqrt
    exact mul_le_mul hτ1 he (Real.exp_pos _).le (by positivity)
  have hτb : τ ≤ Cc * Real.exp (A ^ 2) := by
    have : τ = τ * Real.exp (-(A ^ 2)) * Real.exp (A ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hmin : min (t ^ 2) (τ * t) ≤ 2 * τ := (min_le_right _ _).trans (by nlinarith)
  have hmin0 : 0 ≤ min (t ^ 2) (τ * t) := le_min (sq_nonneg _) (by positivity)
  have hCc : 0 ≤ Cc := le_trans (by positivity) h1
  have hA0 : 0 < A := by linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have hx : c * α * min (t ^ 2) (τ * t) ≤ C * Real.log α := by
    calc c * α * min (t ^ 2) (τ * t) ≤ c * A * (2 * (Cc * Real.exp (A ^ 2))) := by
          have hcα : c * α ≤ c * A := mul_le_mul_of_nonneg_left hαA hc.le
          exact mul_le_mul hcα (hmin.trans (by linarith)) hmin0 (by nlinarith)
      _ = 2 * c * A * (Cc * Real.exp (A ^ 2)) := by ring
      _ ≤ C := hC
      _ ≤ C * Real.log α := le_mul_of_one_le_right hC0 hlog1
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  exact Real.one_le_exp (by nlinarith)

/-- The bound `β_m ≤ A` when `n - m < n₀` (Statement 2.18). -/
def bigA (K : Construction N ε) (n₀ : ℕ) : ℝ :=
  2 * (K.βstar + kappa N * n₀ * Real.log K.b) + 2 * (kappa N * Real.log K.b)

theorem beta_le_bigA (hSide : _root_.YMFlow.Side.Stmt N ε K) {m n₀ : ℕ} (hm : F.Def m)
    (h : F.n < m + n₀) : F.βs m ≤ bigA K n₀ := by
  have h1 := (hSide F m hm).1
  unfold hseq at h1
  unfold bigA
  have hk : 0 ≤ kappa N := by unfold kappa; positivity
  have hlb : 0 ≤ Real.log K.b := Real.log_nonneg (by have := K.three_le_b; exact_mod_cast (by omega))
  have hmn : m ≤ F.n := hm.1
  have hnm : (F.n : ℝ) - m ≤ n₀ := by
    have : F.n ≤ m + n₀ := h.le
    have : (F.n : ℝ) ≤ m + n₀ := by exact_mod_cast this
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnm hk) hlb
  linarith

/-- The case `n - m < n₀`. -/
theorem small_case (hSide : _root_.YMFlow.Side.Stmt N ε K) (hJ : _root_.YMFlow.Joint.Stmt N ε K)
    {m n₀ : ℕ} (hm : F.Def m) (h : F.n < m + n₀) {C : ℝ}
    (hC : 2 * (K.c / 2) * bigA K n₀ * (K.C * Real.exp (bigA K n₀ ^ 2)) ≤ C) :
    _root_.YMFlow.Tail.Body F m hm (K.c / 2) C := by
  intro p t ht
  haveI := Lib.Gaussian.law_prob hJ F m hm
  by_cases ht2 : t ≤ 2
  · calc F.law m hm {U | t < absSU (hol U p)} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (small_bound (F.adm m hm).three_le (beta_le_bigA F hSide hm h)
          (Lib.Gaussian.tau_lower (F.adm m hm)).1 (F.adm m hm).tau_bounds.2 (by have := K.c_pos; positivity) hC
          ht ht2)
  · have : {U : Field (Torus (F.side m)) (SU N) | t < absSU (hol U p)} = ∅ := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith [Lib.Misc.absSU_le_two (hol U p)]
    rw [this, measure_empty]
    exact zero_le

end YMFlow.M1.Tail
