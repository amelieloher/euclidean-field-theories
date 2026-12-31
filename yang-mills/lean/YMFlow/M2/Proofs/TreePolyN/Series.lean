module

public import YMFlow.M2.Proofs.TreePolyN.Prod
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: the power series of `s ↦ P(𝒲^s(A))` (12:56-57)

`aK P A K = Σ_l Σ_y P_l(y) ev A (Θ_{y,K})` is the coefficient of `s^K`: `series` (for `|s| ≤ t` when
the loops of the links of the terms of `P` are short for `tA`), the bound `aK_bound`, analyticity
and `compW P K A = aK P A K` (`analytic_compW`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The coefficient of `s^K` of `P(𝒲^s(A))`. -/
def aK (P : ZPoly N) (A : Field ℤ (Lie N)) (K : ℕ) : ℝ :=
  ∑' l, ∑' y : Fin l → Lib.Taylor.Slot N, P l y * ev (Lib.Taylor.coord A) (Th y K)

theorem eval_eq_sum {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (B : Field ℤ (Lie N)) :
    P.eval B = ∑ l ∈ range (d + 1), ∑' y : Fin l → Lib.Taylor.Slot N, P l y * ∏ i, Lib.Taylor.coord B (y i) := by
  unfold ZPoly.eval
  refine tsum_eq_sum fun l hl => ?_
  rw [mem_range, not_lt] at hl
  simp [hd l (by omega)]

theorem aK_eq_sum {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (A : Field ℤ (Lie N)) (K : ℕ) :
    aK P A K = ∑ l ∈ range (d + 1), ∑' y : Fin l → Lib.Taylor.Slot N, P l y * ev (Lib.Taylor.coord A) (Th y K) := by
  unfold aK
  refine tsum_eq_sum fun l hl => ?_
  rw [mem_range, not_lt] at hl
  simp [hd l (by omega)]

theorem abs_ev_Th_le (A : Field ℤ (Lie N)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) {t : ℝ} (ht : 0 < t) {l : ℕ} (y : Fin l → Lib.Taylor.Slot N)
    (hσ : ∀ i, sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4) (K : ℕ) :
    |ev (Lib.Taylor.coord A) (Th y K)| * t ^ K ≤ (CL N / t) ^ l := by
  have h1 := norm_ev_le hA (Th y K)
  obtain ⟨hs, hle⟩ := Th_sum_le hφ ht y hσ
  have h2 : t ^ K * Nw φ (Th y K) ≤ ∑' K', t ^ K' * Nw φ (Th y K') :=
    hs.le_tsum K fun j _ => mul_nonneg (pow_nonneg ht.le j) (Nw_nonneg hφ _)
  rw [Real.norm_eq_abs] at h1
  calc |ev (Lib.Taylor.coord A) (Th y K)| * t ^ K ≤ Nw φ (Th y K) * t ^ K :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.le K)
    _ = t ^ K * Nw φ (Th y K) := mul_comm _ _
    _ ≤ _ := h2.trans hle

/-- One degree of the power series. -/
theorem series_l {l : ℕ} (p : (Fin l → Lib.Taylor.Slot N) → ℝ) (hp : Summable fun y => |p y|)
    (A : Field ℤ (Lie N)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x)
    {t : ℝ} (ht : 0 < t)
    (hσ : ∀ y, p y ≠ 0 → ∀ i, sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4)
    (s : ℝ) (hs : |s| ≤ t) :
    HasSum (fun K => s ^ K * ∑' y, p y * ev (Lib.Taylor.coord A) (Th y K))
      (∑' y, p y * ∏ i, Lib.Taylor.coord (Wfill s A) (y i)) := by
  have hG0 : ∀ q : (Fin l → Lib.Taylor.Slot N) × ℕ, 0 ≤ |p q.1| * (t ^ q.2 * Nw φ (Th q.1 q.2)) := fun q =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg ht.le _) (Nw_nonneg hφ _))
  have hFG : ∀ q : (Fin l → Lib.Taylor.Slot N) × ℕ, ‖p q.1 * (s ^ q.2 * ev (Lib.Taylor.coord A) (Th q.1 q.2))‖ ≤
      |p q.1| * (t ^ q.2 * Nw φ (Th q.1 q.2)) := by
    intro q
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs _) ?_
      (abs_nonneg _) (pow_nonneg ht.le _)) (abs_nonneg _)
    have := norm_ev_le hA (Th q.1 q.2)
    rwa [Real.norm_eq_abs] at this
  have hGy : ∀ y : Fin l → Lib.Taylor.Slot N, Summable (fun K => |p y| * (t ^ K * Nw φ (Th y K))) ∧
      ∑' K, |p y| * (t ^ K * Nw φ (Th y K)) ≤ |p y| * (CL N / t) ^ l := by
    intro y
    by_cases hy : p y = 0
    · simp [hy]
    · obtain ⟨h1, h2⟩ := Th_sum_le hφ ht y (hσ y hy)
      refine ⟨h1.mul_left _, ?_⟩
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hGs : Summable fun q : (Fin l → Lib.Taylor.Slot N) × ℕ => |p q.1| * (t ^ q.2 * Nw φ (Th q.1 q.2)) := by
    refine (summable_prod_of_nonneg hG0).2 ⟨fun y => (hGy y).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun y => tsum_nonneg fun K => hG0 (y, K)) (fun y => (hGy y).2)
      (hp.mul_right _)
  have hFs : Summable fun q : (Fin l → Lib.Taylor.Slot N) × ℕ => p q.1 * (s ^ q.2 * ev (Lib.Taylor.coord A) (Th q.1 q.2)) :=
    Summable.of_norm_bounded hGs hFG
  have hfib1 : ∀ y : Fin l → Lib.Taylor.Slot N, HasSum (fun K => p y * (s ^ K * ev (Lib.Taylor.coord A) (Th y K)))
      (p y * ∏ i, Lib.Taylor.coord (Wfill s A) (y i)) := by
    intro y
    by_cases hy : p y = 0
    · simp only [hy, zero_mul]
      exact hasSum_zero
    · exact (prod_coord_hasSum A hφ hA ht y (hσ y hy) s hs).mul_left (p y)
  have hS1 := hFs.hasSum.prod_fiberwise hfib1
  have hFs' := (Equiv.prodComm ℕ (Fin l → Lib.Taylor.Slot N)).summable_iff.2 hFs
  have hfib2 : ∀ K, HasSum (fun y : Fin l → Lib.Taylor.Slot N => p y * (s ^ K * ev (Lib.Taylor.coord A) (Th y K)))
      (∑' y, p y * (s ^ K * ev (Lib.Taylor.coord A) (Th y K))) := fun K => (hFs'.prod_factor K).hasSum
  have hS2 := hFs'.hasSum.prod_fiberwise hfib2
  have e := (Equiv.prodComm ℕ (Fin l → Lib.Taylor.Slot N)).tsum_eq
    (fun q : (Fin l → Lib.Taylor.Slot N) × ℕ => p q.1 * (s ^ q.2 * ev (Lib.Taylor.coord A) (Th q.1 q.2)))
  have hS3 : HasSum (fun K => ∑' y : Fin l → Lib.Taylor.Slot N, p y * (s ^ K * ev (Lib.Taylor.coord A) (Th y K)))
      (∑' y, p y * ∏ i, Lib.Taylor.coord (Wfill s A) (y i)) := by
    rw [hS1.tsum_eq, ← e]
    exact hS2
  refine hS3.congr_fun fun K => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun y => by ring

/-- The power series of `P(𝒲^s(A))`. -/
theorem series {P : ZPoly N} {d : ℕ} (hd : P.DegLE d)
    (hP : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y|) (A : Field ℤ (Lie N))
    {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) {t : ℝ} (ht : 0 < t)
    (hσ : ∀ l (y : Fin l → Lib.Taylor.Slot N), P l y ≠ 0 → ∀ i,
      sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4)
    (s : ℝ) (hs : |s| ≤ t) : HasSum (fun K => s ^ K * aK P A K) (P.eval (Wfill s A)) := by
  rw [eval_eq_sum hd]
  have h := hasSum_sum (s := range (d + 1)) fun l _ =>
    series_l (P l) (hP l) A hφ hA ht (hσ l) s hs
  refine h.congr_fun fun K => ?_
  rw [aK_eq_sum hd, mul_sum]

/-- The size of the coefficients. -/
theorem aK_bound {P : ZPoly N} {d : ℕ} (hd : P.DegLE d)
    (hP : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y|) (A : Field ℤ (Lie N))
    {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) {t : ℝ} (ht : 0 < t)
    (hσ : ∀ l (y : Fin l → Lib.Taylor.Slot N), P l y ≠ 0 → ∀ i,
      sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4) (K : ℕ) :
    |aK P A K| * t ^ K ≤ ∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |P l y|) * (CL N / t) ^ l := by
  rw [aK_eq_sum hd]
  have htK : 0 < t ^ K := pow_pos ht K
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) htK.le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  have hb : ∀ y : Fin l → Lib.Taylor.Slot N, |P l y * ev (Lib.Taylor.coord A) (Th y K)| * t ^ K ≤ |P l y| * (CL N / t) ^ l := by
    intro y
    by_cases hy : P l y = 0
    · simp [hy]
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_ev_Th_le A hφ hA ht y (hσ l y hy) K) (abs_nonneg _)
  have hs : Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y * ev (Lib.Taylor.coord A) (Th y K)| := by
    have := (hP l).mul_right ((CL N / t) ^ l / t ^ K)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) this
    rw [← mul_div_assoc, le_div_iff₀ htK]
    exact hb y
  have h1 : |∑' y, P l y * ev (Lib.Taylor.coord A) (Th y K)| ≤ ∑' y, |P l y * ev (Lib.Taylor.coord A) (Th y K)| := by
    have := norm_tsum_le_tsum_norm (f := fun y : Fin l → Lib.Taylor.Slot N => P l y * ev (Lib.Taylor.coord A) (Th y K))
      (by simpa only [Real.norm_eq_abs] using hs)
    simpa only [Real.norm_eq_abs] using this
  refine (mul_le_mul_of_nonneg_right h1 htK.le).trans ?_
  rw [← tsum_mul_right, ← tsum_mul_right]
  exact (hs.mul_right _).tsum_le_tsum hb ((hP l).mul_right _)

/-- `s ↦ P(𝒲^s(A))` is analytic at `0` and its Taylor coefficients are the `aK P A K`. -/
theorem analytic_compW {P : ZPoly N} {d : ℕ} (hd : P.DegLE d)
    (hP : ∀ l, Summable fun y : Fin l → Lib.Taylor.Slot N => |P l y|) (A : Field ℤ (Lie N))
    {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hA : ∀ x, |Lib.Taylor.coord A x| ≤ φ x) {t : ℝ} (ht : 0 < t)
    (hσ : ∀ l (y : Fin l → Lib.Taylor.Slot N), P l y ≠ 0 → ∀ i,
      sigL (fun x => t * φ x) (y i).1.1 (y i).1.2 ≤ 1 / 4) :
    AnalyticAt ℝ (fun s => P.eval (Wfill s A)) 0 ∧ ∀ K, compW P K A = aK P A K := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (aK P A) with hp
  set r : NNReal := ⟨t, ht.le⟩ with hr
  have hf : HasFPowerSeriesOnBall (fun s => P.eval (Wfill s A)) p 0 r := by
    refine ⟨?_, ?_, ?_⟩
    · refine p.le_radius_of_bound
        (∑ l ∈ range (d + 1), (∑' y : Fin l → Lib.Taylor.Slot N, |P l y|) * (CL N / t) ^ l) fun n => ?_
      rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
      exact aK_bound hd hP A hφ hA ht hσ n
    · exact ENNReal.coe_pos.2 (by rw [hr]; exact_mod_cast ht)
    · intro y hy
      rw [Metric.mem_eball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, sub_zero] at hy
      have h := series hd hP A hφ hA ht hσ y (by rw [hr] at hy; exact hy.le)
      rw [zero_add]
      refine h.congr_fun fun n => ?_
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  refine ⟨⟨p, r, hf⟩, fun K => ?_⟩
  have h := hf.factorial_smul 1 K
  rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  unfold compW taylorCoeff
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h]
  field_simp

end YMFlow.M2.Proofs.TreePolyN
