module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13

/-!
# YMFlow.Lib.Taylor.Taylor15

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.BypartsP.Piece`
- `YMFlow.M2.Proofs.CovOps.Cov`
- `YMFlow.M2.Proofs.CriticalField.Term`
- `YMFlow.M2.Proofs.ExactStep.Tilt`
- `YMFlow.M2.Proofs.JetForm.Value`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The bound for a piece `s^p F(sP)`, `p ≥ 0`.** -/
theorem bound_W {F : E → ℝ} {r : ℝ} {nS : ℕ} {ι : G →L[ℝ] E} {Λ : ℝ} (h : Good F r nS ι Λ)
    (hΛ : 0 ≤ Λ) (p n : ℕ) (hn : n - p + 1 ≤ nS) (P : E) (Z : G) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hsP : s * ‖P‖ < r) :
    |s ^ p * (s * fderiv ℝ F (s • P) (ι Z)) -
        ∑ j ∈ Finset.range (n + 1), s ^ j * (if p ≤ j then Ltc F P ι (j - p) Z else 0)| ≤
      s ^ (n + 1) * (Λ * ‖P‖ ^ (n - p) * ‖Z‖) := by
  set K := n - p with hK
  rw [sum_shift (fun m => Ltc F P ι m Z)
    (fun k => (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z)))
    (by simp [Ltc]) (fun k => Ltc_succ_apply F P ι k Z) p s n]
  have hT := h.taylor K hn P Z hs0 hsP
  have e : s ^ p * (s * fderiv ℝ F (s • P) (ι Z)) - ∑ k ∈ Finset.range K, s ^ (p + 1 + k) *
      ((k ! : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))) =
      s ^ (p + 1) * (fderiv ℝ F (s • P) (ι Z) - ∑ k ∈ Finset.range K,
        s ^ k / k ! * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
  have hQ : 0 ≤ Λ * ‖P‖ ^ K * ‖Z‖ := by positivity
  calc s ^ (p + 1) * |fderiv ℝ F (s • P) (ι Z) - ∑ k ∈ Finset.range K,
        s ^ k / k ! * iteratedFDeriv ℝ (k + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))|
      ≤ s ^ (p + 1) * (s ^ K / K ! * (Λ * ‖P‖ ^ K * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left hT (pow_nonneg hs0 _)
    _ ≤ s ^ (p + 1) * (s ^ K * (Λ * ‖P‖ ^ K * ‖Z‖)) := by
        gcongr
        exact div_le_self (pow_nonneg hs0 _) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero K))
    _ = s ^ (p + 1 + K) * (Λ * ‖P‖ ^ K * ‖Z‖) := by rw [pow_add]; ring
    _ ≤ s ^ (n + 1) * (Λ * ‖P‖ ^ K * ‖Z‖) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1 (by omega)) hQ

/-- **The bound for the piece `s^{-2} F(sP)`** with `DF(0)ι = 0`. -/
theorem bound_Phi {F : E → ℝ} {r : ℝ} {nS : ℕ} {ι : G →L[ℝ] E} {Λ : ℝ} (h : Good F r nS ι Λ)
    (hΛ : 0 ≤ Λ) (n : ℕ) (hn : n + 3 ≤ nS) (hF0 : ∀ Z, fderiv ℝ F 0 (ι Z) = 0) (P : E) (Z : G)
    {s : ℝ} (hs0 : 0 < s) (hsP : s * ‖P‖ < r) :
    |s⁻¹ ^ 2 * (s * fderiv ℝ F (s • P) (ι Z)) -
        ∑ j ∈ Finset.range (n + 1), s ^ j * Ltc F P ι (j + 2) Z| ≤
      s ^ (n + 1) * (Λ * ‖P‖ ^ (n + 2) * ‖Z‖) := by
  have hT := h.taylor (n + 2) hn P Z hs0.le hsP
  rw [Finset.sum_range_succ'] at hT
  have h0 : iteratedFDeriv ℝ (0 + 1) F 0 (Fin.snoc (fun _ => P) (ι Z)) = 0 := by
    change iteratedFDeriv ℝ 1 F 0 (Fin.snoc (fun _ : Fin 0 => P) (ι Z)) = 0
    rw [iteratedFDeriv_one_apply]
    exact hF0 Z
  rw [h0, mul_zero, add_zero] at hT
  have e : s⁻¹ ^ 2 * (s * fderiv ℝ F (s • P) (ι Z)) -
      ∑ j ∈ Finset.range (n + 1), s ^ j * Ltc F P ι (j + 2) Z =
      s⁻¹ * (fderiv ℝ F (s • P) (ι Z) - ∑ k ∈ Finset.range (n + 1),
        s ^ (k + 1) / ↑(k + 1)! * iteratedFDeriv ℝ (k + 1 + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Ltc_succ_apply]
      field_simp
      ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hs0)]
  have hQ : 0 ≤ Λ * ‖P‖ ^ (n + 2) * ‖Z‖ := by positivity
  calc s⁻¹ * |fderiv ℝ F (s • P) (ι Z) - ∑ k ∈ Finset.range (n + 1),
        s ^ (k + 1) / ↑(k + 1)! * iteratedFDeriv ℝ (k + 1 + 1) F 0 (Fin.snoc (fun _ => P) (ι Z))|
      ≤ s⁻¹ * (s ^ (n + 2) / ↑(n + 2)! * (Λ * ‖P‖ ^ (n + 2) * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left hT (inv_pos.2 hs0).le
    _ ≤ s⁻¹ * (s ^ (n + 2) * (Λ * ‖P‖ ^ (n + 2) * ‖Z‖)) := by
        gcongr
        exact div_le_self (pow_nonneg hs0.le _)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    _ = s ^ (n + 1) * (Λ * ‖P‖ ^ (n + 2) * ‖Z‖) := by
        field_simp
        ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ} {ι ι' κ κ' : Type}

/-- `Σ |A i k|`, a bound for the entries of products. -/
def normA [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℝ) : ℝ := ∑ i, ∑ k, |A i k|

theorem normA_nonneg [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℝ) : 0 ≤ normA A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_le_normA [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℝ) (i : ι) :
    ∑ k, |A i k| ≤ normA A :=
  Finset.single_le_sum (f := fun i => ∑ k, |A i k|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem abs_mul_entry_le [Fintype ι] {ι'' : Type} [Fintype ι''] (A : Matrix ι'' ι ℝ) (M : Matrix ι ι' ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hM : ∀ k j, |M k j| ≤ B) (i : ι'') (j : ι') :
    |(A * M) i j| ≤ normA A * B := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |A i k * M k j| ≤ ∑ k, |A i k| * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM k j) (abs_nonneg _)
    _ = (∑ k, |A i k|) * B := by rw [Finset.sum_mul]
    _ ≤ normA A * B := mul_le_mul_of_nonneg_right (row_le_normA A i) hB

/-- Entries of `rexp`. -/
theorem abs_rexp_le [Fintype ι] (w : ℝ) (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ m i j, |P m i j| ≤ B) (n : Fin 3) (i : ι) (j : ι') :
    |rexp w A P n i j| ≤ (1 + |w| + w ^ 2) * (1 + normA A + normA A * normA A) * B := by
  have hA := normA_nonneg A
  have hw := abs_nonneg w
  have hw2 := sq_nonneg w
  have hAP : ∀ m i j, |(A * P m) i j| ≤ normA A * B := fun m => abs_mul_entry_le A (P m) hB (hP m)
  have hAAP : ∀ i j, |(A * (A * P 0)) i j| ≤ normA A * (normA A * B) :=
    abs_mul_entry_le A _ (mul_nonneg hA hB) (hAP 0)
  fin_cases n
  · simp only [Fin.zero_eta, rexp_0]
    refine (hP 0 i j).trans ?_
    nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hA) hB, mul_nonneg hw hB, mul_nonneg hw2 hB,
      mul_nonneg (mul_nonneg hw hA) hB, mul_nonneg (mul_nonneg hw2 hA) hB,
      mul_nonneg (mul_nonneg hw (mul_nonneg hA hA)) hB, mul_nonneg (mul_nonneg hw2 (mul_nonneg hA hA)) hB]
  · simp only [Fin.mk_one, rexp_1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := hP 1 i j
    have h2 : |w| * |(A * P 0) i j| ≤ |w| * (normA A * B) := mul_le_mul_of_nonneg_left (hAP 0 i j) hw
    nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hA) hB, mul_nonneg hw hB, mul_nonneg hw2 hB,
      mul_nonneg (mul_nonneg hw hA) hB, mul_nonneg (mul_nonneg hw2 hA) hB,
      mul_nonneg (mul_nonneg hw (mul_nonneg hA hA)) hB, mul_nonneg (mul_nonneg hw2 (mul_nonneg hA hA)) hB]
  · simp only [Fin.reduceFinMk, rexp_2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hs := abs_add_le (P 2 i j + w * (A * P 1) i j) (w ^ 2 / 2 * (A * (A * P 0)) i j)
    have hs' := abs_add_le (P 2 i j) (w * (A * P 1) i j)
    refine hs.trans ((add_le_add_left hs' _).trans ?_)
    rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg hw2]
    have h1 := hP 2 i j
    have h2 : |w| * |(A * P 1) i j| ≤ |w| * (normA A * B) := mul_le_mul_of_nonneg_left (hAP 1 i j) hw
    have h3 : w ^ 2 / 2 * |(A * (A * P 0)) i j| ≤ w ^ 2 / 2 * (normA A * (normA A * B)) :=
      mul_le_mul_of_nonneg_left (hAAP i j) (by positivity)
    nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hA) hB, mul_nonneg hw hB, mul_nonneg hw2 hB,
      mul_nonneg (mul_nonneg hw hA) hB, mul_nonneg (mul_nonneg hw2 hA) hB,
      mul_nonneg (mul_nonneg hw (mul_nonneg hA hA)) hB, mul_nonneg (mul_nonneg hw2 (mul_nonneg hA hA)) hB]

theorem rexp_mul_right [Fintype ι] [Fintype ι'] {ι'' : Type} (w : ℝ) (A : Matrix ι ι ℝ)
    (P : Fin 3 → Matrix ι ι' ℝ) (B : Matrix ι' ι'' ℝ) (n : Fin 3) :
    rexp w A P n * B = rexp w A (fun m => P m * B) n := by
  fin_cases n <;> simp [rexp_0, rexp_1, rexp_2, Matrix.add_mul, Matrix.mul_assoc]

theorem rexp_mul_left [Fintype ι] (w : ℝ) (A : Matrix ι ι ℝ) (P : Fin 3 → Matrix ι ι' ℝ) (n : Fin 3) :
    A * rexp w A P n = rexp w A (fun m => A * P m) n := by
  fin_cases n <;> simp [rexp_0, rexp_1, rexp_2, Matrix.mul_add, Matrix.mul_smul]

theorem rexp_intw [Fintype ι] [Fintype ι'] (w : ℝ) (A : Matrix ι ι ℝ) (A' : Matrix ι' ι' ℝ)
    (P : Fin 3 → Matrix ι ι' ℝ) (hP : ∀ m, A * P m = P m * A') (n : Fin 3) :
    A * rexp w A P n = rexp w A P n * A' := by
  rw [rexp_mul_left, rexp_mul_right]
  congr 1; funext m; exact hP m

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ} {ι ι' κ κ' : Type}
variable [Fintype ι] [Fintype ι'] [DecidableEq κ] [DecidableEq κ']

theorem fib_self {rest : ι → κ} {lie : ι → LieIdx N} (hF : Fib rest lie) (i : ι) (g : ι → ℝ) :
    ∑ k, (if rest i = rest k then (1 : LieEnd N) (lie i) (lie k) * g k else 0) = g i := by
  classical
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    by_cases h : rest i = rest k
    · have : lie i ≠ lie k := fun hl => hk ((hF i (lie i)).unique ⟨h.symm, hl.symm⟩ ⟨rfl, rfl⟩)
      simp [h, this]
    · simp [h]

theorem adIdx_sq_apply (X : Lie N) {rest : ι → κ} {lie : ι → LieIdx N} (hF : Fib rest lie) (i k : ι) :
    (M2.adIdx X rest lie * M2.adIdx X rest lie) i k =
      if rest i = rest k then (adMat X * adMat X) (lie i) (lie k) else 0 := by
  classical
  simp only [Matrix.mul_apply, M2.adIdx]
  by_cases h : rest i = rest k
  · rw [if_pos h]
    have := fib_sum hF i (fun l => adMat X (lie i) l * adMat X l (lie k))
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : rest i = rest j
    · rw [if_pos hj, if_pos hj, if_pos (hj.symm.trans h)]
    · rw [if_neg hj, if_neg hj, zero_mul]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : rest i = rest j
    · rw [if_pos hj, if_neg (fun h' => h (hj.trans h')), mul_zero]
    · rw [if_neg hj, zero_mul]

omit [Fintype ι'] in
/-- The Taylor coefficients of `E(tw) G_t` (the Leibniz rule). -/
theorem taylor_Eidx_mul (X : Lie N) {rest : ι → κ} {lie : ι → LieIdx N} (hF : Fib rest lie) (w : ℝ)
    (G : ℝ → Matrix ι ι' ℝ) (hG : ∀ i j, ∃ d, TD (fun t => G t i j) d) (n : Fin 3) (i : ι) (j : ι') :
    taylorCoeff n (fun t => (Eidx X rest lie (t * w) * G t) i j) =
      rexp w (M2.adIdx X rest lie) (fun m => fun i j => taylorCoeff m (fun t => G t i j)) n i j := by
  classical
  choose d hd using hG
  have hT : TD (fun t => (Eidx X rest lie (t * w) * G t) i j)
      (∑ k, if rest i = rest k then tdMul ![(1 : LieEnd N) (lie i) (lie k), w * adMat X (lie i) (lie k),
        w ^ 2 / 2 * (adMat X * adMat X) (lie i) (lie k)] (d k j) else 0) := by
    have := TD.sum Finset.univ (f := fun k t => Eidx X rest lie (t * w) i k * G t k j)
      (d := fun k => if rest i = rest k then tdMul ![(1 : LieEnd N) (lie i) (lie k), w * adMat X (lie i) (lie k),
        w ^ 2 / 2 * (adMat X * adMat X) (lie i) (lie k)] (d k j) else 0) fun k _ => by
      by_cases h : rest i = rest k
      · simp only [Eidx, if_pos h]
        exact (TD_Ead X w (lie i) (lie k)).mul (hd k j)
      · simp only [Eidx, if_neg h, zero_mul]
        have := TD.const (0 : ℝ)
        rw [show (![0, 0, 0] : Fin 3 → ℝ) = 0 by funext m; fin_cases m <;> rfl] at this
        exact this
    simpa [Matrix.mul_apply] using this
  rw [hT.taylor]
  have hdk : ∀ (m : Fin 3) k j, taylorCoeff m (fun t => G t k j) = d k j m := fun m k j => (hd k j).taylor m
  simp only [hdk]
  fin_cases n
  · simp only [Fin.zero_eta, Finset.sum_apply, rexp_0, tdMul, Matrix.cons_val_zero]
    have := fib_self hF i (fun k => d k j 0)
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  · simp only [Fin.mk_one, Finset.sum_apply, rexp_1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, M2.adIdx]
    have := fib_self hF i (fun k => d k j 1)
    rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [tdMul]
    ring
  · simp only [Fin.reduceFinMk, Finset.sum_apply, rexp_2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 := fib_self hF i (fun k => d k j 2)
    have h2 : ∀ P : Matrix ι ι' ℝ, (M2.adIdx X rest lie * (M2.adIdx X rest lie * P)) i j =
        ∑ k, if rest i = rest k then (adMat X * adMat X) (lie i) (lie k) * P k j else 0 := by
      intro P
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [adIdx_sq_apply X hF]
      split_ifs <;> simp
    rw [h2, ← h0, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M2.adIdx]
    split_ifs <;> simp [tdMul]
    ring

/-- **The covariance criterion.** -/
theorem isCovariantWith_mag (X : Lie N) {rest : ι → κ} {lie : ι → LieIdx N} {rest' : ι' → κ'}
    {lie' : ι' → LieIdx N} (hF : Fib rest lie) (F : ℝ → Pt ℤ → Pt ℤ → Matrix ι ι' ℝ) (O : TKernel ι ι')
    (hO : ∀ n y y' i j, O n y y' i j = taylorCoeff n (fun t => F t y y' i j))
    (hmag : ∀ᶠ t in 𝓝 0, ∀ y z, F t y (y + z) =
      Eidx X rest lie (t * ((y 0 : ℝ) * (z 1 : ℝ))) * F t 0 z)
    (hTD : ∀ z i j, ∃ d, TD (fun t => F t 0 z i j) d)
    (hint : ∀ᶠ t in 𝓝 0, ∀ z, M2.adIdx X rest lie * F t 0 z = F t 0 z * M2.adIdx X rest' lie')
    (hdec : ∃ c C : ℝ, 0 < c ∧ ∀ z n i j, |O n 0 z i j| ≤ C * Real.exp (-(c * pdist z 0))) :
    O.IsCovariantWith (M2.adIdx X rest lie) (M2.adIdx X rest' lie')
      (fun z => rexp (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) (M2.adIdx X rest lie) (fun n => O n 0 z)) := by
  set A := M2.adIdx X rest lie
  set A' := M2.adIdx X rest' lie'
  -- the Taylor coefficients at `y = 0` intertwine
  have hP : ∀ z m, A * O m 0 z = O m 0 z * A' := by
    intro z m
    choose d hd using hTD z
    ext i j
    have hl : TD (fun t => (A * F t 0 z) i j) (∑ k, A i k • d k j) := by
      have := TD.sum Finset.univ (f := fun k t => A i k * F t 0 z k j) (d := fun k => A i k • d k j)
        fun k _ => (hd k j).smul (A i k)
      simpa [Matrix.mul_apply] using this
    have hr : TD (fun t => (F t 0 z * A') i j) (∑ k, A' k j • d i k) := by
      have := TD.sum Finset.univ (f := fun k t => A' k j * F t 0 z i k) (d := fun k => A' k j • d i k)
        fun k _ => (hd i k).smul (A' k j)
      simpa [Matrix.mul_apply, mul_comm] using this
    have hl' := hl.congr (hint.mono fun t ht => by
      show (A * F t 0 z) i j = (F t 0 z * A') i j
      rw [ht z])
    have e1 := hl'.taylor m
    rw [hr.taylor m] at e1
    simp only [Matrix.mul_apply, hO]
    have e2 : ∀ k j, taylorCoeff (m : ℕ) (fun t => F t 0 z k j) = d k j m := fun k j => (hd k j).taylor m
    simp only [e2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    rw [← e1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine isCovariantWith_of (fun z n => rexp_intw _ _ _ _ (hP z) n) ?_ (fun y z n => ?_)
  · -- decay
    obtain ⟨c, C, hc, hC0, hC⟩ := decay_nonneg hdec
    refine ⟨c / 2, (1 + 1 + 1) * (1 + normA A + normA A * normA A) * C * YMFlow.Lib.Series.powA 4 c, by positivity,
      fun z n i j => ?_⟩
    have hz := YMFlow.Lib.Series.pdist_nonneg' z 0
    have hw : |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| ≤ (pdist z 0 : ℝ) ^ 2 := by
      rw [abs_neg, abs_div, abs_mul, abs_two]
      have h0 := YMFlow.Lib.LatticeSym.abs_le_pdist z 0
      have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z 1
      nlinarith [abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ)]
    have hb := abs_rexp_le (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) A (fun n => O n 0 z)
      (by positivity : 0 ≤ C * Real.exp (-(c * pdist z 0))) (fun m i j => hC z m i j) n i j
    refine hb.trans ?_
    have hnA := normA_nonneg A
    have hpe := YMFlow.Lib.Series.pow_exp_le 4 hc hz
    have hw2 : (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤ (pdist z 0 : ℝ) ^ 4 := by
      have := sq_abs (-((z 0 : ℝ) * (z 1 : ℝ) / 2))
      rw [← this]
      nlinarith [abs_nonneg (-((z 0 : ℝ) * (z 1 : ℝ) / 2))]
    have hpoly : 1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤
        (1 + 1 + 1) * (1 + (pdist z 0 : ℝ)) ^ 4 := by
      nlinarith [pow_le_pow_left₀ hz (show (pdist z 0 : ℝ) ≤ 1 + pdist z 0 by linarith) 2,
        pow_le_pow_left₀ hz (show (pdist z 0 : ℝ) ≤ 1 + pdist z 0 by linarith) 4,
        one_le_pow₀ (show (1 : ℝ) ≤ 1 + pdist z 0 by linarith) (n := 4),
        pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + pdist z 0 by linarith) (show 2 ≤ 4 by norm_num)]
    have hK : 0 ≤ (1 + normA A + normA A * normA A) * C := by positivity
    calc (1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2) *
          (1 + normA A + normA A * normA A) * (C * Real.exp (-(c * pdist z 0)))
        ≤ ((1 + 1 + 1) * (1 + (pdist z 0 : ℝ)) ^ 4) * (1 + normA A + normA A * normA A) *
          (C * Real.exp (-(c * pdist z 0))) := by gcongr
      _ = (1 + 1 + 1) * ((1 + normA A + normA A * normA A) * C) *
          ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c * pdist z 0))) := by ring
      _ ≤ (1 + 1 + 1) * ((1 + normA A + normA A * normA A) * C) *
          (YMFlow.Lib.Series.powA 4 c * Real.exp (-(c / 2 * pdist z 0))) := by gcongr
      _ = _ := by ring
  · -- the covariant form
    rw [rexp_rexp]
    have hw : YMFlow.Lib.OneStep.wr y z + -((z 0 : ℝ) * (z 1 : ℝ) / 2) = (y 0 : ℝ) * (z 1 : ℝ) := by simp [YMFlow.Lib.OneStep.wr]; ring
    rw [hw]
    ext i j
    rw [hO]
    have hG : ∀ i j, ∃ d, TD (fun t => F t 0 z i j) d := hTD z
    have key := taylor_Eidx_mul X hF ((y 0 : ℝ) * (z 1 : ℝ)) (fun t => F t 0 z) hG n i j
    have hO0 : (fun (m : Fin 3) => fun i j => taylorCoeff m (fun t => F t 0 z i j)) = fun m => O m 0 z := by
      funext m; ext i j; rw [hO]
    rw [hO0] at key
    rw [← key]
    -- the two functions agree near `0`
    obtain ⟨d, hd⟩ := (show ∃ d, TD (fun t => (Eidx X rest lie (t * ((y 0 : ℝ) * (z 1 : ℝ))) * F t 0 z) i j) d by
      classical
      choose d hd using hG
      exact ⟨_, by
        have := TD.sum Finset.univ (f := fun k t => Eidx X rest lie (t * ((y 0 : ℝ) * (z 1 : ℝ))) i k * F t 0 z k j)
          (d := fun k => if rest i = rest k then tdMul ![(1 : LieEnd N) (lie i) (lie k),
            ((y 0 : ℝ) * (z 1 : ℝ)) * adMat X (lie i) (lie k),
            ((y 0 : ℝ) * (z 1 : ℝ)) ^ 2 / 2 * (adMat X * adMat X) (lie i) (lie k)] (d k j) else 0) fun k _ => by
          by_cases h : rest i = rest k
          · simp only [Eidx, if_pos h]
            exact (TD_Ead X _ (lie i) (lie k)).mul (hd k j)
          · simp only [Eidx, if_neg h, zero_mul]
            have := TD.const (0 : ℝ)
            rw [show (![0, 0, 0] : Fin 3 → ℝ) = 0 by funext m; fin_cases m <;> rfl] at this
            exact this
        simpa [Matrix.mul_apply] using this⟩)
    have hd' := hd.congr (g := fun t => F t y (y + z) i j) (hmag.mono fun t ht => by
      show _ = F t y (y + z) i j
      rw [ht y z])
    rw [hd'.taylor, hd.taylor]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Faà di Bruno's bound at a point.** -/
theorem norm_iteratedFDeriv_comp_le_at {g : F → G} {f : E → F} {n : ℕ} {x : E}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨t, htu, hto, hxt⟩ := mem_nhds_iff.1 hu
  obtain ⟨v, hv, hfv⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨s', hsv, hso', hxs'⟩ := mem_nhds_iff.1 hv
  have hfc : ContinuousOn f s' := (hfv.mono hsv).continuousOn
  set s := s' ∩ f ⁻¹' t with hs
  have hso : IsOpen s := hfc.isOpen_inter_preimage hso' hto
  have hxs : x ∈ s := ⟨hxs', hxt⟩
  have h := norm_iteratedFDerivWithin_comp_le (hgu.mono htu) ((hfv.mono hsv).mono inter_subset_left) le_rfl
    hto.uniqueDiffOn hso.uniqueDiffOn (fun y hy => hy.2) hxs (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hto hxt]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hso hxs]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hso hxs] at h

/-- The iterated derivative of a composition with a linear map on the right, at a point. -/
theorem iteratedFDeriv_comp_right_at (g : G →L[ℝ] E) {f : E → F} {n : ℕ} {x : G}
    (hf : ContDiffAt ℝ n f (g x)) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv ℝ i (f ∘ g) x = (iteratedFDeriv ℝ i f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨t, htu, hto, hxt⟩ := mem_nhds_iff.1 hu
  have hpo : IsOpen (g ⁻¹' t) := hto.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right (hfu.mono htu) hto.uniqueDiffOn hpo.uniqueDiffOn hxt
    (by exact_mod_cast hi)
  rwa [iteratedFDerivWithin_of_isOpen i hpo hxt, iteratedFDerivWithin_of_isOpen i hto hxt] at h

theorem norm_iteratedFDeriv_comp_right_le (g : G →L[ℝ] E) (hg : ‖g‖ ≤ 1) {f : E → F} {n : ℕ} {x : G}
    (hf : ContDiffAt ℝ n f (g x)) {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ := by
  rw [iteratedFDeriv_comp_right_at g hf hi]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _ : Fin i, ‖g‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg g) fun _ _ => hg
  calc ‖iteratedFDeriv ℝ i f (g x)‖ * ∏ _ : Fin i, ‖g‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- `‖D^k (D^m f)‖ = ‖D^{k+m} f‖`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (x : E) : ∀ m k : ℕ,
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m f) x‖ = ‖iteratedFDeriv ℝ (k + m) f x‖
  | 0, k => by
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, add_zero]
  | m + 1, k => by
    have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
      (fderiv ℝ (iteratedFDeriv ℝ m f)) x k
    rw [iteratedFDeriv_succ_eq_comp_left]
    refine h.trans ?_
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_iteratedFDeriv f x m (k + 1),
      show k + 1 + m = k + (m + 1) by omega]

/-- Applying a family of multilinear maps to fixed vectors. -/
theorem norm_iteratedFDeriv_apply_le {m k : ℕ} {T : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => F) ℝ}
    {x : E} (hT : ContDiffAt ℝ k T x) (β : Fin m → F) :
    ‖iteratedFDeriv ℝ k (fun y => T y β) x‖ ≤ (∏ i, ‖β i‖) * ‖iteratedFDeriv ℝ k T x‖ := by
  set A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) ℝ β with hA
  have hAn : ‖A‖ ≤ ∏ i, ‖β i‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun i _ => norm_nonneg _) fun T => ?_
    rw [hA, ContinuousMultilinearMap.apply_apply, mul_comm]
    exact T.le_opNorm β
  have e : (fun y => T y β) = A ∘ T := rfl
  rw [e]
  refine (A.norm_iteratedFDeriv_comp_left hT le_rfl).trans ?_
  gcongr

theorem contDiffAt_apply {m k : ℕ} {T : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => F) ℝ}
    {x : E} (hT : ContDiffAt ℝ k T x) (β : Fin m → F) : ContDiffAt ℝ k (fun y => T y β) x :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => F) ℝ β).contDiff.contDiffAt).comp x hT

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter Set
open YMFlow
variable {N : ℕ}

/-- `jet_bound` for all orders `≤ K` at once. -/
theorem jet_le (K : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (a₀ : S → Lie N), ‖a₀‖ < δ →
        ContDiffAt ℝ K (Gc f S U₀) (0, a₀) ∧ ∀ j ≤ K,
        ‖iteratedFDeriv ℝ j (Gc f S U₀) (0, a₀)‖ ≤
          C * (1 + (S.card : ℝ)) ^ K *
            ∑ i ∈ Finset.range (K + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ := by
  have h := fun j : ℕ => jet_bound (N := N) j
  choose δ C hδ hC hb using h
  set δm : ℝ := (Finset.range (K + 1)).inf' (by simp) δ with hδm
  have hδm0 : 0 < δm := (Finset.lt_inf'_iff _).2 fun j _ => hδ j
  have hδle : ∀ j ≤ K, δm ≤ δ j := fun j hj => Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  set Cm : ℝ := ∑ j ∈ Finset.range (K + 1), C j with hCm
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun j _ => hC j
  have hCle : ∀ j ≤ K, C j ≤ Cm := fun j hj =>
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_range.2 (by omega))
  refine ⟨δm, Cm, hδm0, hCm0, fun S f hd hf U₀ a₀ ha₀ => ⟨?_, fun j hj => ?_⟩⟩
  · exact (hb K S f hd hf U₀ a₀ (ha₀.trans_le (hδle K le_rfl))).1
  · have h1 := (hb j S f hd hf U₀ a₀ (ha₀.trans_le (hδle j hj))).2
    refine h1.trans ?_
    have hS : (1 : ℝ) ≤ 1 + S.card := by linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
    have hsum : ∑ i ∈ Finset.range (j + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ ≤
        ∑ i ∈ Finset.range (K + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun i _ _ => norm_nonneg (derivX f S (expMul (extendZero S a₀) U₀) i)
    have hp : (1 + (S.card : ℝ)) ^ j ≤ (1 + (S.card : ℝ)) ^ K := pow_le_pow_right₀ hS hj
    have h0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg (derivX f S (expMul (extendZero S a₀) U₀) i)
    calc C j * (1 + (S.card : ℝ)) ^ j * ∑ i ∈ Finset.range (j + 1), ‖derivX f S (expMul (extendZero S a₀) U₀) i‖
        ≤ Cm * (1 + (S.card : ℝ)) ^ K * ∑ i ∈ Finset.range (K + 1),
            ‖derivX f S (expMul (extendZero S a₀) U₀) i‖ := by
          gcongr
          exact hCle j hj

/-- `D^m Gc(0, v)[β]`. -/
def phiT (f : Field ℤ (SU N) → ℝ) (S : Finset (Link ℤ)) (U₀ : Field ℤ (SU N)) {m : ℕ}
    (β : Fin m → (S → Lie N) × (S → Lie N)) (v : S → Lie N) : ℝ :=
  iteratedFDeriv ℝ m (Gc f S U₀) (0, v) β

/-- `v ↦ (0, v)`. -/
def inrL_CriticalField (S : Finset (Link ℤ)) : (S → Lie N) →L[ℝ] (S → Lie N) × (S → Lie N) :=
  ContinuousLinearMap.inr ℝ _ _

theorem inrL_apply (S : Finset (Link ℤ)) (v : S → Lie N) : YMFlow.Lib.Taylor.inrL_CriticalField S v = (0, v) := rfl

theorem norm_inrL_le (S : Finset (Link ℤ)) : ‖YMFlow.Lib.Taylor.inrL_CriticalField (N := N) S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [inrL_apply, one_mul, Prod.norm_def, norm_zero]
  exact max_le (norm_nonneg v) le_rfl

/-- **The derivatives of one term.** -/
theorem phiT_bound (m k : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ (S : Finset (Link ℤ)) (f : Field ℤ (SU N) → ℝ), DependsOn f (S : Set (Link ℤ)) →
      IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f S → ∀ (U₀ : Field ℤ (SU N)) (β : Fin m → (S → Lie N) × (S → Lie N))
        (v₀ : S → Lie N), ‖v₀‖ < δ →
        ContDiffAt ℝ k (phiT f S U₀ β) v₀ ∧
        ‖iteratedFDeriv ℝ k (phiT f S U₀ β) v₀‖ ≤
          C * (1 + (S.card : ℝ)) ^ (m + k) *
            (∑ i ∈ Finset.range (m + k + 1), ‖derivX f S (expMul (extendZero S v₀) U₀) i‖) *
              ∏ i, ‖β i‖ := by
  obtain ⟨δ, C, hδ, hC, h⟩ := jet_le (N := N) (m + k)
  refine ⟨δ, C, hδ, hC, fun S f hd hf U₀ β v₀ hv₀ => ?_⟩
  obtain ⟨hca, hb⟩ := h S f hd hf U₀ v₀ hv₀
  have hD : ContDiffAt ℝ k (iteratedFDeriv ℝ m (Gc f S U₀)) (YMFlow.Lib.Taylor.inrL_CriticalField S v₀) :=
    hca.iteratedFDeriv_right (by push_cast; rw [add_comm])
  have hD' : ContDiffAt ℝ k (iteratedFDeriv ℝ m (Gc f S U₀) ∘ YMFlow.Lib.Taylor.inrL_CriticalField S) v₀ :=
    hD.comp v₀ (YMFlow.Lib.Taylor.inrL_CriticalField S).contDiff.contDiffAt
  refine ⟨contDiffAt_apply hD' β, ?_⟩
  set Bd : ℝ := C * (1 + (S.card : ℝ)) ^ (m + k) *
    ∑ i ∈ Finset.range (m + k + 1), ‖derivX f S (expMul (extendZero S v₀) U₀) i‖ with hBd
  have h2 : ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ m (Gc f S U₀) ∘ YMFlow.Lib.Taylor.inrL_CriticalField S) v₀‖ ≤ Bd := by
    refine (norm_iteratedFDeriv_comp_right_le (YMFlow.Lib.Taylor.inrL_CriticalField S) (norm_inrL_le S) hD le_rfl).trans ?_
    rw [norm_iteratedFDeriv_iteratedFDeriv]
    exact hb (k + m) (by omega)
  have h3 := norm_iteratedFDeriv_apply_le hD' β
  have hP : 0 ≤ ∏ i, ‖β i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  calc ‖iteratedFDeriv ℝ k (phiT f S U₀ β) v₀‖ ≤ (∏ i, ‖β i‖) * Bd := h3.trans (by gcongr)
    _ = _ := by rw [hBd]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]

/-- A transition density `p = e^{-τ}`, regular in the coarse field, between two positive constants. -/
structure Trans (p τ : X → (ι → SU N) → ℝ) : Prop where
  regp : RegFam p
  regτ : RegFam τ
  meas : ∀ V, Measurable fun x => p x V
  bdd : ∃ c A : ℝ, 0 < c ∧ ∀ x V, c ≤ p x V ∧ p x V ≤ A
  hexp : ∀ x V, p x V = Real.exp (-τ x V)

/-- The law `ν` with the density `p(·, V)`, normalised (the body of `Flow.lawGiven`). -/
def tilt (ν : Measure X) (p : X → (ι → SU N) → ℝ) (V : ι → SU N) : Measure X :=
  ((ν.withDensity fun x => ENNReal.ofReal (p x V)) Set.univ)⁻¹ •
    ν.withDensity fun x => ENNReal.ofReal (p x V)

/-- The normaliser `∫ p(x, V) dν(x)`. -/
def ZZ (ν : Measure X) (p : X → (ι → SU N) → ℝ) (V : ι → SU N) : ℝ := ∫ x, p x V ∂ν

/-- The covariance for a probability measure, expanded. -/
theorem cov_expand {μ : Measure X} [IsProbabilityMeasure μ] {G s : X → ℝ} (hG : Integrable G μ)
    (hs : Integrable s μ) (hGs : Integrable (fun x => G x * s x) μ) :
    ∫ x, (G x - ∫ y, G y ∂μ) * (s x - ∫ y, s y ∂μ) ∂μ =
      ∫ x, G x * s x ∂μ - (∫ x, G x ∂μ) * ∫ x, s x ∂μ := by
  set a := ∫ y, G y ∂μ with ha
  set b := ∫ y, s y ∂μ with hb
  have i1 : Integrable (fun x => b * G x) μ := hG.const_mul b
  have i2 : Integrable (fun x => a * s x) μ := hs.const_mul a
  have i3 : Integrable (fun x => G x * s x - b * G x) μ := hGs.sub i1
  have i4 : Integrable (fun x => a * s x - a * b) μ := i2.sub (integrable_const _)
  have e : (fun x => (G x - a) * (s x - b)) = fun x => (G x * s x - b * G x) - (a * s x - a * b) := by
    funext x; ring
  rw [e, integral_sub i3 i4, integral_sub hGs i1, integral_sub i2 (integrable_const _),
    integral_const_mul, integral_const_mul, ← ha, ← hb]
  simp
  ring

theorem integral_tilt_aux {ν : Measure X} {f g : X → ℝ}
    (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x ∂(ν.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, f x * g x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.Trans

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]
variable {p τ : X → (ι → SU N) → ℝ} (h : Trans p τ) {ν : Measure X} [IsProbabilityMeasure ν]
include h

theorem pos (x : X) (V : ι → SU N) : 0 < p x V := by rw [h.hexp]; exact Real.exp_pos _

theorem integrable (V : ι → SU N) : Integrable (fun x => p x V) ν := by
  obtain ⟨c, A, _, hb⟩ := h.bdd
  exact Integrable.of_bound (h.meas V).aestronglyMeasurable A (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (h.pos x V)]; exact (hb x V).2)

theorem ZZ_pos (V : ι → SU N) : 0 < ZZ ν p V := by
  obtain ⟨c, A, hc, hb⟩ := h.bdd
  have := integral_mono (integrable_const c) (h.integrable (ν := ν) V) fun x => (hb x V).1
  simp only [integral_const, probReal_univ, one_smul] at this
  exact hc.trans_le this

theorem mass (V : ι → SU N) :
    (ν.withDensity fun x => ENNReal.ofReal (p x V)) Set.univ = ENNReal.ofReal (ZZ ν p V) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ZZ,
    ofReal_integral_eq_lintegral_ofReal (h.integrable V)
      (Eventually.of_forall fun x => (h.pos x V).le)]

theorem isProb (V : ι → SU N) : IsProbabilityMeasure (tilt ν p V) := by
  refine ⟨?_⟩
  unfold tilt
  rw [Measure.smul_apply, h.mass, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (h.ZZ_pos V)).ne' ENNReal.ofReal_ne_top

theorem integral_tilt (V : ι → SU N) (f : X → ℝ) :
    ∫ x, f x ∂(tilt ν p V) = (ZZ ν p V)⁻¹ * ∫ x, f x * p x V ∂ν := by
  have e := integral_tilt_aux (ν := ν) (f := f) (h.meas V) fun x => (h.pos x V).le
  unfold tilt
  rw [integral_smul_measure, h.mass, e,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (h.ZZ_pos V).le, smul_eq_mul]

theorem integrable_of_tilt (V : ι → SU N) {G : X → ℝ} (hG : Integrable G (tilt ν p V)) :
    Integrable G ν := by
  obtain ⟨c, A, hc, hb⟩ := h.bdd
  unfold tilt at hG
  rw [integrable_smul_measure
    (by rw [h.mass]; exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (by rw [h.mass]; exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (h.ZZ_pos V)).ne'),
    integrable_withDensity_iff_integrable_smul' (h.meas V).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hG
  have h1 := hG.mul_bdd (c := c⁻¹) (g := fun x => (p x V)⁻¹)
    (h.meas V).inv.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (h.pos x V))]
      exact inv_anti₀ hc (hb x V).1)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  have := (h.pos x V).ne'
  simp only [ENNReal.toReal_ofReal (h.pos x V).le, smul_eq_mul]
  field_simp

theorem vDeriv_p (x : X) (V : ι → SU N) (B : ι → Lie N) :
    HS.vDeriv (p x) V B = -HS.vDeriv (τ x) V B * p x V := by
  rw [show p x = fun V => Real.exp (-τ x V) from funext (h.hexp x)]
  exact vDeriv_exp_neg (contDiff_curve (h.regτ.smooth x V) B)

theorem vHess_p (x : X) (V : ι → SU N) (B : ι → Lie N) :
    HS.vHess (p x) V B = (HS.vDeriv (τ x) V B ^ 2 - HS.vHess (τ x) V B) * p x V := by
  rw [show p x = fun V => Real.exp (-τ x V) from funext (h.hexp x)]
  exact vHess_exp_neg (contDiff_curve (h.regτ.smooth x V) B)

theorem measτ (V : ι → SU N) : Measurable fun x => τ x V := by
  have e : (fun x => τ x V) = fun x => -Real.log (p x V) := by
    funext x; rw [h.hexp, Real.log_exp, neg_neg]
  rw [e]
  exact (Real.measurable_log.comp (h.meas V)).neg

omit [IsProbabilityMeasure ν] in
/-- `d/dt ∫ G p(·, e^{tB}V) dν = -∫ G ∂_Bτ p dν` at every `t`. -/
theorem hasDerivAt_num {G : X → ℝ} (hG : Integrable G ν) (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, G x * p x (HS.expMul (t • B) V) ∂ν)
      (∫ x, G x * HS.vDeriv (p x) (HS.expMul (t • B) V) B ∂ν) t := by
  obtain ⟨c, A, _, hb⟩ := h.bdd
  obtain ⟨C, _, hC⟩ := h.regp.deriv_bounds
  exact hasDerivAt_integral_mul hG (q := fun x t => p x (HS.expMul (t • B) V))
    (q' := fun x t => HS.vDeriv (p x) (HS.expMul (t • B) V) B) (fun t => h.meas _)
    (fun t => h.regp.measurable_vDeriv h.meas _ B)
    (fun x t => hasDerivAt_curve (contDiff_curve (h.regp.smooth x V) B) t)
    (fun x t => by rw [abs_of_pos (h.pos _ _)]; exact (hb _ _).2) (fun x t => (hC _ _ _).1) t

theorem hasDerivAt_num2 (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, HS.vDeriv (p x) (HS.expMul (t • B) V) B ∂ν)
      (∫ x, HS.vHess (p x) (HS.expMul (t • B) V) B ∂ν) t := by
  obtain ⟨C, _, hC⟩ := h.regp.deriv_bounds
  have := hasDerivAt_integral_mul (integrable_const (1 : ℝ) (μ := ν))
    (q := fun x t => HS.vDeriv (p x) (HS.expMul (t • B) V) B)
    (q' := fun x t => HS.vHess (p x) (HS.expMul (t • B) V) B)
    (fun t => h.regp.measurable_vDeriv h.meas _ B)
    (fun t => h.regp.measurable_vHess h.meas _ B)
    (fun x t => hasDerivAt_curve2 (contDiff_curve (h.regp.smooth x V) B) t)
    (fun x t => (hC _ _ _).1) (fun x t => (hC _ _ _).2) t
  simpa only [one_mul] using this

theorem hasDerivAt_ZZ (V : ι → SU N) (B : ι → Lie N) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ZZ ν p (HS.expMul (t • B) V))
      (∫ x, HS.vDeriv (p x) (HS.expMul (t • B) V) B ∂ν) t := by
  have := h.hasDerivAt_num (integrable_const (1 : ℝ) (μ := ν)) V B t
  simp only [one_mul] at this
  exact this

end YMFlow.Lib.Taylor.Trans

namespace YMFlow.Lib.Taylor.Trans

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]
variable {p τ : X → (ι → SU N) → ℝ} (h : Trans p τ) {ν : Measure X} [IsProbabilityMeasure ν]
include h
variable (V : ι → SU N) (B : ι → Lie N)

theorem bound_score : ∃ C : ℝ, ∀ x, |HS.vDeriv (τ x) V B| ≤ C ∧ |HS.vHess (τ x) V B| ≤ C := by
  obtain ⟨C, _, hC⟩ := h.regτ.deriv_bounds
  exact ⟨max (C * Real.sqrt (HS.vNormSq B)) (C * HS.vNormSq B), fun x =>
    ⟨(hC x V B).1.trans (le_max_left _ _), (hC x V B).2.trans (le_max_right _ _)⟩⟩

theorem memLp_score {μ : Measure X} [IsFiniteMeasure μ] {q : ℝ≥0∞} :
    MemLp (fun x => HS.vDeriv (τ x) V B) q μ := by
  obtain ⟨C, hC⟩ := h.bound_score V B
  exact MemLp.of_bound (h.regτ.measurable_vDeriv h.measτ V B).aestronglyMeasurable C
    (Eventually.of_forall fun x => (hC x).1)

theorem integrable_hess {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable (fun x => HS.vHess (τ x) V B) μ := by
  obtain ⟨C, hC⟩ := h.bound_score V B
  exact Integrable.of_bound (h.regτ.measurable_vHess h.measτ V B).aestronglyMeasurable C
    (Eventually.of_forall fun x => (hC x).2)

theorem integrable_mul_score {μ : Measure X} {G : X → ℝ} (hG : Integrable G μ) :
    Integrable (fun x => G x * HS.vDeriv (τ x) V B) μ := by
  obtain ⟨C, hC⟩ := h.bound_score V B
  exact hG.mul_bdd (h.regτ.measurable_vDeriv h.measτ V B).aestronglyMeasurable
    (Eventually.of_forall fun x => (hC x).1)

/-- The derivative of `E_{V_t}[G]` at `t = 0` is `-cov_V[G, ∂_Bτ]`. -/
theorem hasDerivAt_tilt {G : X → ℝ} (hG : Integrable G (tilt ν p V)) :
    HasDerivAt (fun t : ℝ => ∫ x, G x ∂(tilt ν p (HS.expMul (t • B) V)))
      (-∫ x, (G x - ∫ y, G y ∂(tilt ν p V)) *
        (HS.vDeriv (τ x) V B - ∫ y, HS.vDeriv (τ y) V B ∂(tilt ν p V)) ∂(tilt ν p V)) 0 := by
  haveI := h.isProb (ν := ν) V
  have hGν := h.integrable_of_tilt V hG
  have hZ := (h.ZZ_pos (ν := ν) V).ne'
  rw [cov_expand hG ((h.memLp_score V B).integrable le_rfl) (h.integrable_mul_score V B hG)]
  simp only [h.integral_tilt]
  have h1 := h.hasDerivAt_num hGν V B 0
  have h2 := h.hasDerivAt_ZZ (ν := ν) V B 0
  have h3 := (h2.inv (by simpa only [zero_smul, YMFlow.Lib.SUChart.expMul_zero] using hZ)).mul h1
  simp only [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at h3
  refine h3.congr_deriv ?_
  have e1 : ∫ x, HS.vDeriv (p x) V B ∂ν = -∫ x, HS.vDeriv (τ x) V B * p x V ∂ν := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [h.vDeriv_p]; ring)
  have e2 : ∫ x, G x * HS.vDeriv (p x) V B ∂ν = -∫ x, G x * HS.vDeriv (τ x) V B * p x V ∂ν := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [h.vDeriv_p]; ring)
  simp only [Pi.inv_apply, zero_smul, YMFlow.Lib.SUChart.expMul_zero]
  rw [e1, e2]
  field_simp
  ring

/-- `Hess H = E_V[Hess τ] - var_V[∂_Bτ]` for `e^{-H} = ∫ p dν`. -/
theorem vHess_energy {H : (ι → SU N) → ℝ} (hH : ∀ V, Real.exp (-H V) = ZZ ν p V)
    (hs : ContDiff ℝ ∞ (fun a : ι → Lie N => H (HS.expMul a V))) :
    HS.vHess H V B = ∫ x, HS.vHess (τ x) V B ∂(tilt ν p V) -
      ∫ x, (HS.vDeriv (τ x) V B - ∫ y, HS.vDeriv (τ y) V B ∂(tilt ν p V)) ^ 2 ∂(tilt ν p V) := by
  haveI := h.isProb (ν := ν) V
  have hZ := h.ZZ_pos (ν := ν) V
  have hZf : (fun V => Real.exp (-H V)) = ZZ ν p := funext hH
  have hc := contDiff_curve hs B
  have d1 := vDeriv_exp_neg hc
  have d2 := vHess_exp_neg hc
  rw [hZf, hH V] at d1 d2
  have z1 : HS.vDeriv (ZZ ν p) V B = ∫ x, HS.vDeriv (p x) V B ∂ν := by
    have := (h.hasDerivAt_ZZ (ν := ν) V B 0).deriv
    rw [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at this
    exact this
  have z2 : HS.vHess (ZZ ν p) V B = ∫ x, HS.vHess (p x) V B ∂ν := by
    have := vHess_of_hasDerivAt (h.hasDerivAt_ZZ (ν := ν) V B) (h.hasDerivAt_num2 V B 0)
    rw [zero_smul, YMFlow.Lib.SUChart.expMul_zero] at this
    exact this
  have hs1 : Integrable (fun x => HS.vDeriv (τ x) V B) (tilt ν p V) :=
    (h.memLp_score V B).integrable le_rfl
  have hs2 := h.integrable_mul_score V B hs1
  have hv := cov_expand hs1 hs1 hs2
  have mul_tilt : ∀ f : X → ℝ, ∫ x, f x * p x V ∂ν = ZZ ν p V * ∫ x, f x ∂(tilt ν p V) := fun f => by
    rw [h.integral_tilt, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  have e1 : ∫ x, HS.vDeriv (p x) V B ∂ν =
      -(ZZ ν p V * ∫ x, HS.vDeriv (τ x) V B ∂(tilt ν p V)) := by
    rw [← mul_tilt, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h.vDeriv_p]; ring)
  have e2 : ∫ x, HS.vHess (p x) V B ∂ν = ZZ ν p V *
      (∫ x, HS.vDeriv (τ x) V B * HS.vDeriv (τ x) V B ∂(tilt ν p V) -
        ∫ x, HS.vHess (τ x) V B ∂(tilt ν p V)) := by
    rw [← integral_sub hs2 (h.integrable_hess V B), ← mul_tilt]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [h.vHess_p]; ring)
  rw [z1, e1] at d1
  rw [z2, e2] at d2
  simp only [pow_two]
  rw [hv]
  have f1 : HS.vDeriv H V B = ∫ x, HS.vDeriv (τ x) V B ∂(tilt ν p V) :=
    mul_left_cancel₀ hZ.ne' (by linarith)
  have f2 : HS.vDeriv H V B ^ 2 - HS.vHess H V B =
      ∫ x, HS.vDeriv (τ x) V B * HS.vDeriv (τ x) V B ∂(tilt ν p V) -
        ∫ x, HS.vHess (τ x) V B ∂(tilt ν p V) := mul_left_cancel₀ hZ.ne' (by linarith)
  rw [f1] at f2
  linarith

end YMFlow.Lib.Taylor.Trans

namespace YMFlow.Lib.Taylor

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]

/-- The laws `μ_V` are laws of the subsection, if `ν` has a density `e^{-H}`, `H` continuous. -/
theorem isLaw_tilt {κ : Type} [Fintype κ] {p τ : (κ → SU N) → (ι → SU N) → ℝ} (h : Trans p τ)
    {ν : Measure (κ → SU N)} [IsProbabilityMeasure ν] {H : (κ → SU N) → ℝ} (hH : Continuous H)
    (hν : ν = (HS.haar κ N).withDensity fun U => ENNReal.ofReal (Real.exp (-H U)))
    (V : ι → SU N) : HS.IsLaw (tilt ν p V) := by
  refine ⟨h.isProb V, ?_⟩
  obtain ⟨c, A, hc, hb⟩ := h.bdd
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hZ := h.ZZ_pos (ν := ν) V
  have hm1 : Measurable fun U => Real.exp (-H U) := Real.measurable_exp.comp hH.measurable.neg
  refine ⟨fun U => (ZZ ν p V)⁻¹ * (Real.exp (-H U) * p U V),
    (ZZ ν p V)⁻¹ * (Real.exp (-M) * c), (ZZ ν p V)⁻¹ * (Real.exp M * A), by positivity,
    (hm1.mul (h.meas V)).const_mul _, fun U => ?_, ?_⟩
  · have h1 := abs_le.1 (hM U (Set.mem_univ _))
    have h2 := hb U V
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2.1 hc.le
        (Real.exp_pos _).le) (inv_nonneg.2 hZ.le),
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2.2
        (h.pos U V).le (Real.exp_pos _).le) (inv_nonneg.2 hZ.le)⟩
  · have e1 : (fun U => ENNReal.ofReal ((ZZ ν p V)⁻¹ * (Real.exp (-H U) * p U V))) =
        (ENNReal.ofReal (ZZ ν p V))⁻¹ • ((fun U => ENNReal.ofReal (Real.exp (-H U))) *
          fun U => ENNReal.ofReal (p U V)) := by
      funext U
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_inv_of_pos hZ]
    rw [e1, withDensity_smul _ (hm1.ennreal_ofReal.mul (h.meas V).ennreal_ofReal),
      withDensity_mul _ hm1.ennreal_ofReal (h.meas V).ennreal_ofReal, ← hν]
    unfold tilt
    rw [h.mass]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem evalFin_sum_smul {l : ℕ} {ι : Type} (s : Finset ι) (r : ι → ℝ) (F : ι → Form N l)
    (A : Fin l → (Link ℤ →₀ Lie N)) :
    (∑ i ∈ s, r i • F i).evalFin A = ∑ i ∈ s, r i * (F i).evalFin A := by
  unfold Form.evalFin
  simp only [Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- `(l!)⁻¹ D^lW'_h(1)(B, …, B)` (zero for `l = 0` and for `h > q`). -/
def Ecoef {q : ℕ} (W' : Fin (q + 1) → LocalAction N c Cj) (B : Link ℤ →₀ Lie N) (h l : ℕ) : ℝ :=
  (l.factorial : ℝ)⁻¹ * (actionForms W' h l).evalFin (fun _ => B)

theorem Ecoef_zero_right {q : ℕ} (W' : Fin (q + 1) → LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    (h : ℕ) : Ecoef W' B h 0 = 0 := by
  simp [Ecoef, actionForms, YMFlow.Lib.Series.evalFin_zero]

theorem Ecoef_of_lt {q : ℕ} (W' : Fin (q + 1) → LocalAction N c Cj) (B : Link ℤ →₀ Lie N)
    {h : ℕ} (hh : q < h) (l : ℕ) : Ecoef W' B h l = 0 := by
  have : ¬ h < q + 1 := by omega
  simp [Ecoef, actionForms, this, YMFlow.Lib.Series.evalFin_zero]

/-- `Σ_{l ≤ n} [A + l = n] f l = [A ≤ n] f (n - A)`. -/
theorem sum_range_add_eq (n A : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.range (n + 1), (if A + l = n then f l else 0) =
      if A ≤ n then f (n - A) else 0 := by
  split_ifs with hA
  · rw [Finset.sum_eq_single (n - A)]
    · rw [if_pos (by omega)]
    · intro l _ hl
      exact if_neg (by omega)
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · exact Finset.sum_eq_zero fun l _ => if_neg (by omega)

end YMFlow.Lib.Taylor
