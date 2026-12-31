module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Exp.MatrixDomain.Geometry
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Exp.Precision.Precision
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# RestrictedMatrixWalkDomain (L1244–L1248, L1598–L1634)

The nonnegative matrices retain the distance weight on each link. The ordinary
precision links use the local parent chord estimate; the residual links use the
unit-spin chord bound.
-/

public section

namespace SigmaModel.ExpMatrixDomain

open scoped Matrix

private structure Envelope {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (a : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ a
  col : ∀ j, ∑ i, A i j ≤ a

variable {ι : Type} [Fintype ι]

private theorem Envelope.weaken {A : Matrix ι ι ℝ} {a b : ℝ} (h : Envelope A a)
    (hab : a ≤ b) : Envelope A b :=
  ⟨h.nonneg, fun i => (h.row i).trans hab, fun j => (h.col j).trans hab⟩

private theorem Envelope.mul {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : Envelope A a) (hB : Envelope B b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Envelope (A * B) (a * b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.nonneg _ _) (hB.nonneg _ _)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ k, A i k * b := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hB.row k) (hA.nonneg _ _)
      _ = (∑ k, A i k) * b := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.row i) hb
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    calc
      _ ≤ ∑ k, a * B k j := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hA.col k) (hB.nonneg _ _)
      _ = a * ∑ k, B k j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB.col j) ha

private theorem Envelope.dominate {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : Envelope A a) (hb : 0 ≤ b) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, B i j ≤ A i j * b) : Envelope B (a * b) := by
  refine ⟨hB, fun i => ?_, fun j => ?_⟩
  · calc
      _ ≤ ∑ j, A i j * b := Finset.sum_le_sum fun j _ => hAB i j
      _ = (∑ j, A i j) * b := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.row i) hb
  · calc
      _ ≤ ∑ i, A i j * b := Finset.sum_le_sum fun i _ => hAB i j
      _ = (∑ i, A i j) * b := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.col j) hb

variable [DecidableEq ι]

private theorem Envelope.neumann {A U : Matrix ι ι ℝ} {a ε : ℝ}
    (hA : Envelope A a) (hU : Envelope U ε) (ha : 0 ≤ a) (hε : 0 ≤ ε) (k : ℕ) :
    Envelope (U ^ k * A) (a * ε ^ k) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ, ← mul_assoc]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      hU.mul ih hε (mul_nonneg ha (pow_nonneg hε _))

private theorem Envelope.summable_neumann {A U : Matrix ι ι ℝ} {a ε : ℝ}
    (hA : Envelope A a) (hU : Envelope U ε) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε' : ε < 1)
    (i j : ι) : Summable fun k : ℕ => (U ^ k * A) i j := by
  apply Summable.of_nonneg_of_le (fun k => (hA.neumann hU ha hε k).nonneg i j) _
    ((summable_geometric_of_lt_one hε hε').mul_left a)
  intro k
  have h := hA.neumann hU ha hε k
  exact (Finset.single_le_sum (fun l _ => h.nonneg i l) (Finset.mem_univ j)).trans (h.row i)

omit [DecidableEq ι] in
private theorem weighted_envelope (d : ι → ι → ℝ) (D : Matrix ι ι ℝ) {B K a : ℝ}
    (hB : 0 < B) (hBK : B ≤ K) (hd : ∀ x y, 0 ≤ d x y)
    (h : Bg.KernelBound d B⁻¹ D a a) :
    Envelope (Matrix.of fun x y => |D x y| * Real.exp (d x y / K)) a := by
  have hentry (x y : ι) :
      |D x y| * Real.exp (d x y / K) ≤ Real.exp (B⁻¹ * d x y) * ‖D x y‖ := by
    rw [Real.norm_eq_abs, mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv, mul_comm (B⁻¹)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hB hBK) (hd _ _)
  refine ⟨fun x y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le, ?_, ?_⟩
  · intro x
    have hx := (h.1 x).2
    rw [tsum_fintype] at hx
    exact (Finset.sum_le_sum fun y _ => hentry x y).trans hx
  · intro y
    have hy := (h.2 y).2
    rw [tsum_fintype] at hy
    exact (Finset.sum_le_sum fun x _ => hentry x y).trans hy

omit [DecidableEq ι] in
private theorem chord_envelopes {A : Matrix ι ι ℝ} {a q : ℝ} (hA : Envelope A a)
    (d : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ d i j) (hq : 0 ≤ q)
    (h : ∀ i j, A i j ≠ 0 → d i j ≤ q) :
    Envelope (Matrix.of fun i j => A i j / 2 * d i j ^ 2) (a * (q ^ 2 / 2)) ∧
      Envelope (Matrix.of fun i j => A i j * d i j) (a * q) := by
  constructor
  · refine hA.dominate (by positivity) (fun i j =>
      mul_nonneg (div_nonneg (hA.nonneg _ _) (by norm_num)) (sq_nonneg _)) ?_
    intro i j
    rw [Matrix.of_apply]
    by_cases hz : A i j = 0
    · simp [hz]
    rw [show A i j / 2 * d i j ^ 2 = A i j * (d i j ^ 2 / 2) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hd _ _) (h i j hz) _) (by norm_num))
      (hA.nonneg _ _)
  · refine hA.dominate hq (fun i j => mul_nonneg (hA.nonneg _ _) (hd _ _)) ?_
    intro i j
    rw [Matrix.of_apply]
    by_cases hz : A i j = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (h i j hz) (hA.nonneg _ _)

private theorem budget {X : StepData} {K Q : ℝ} (h : X.IsLarge 3 Q)
    (hK : 1 ≤ K) (hQ : 64 * K ^ 2 ≤ Q) :
    K * X.big ^ 2 * X.u ^ 2 + K * (K * Real.exp (-(X.M : ℝ) / K)) ≤ 1 / 8 := by
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hQQ : 64 * K ≤ Q := (by nlinarith : 64 * K ≤ 64 * K ^ 2).trans hQ
  have hQ₀ : 0 < Q := by linarith
  have hQK : K ≤ Q := by linarith
  have hb := h.normal.big
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hu := h.ratioU.1.le
  have he : 0 ≤ X.eps := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsmall : Q * X.big ^ 2 * X.u ≤ 2 := calc
    _ ≤ Q * X.big ^ 2 * (2 * (X.eps * X.p)) :=
      mul_le_mul_of_nonneg_left h.window.2 (by positivity)
    _ ≤ Q * X.big ^ 2 * (2 * (X.eps * X.big)) := by gcongr
    _ = 2 * (Q * X.big ^ 3 * X.eps) := by ring
    _ ≤ 2 := by linarith [h.small]
  have hbig₂ : 1 ≤ X.big ^ 2 := one_le_pow₀ hb
  have hu₁ : X.u ≤ 1 := by
    have h₁ : 2 ≤ Q * X.big ^ 2 := by
      calc
        2 ≤ Q := by linarith
        _ ≤ _ := le_mul_of_one_le_right hQ₀.le hbig₂
    have h₂ := mul_le_mul_of_nonneg_right h₁ hu
    linarith
  have hbudget₁ : K * X.big ^ 2 * X.u ^ 2 ≤ 1 / 16 := by
    have h₁ : 64 * (K * X.big ^ 2 * X.u) ≤ Q * X.big ^ 2 * X.u := by
      calc
        _ = (64 * K) * X.big ^ 2 * X.u := by ring
        _ ≤ _ := by gcongr
    have h₂ : K * X.big ^ 2 * X.u ^ 2 ≤ K * X.big ^ 2 * X.u := by
      rw [pow_two X.u, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hu₁
    linarith
  have htail : Q * Real.exp (-(X.M : ℝ) / Q) ≤ 1 := calc
    _ ≤ Q * X.big ^ 3 * X.b ^ 3 * Real.exp (-(X.M : ℝ) / Q) := by
      have h₁ := one_le_pow₀ (n := 3) hb
      have h₂ := one_le_pow₀ (n := 3) h.normal.strength
      gcongr
      calc
        Q ≤ Q * X.big ^ 3 := le_mul_of_one_le_right hQ₀.le h₁
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h₂
    _ ≤ 1 := h.tail
  have hE : Real.exp (-(X.M : ℝ) / K) ≤ Real.exp (-(X.M : ℝ) / Q) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK₀ hQK
  have hbudget₂ : K * (K * Real.exp (-(X.M : ℝ) / K)) ≤ 1 / 16 := by
    have h₁ : 64 * (K * (K * Real.exp (-(X.M : ℝ) / K))) ≤
        Q * Real.exp (-(X.M : ℝ) / Q) := by
      calc
        _ = (64 * K ^ 2) * Real.exp (-(X.M : ℝ) / K) := by ring
        _ ≤ _ := mul_le_mul hQ hE (Real.exp_nonneg _) hQ₀.le
    linarith
  linarith

private theorem walk_estimates {A C U : Matrix ι ι ℝ} {B K ε b u : ℝ}
    (hB : 1 ≤ B) (hK : 512 * B ^ 2 ≤ K) (hb : 1 ≤ b) (hu : 0 ≤ u)
    (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hA : Envelope A B) (hC : Envelope C B) (hU : Envelope U ε)
    (d : ι → ι → ℝ) (hd : ∀ i j, 0 ≤ d i j) (hd₂ : ∀ i j, d i j ≤ 2)
    (hchord : ∀ i j, A i j ≠ 0 → d i j ≤ 32 * b * u) :
    let h := fun k : ℕ => U ^ k * A
    let N := fun k : ℕ => Matrix.of fun x y => (h k) x y / 2 * d x y ^ 2
    let J := fun k : ℕ => Matrix.of fun x y => (h k) x y * d x y
    (∀ x y, Summable fun k => (h k) x y) ∧
      (∀ x, ∑ y, (C * N 0) x y ≤ K * b ^ 2 * u ^ 2) ∧
      (∀ y, ∑ x, (C * N 0) x y ≤ K * b ^ 2 * u ^ 2) ∧
      (∀ x, ∑ y, J 0 x y ≤ K * b ^ 2 * u) ∧
      (∀ y, ∑ x, J 0 x y ≤ K * b ^ 2 * u) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∀ x, ∑ y, (h k) x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, (h k) x y ≤ K * ε ^ k) ∧
        (∀ x, ∑ y, (C * N k) x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, (C * N k) x y ≤ K * ε ^ k) ∧
        (∀ x, ∑ y, J k x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, J k x y ≤ K * ε ^ k) := by
  intro h N J
  have hB₀ : 0 ≤ B := by linarith
  have hB₂ : B ≤ B ^ 2 := le_self_pow₀ hB (by decide)
  have hb₂ : b ≤ b ^ 2 := le_self_pow₀ hb (by decide)
  have hK₁ : B ≤ K := by linarith
  have he₀ : 0 ≤ 32 * b * u := by positivity
  obtain ⟨hN₀, hJ₀⟩ := chord_envelopes hA d hd he₀ hchord
  have hN₀' : Envelope (N 0) (B * ((32 * b * u) ^ 2 / 2)) := by
    simpa only [N, h, pow_zero, Matrix.one_mul] using hN₀
  have hJ₀' : Envelope (J 0) (K * b ^ 2 * u) := by
    have hh : B * (32 * b * u) ≤ K * b ^ 2 * u := calc
      _ = (32 * B) * b * u := by ring
      _ ≤ _ := by gcongr <;> linarith
    simpa only [J, h, pow_zero, Matrix.one_mul] using hJ₀.weaken hh
  have hCN := hC.mul hN₀' hB₀ (by positivity)
  have hCN' : Envelope (C * N 0) (K * b ^ 2 * u ^ 2) :=
    hCN.weaken (by
      calc
        _ = (512 * B ^ 2) * b ^ 2 * u ^ 2 := by ring
        _ ≤ _ := by gcongr)
  refine ⟨hA.summable_neumann hU hB₀ hε hε₁,
    hCN'.row, hCN'.col, hJ₀'.row, hJ₀'.col, ?_⟩
  intro k _
  have hk := hA.neumann hU hB₀ hε k
  obtain ⟨hNk, hJk⟩ := chord_envelopes hk d hd (by norm_num : (0 : ℝ) ≤ 2)
    (fun i j _ => hd₂ i j)
  have hHk := hk.weaken (mul_le_mul_of_nonneg_right hK₁ (pow_nonneg hε k))
  have hCNk : Envelope (C * N k) (K * ε ^ k) := by
    have hprod := hC.mul hNk hB₀ (by positivity)
    exact hprod.weaken (by
      calc
        _ = (2 * B ^ 2) * ε ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε k))
  have hJk' : Envelope (J k) (K * ε ^ k) :=
    hJk.weaken (by
      calc
        _ = (2 * B) * ε ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε k))
  exact ⟨hHk.row, hHk.col, hCNk.row, hCNk.col, hJk'.row, hJk'.col⟩

open Classical in
private theorem region_estimates {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (R : Finset G') {B K Q : ℝ} (hB : 1 ≤ B) (hK : 512 * B ^ 2 ≤ K)
    (hQ : 64 * K ^ 2 ≤ Q) (hLarge : X.toStepData.IsLarge 3 Q)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 R))
    (hrange : ∀ x y, X.prec x y ≠ 0 → X.T.dist x y ≤ X.range)
    (hA : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) B⁻¹ (X.walkA s R) B B)
    (hC : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) B⁻¹ (X.walkC s R) B B)
    (hU : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) B⁻¹
      (Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)
      (B * Real.exp (-(X.M : ℝ) / B)) (B * Real.exp (-(X.M : ℝ) / B))) :
    let E := X.free s.B s.m
    let T := X.walkT s R
    let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
      Matrix.of fun x y => |D x y| * Real.exp (X.T.dist x y / K)
    let A := abs (X.walkA s R)
    let C := abs (X.walkC s R)
    let U := abs (Matrix.of fun x y : X.freeIn s R =>
      windowDefect X.prec X.T.dist E X.range 0 x y)
    let ε := K * Real.exp (-(X.M : ℝ) / K)
    let h := fun k : ℕ => U ^ k * A
    let N := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
      (h k) x y / 2 * ‖(T x : Amb n) - T y‖ ^ 2
    let J := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
      (h k) x y * ‖(T x : Amb n) - T y‖
    let a := K * X.big ^ 2 * X.u ^ 2
    a + K * ε ≤ 1 / 8 ∧
      (∀ x y, Summable fun k => (h k) x y) ∧
      (∀ x, ∑ y, (C * N 0) x y ≤ a) ∧
      (∀ y, ∑ x, (C * N 0) x y ≤ a) ∧
      (∀ x, ∑ y, J 0 x y ≤ K * X.big ^ 2 * X.u) ∧
      (∀ y, ∑ x, J 0 x y ≤ K * X.big ^ 2 * X.u) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∀ x, ∑ y, (h k) x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, (h k) x y ≤ K * ε ^ k) ∧
        (∀ x, ∑ y, (C * N k) x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, (C * N k) x y ≤ K * ε ^ k) ∧
        (∀ x, ∑ y, J k x y ≤ K * ε ^ k) ∧
        (∀ y, ∑ x, J k x y ≤ K * ε ^ k) := by
  intro E T abs A C U ε h N J a
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hB₂ : B ≤ B ^ 2 := le_self_pow₀ hB (by decide)
  have hBK : B ≤ K := by linarith
  have hK₁ : 1 ≤ K := hB.trans hBK
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hε : 0 ≤ ε := mul_nonneg hK₀.le (Real.exp_nonneg _)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hbud : a + K * ε ≤ 1 / 8 := budget hLarge hK₁ hQ
  have hε₁ : ε < 1 := by
    have hh := le_mul_of_one_le_left hε hK₁
    linarith
  let d := fun x y : X.freeIn s R => X.T.dist x y
  have hd : ∀ x y, 0 ≤ d x y := fun x y => ObsEnergy.dist_nonneg X.T x y
  have hAE : Envelope A B := weighted_envelope d _ hB₀ hBK hd hA
  have hCE : Envelope C B := weighted_envelope d _ hB₀ hBK hd hC
  have hUE : Envelope U ε := by
    apply (weighted_envelope d _ hB₀ hBK hd hU).weaken
    apply mul_le_mul hBK _ (Real.exp_nonneg _) hK₀.le
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hB₀ hBK
  let chord := fun x y : X.freeIn s R => ‖(T x : Amb n) - T y‖
  have hchord₂ (x y : X.freeIn s R) : chord x y ≤ 2 := by
    calc
      _ ≤ ‖(T x : Amb n)‖ + ‖(T y : Amb n)‖ := norm_sub_le _ _
      _ = 2 := by simp; norm_num
  have hchord (x y : X.freeIn s R) (hxy : A x y ≠ 0) : chord x y ≤ 32 * X.big * X.u := by
    have hnz : X.prec x y ≠ 0 := by
      intro hz
      apply hxy
      simp [A, abs, StepOn.walkA, hz]
    have hp := parent_chord X s R hg hc hM hLarge.ratioU.2.2 hgood x y (hrange _ _ hnz)
    refine hp.trans ?_
    have hbig : 1 + (X.M : ℝ) ≤ X.big := by
      unfold StepData.big
      linarith [hLarge.one_le_p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbig (by norm_num))
      hLarge.ratioU.1.le
  exact ⟨hbud, walk_estimates hB hK hLarge.normal.big hLarge.ratioU.1.le hε hε₁
    hAE hCE hUE chord (fun _ _ => norm_nonneg _) hchord₂ hchord⟩

end SigmaModel.ExpMatrixDomain

namespace SigmaModel

open ExpMatrixDomain in
/-- The weighted absolute matrix walks, before any trace or tangent contraction. -/
theorem RestrictedMatrixWalkDomain.proof_of (hWindow : RestrictedWindowDomain.Stmt)
    (hScale : LargeStep.Stmt) : RestrictedMatrixWalkDomain.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨_, Lp, Pp, hp⟩ := PrecisionAt.proof n Cl hn hCl
  obtain ⟨_, Lw, Pw, hw⟩ := hWindow n Cl hn hCl
  obtain ⟨Ps, hs⟩ := hScale n 3 Cl hn
  refine ⟨2, max 2 (max Lp Lw), max Ps (max Pp Pw), fun L hL σ a => ?_⟩
  obtain ⟨Wp, hWp, hp⟩ := hp L (by omega) σ a
  obtain ⟨Ww, _, hw⟩ := hw L (by omega) σ a
  refine ⟨max Wp Ww, hWp.trans (le_max_left _ _), fun W hW => ?_⟩
  obtain ⟨Kp, hKp, hp⟩ := hp W ((le_max_left _ _).trans hW)
  obtain ⟨Kw, _, hw⟩ := hw W ((le_max_right _ _).trans hW)
  refine ⟨max Kp Kw, hKp.trans (le_max_left _ _), fun Kc hKc => ?_⟩
  obtain ⟨_, _, hp⟩ := hp Kc ((le_max_left _ _).trans hKc)
  obtain ⟨B, hB, hw⟩ := hw Kc ((le_max_right _ _).trans hKc)
  let K := 512 * B ^ 2
  have hB₂ : B ≤ B ^ 2 := le_self_pow₀ hB (by decide)
  have hBK : B ≤ K := by dsimp [K]; linarith
  have hK : 1 ≤ K := hB.trans hBK
  let Q := 64 * K ^ 2 + 500 * (L : ℝ)
  have hQ : 64 * K ^ 2 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hQ₁ : 1 ≤ Q := by nlinarith
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨Hp, hp⟩ := hp P ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hw, hw⟩ := hw P ((le_max_right _ _).trans ((le_max_right _ _).trans hP))
  obtain ⟨Hs, hs⟩ := hs P ((le_max_left _ _).trans hP) L (by omega) Q hQ₁
  refine ⟨max Hs (max Hp Hw), fun H hH k hk X₀ hX₀ => ?_⟩
  have hp := hp H ((le_max_left _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hw := hw H ((le_max_right _ _).trans ((le_max_right _ _).trans hH)) k hk X₀ hX₀
  have hs := hs H ((le_max_left _ _).trans hH) σ a W Kc k hk X₀ hX₀
  obtain ⟨_, _, _, _, hO, _⟩ := hX₀.kernels
  have hg := hO.grid.lawful
  have hside : X₀.g.side ≤ 5 * L := by rcases hX₀.side with h | h <;> omega
  have hM : 100 * (X₀.g.side : ℝ) ≤ X₀.M := by
    have hside' : (X₀.g.side : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hside
    have hQ' : 500 * (L : ℝ) ≤ Q := le_add_of_nonneg_left (by positivity)
    linarith [hs.range.1]
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg s R S hsub hgood
  subst X₀
  have hRegB : X.IsRegular r B δ κ true :=
    ⟨hReg.coarse, fun z hz hproj =>
      (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _)).trans (hReg.long z hz hproj),
      hReg.order, hReg.smooth, hReg.cover, hReg.small, hReg.small'⟩
  have hRange := (hp G G' X.T X.T' hReg.coarse).range
  obtain ⟨_, _, _, _, hA, hWv⟩ := hw 𝕜 G G' X r δ κ rfl hRegB s R
  obtain ⟨_, hC, hU⟩ := hWv 0 le_rfl
  have hC' : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y)
      B⁻¹ (X.walkC s R) B B := by
    have hCe : X.walkC s R = Matrix.of (fun i j : X.freeIn s R =>
        windowCov X.prec X.T.dist (X.free s.B s.m) X.range 0 i j) := by
      apply Matrix.ext
      intro i j
      rfl
    rw [hCe]
    simpa only [add_zero, div_one] using hC
  have hU' : Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) B⁻¹
      (Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)
      (B * Real.exp (-(X.M : ℝ) / B)) (B * Real.exp (-(X.M : ℝ) / B)) := by
    simpa only [add_zero, div_one] using hU
  exact region_estimates X s R hB le_rfl hQ hs hg hReg.coarse hM hgood hRange hA hC' hU'

end SigmaModel


