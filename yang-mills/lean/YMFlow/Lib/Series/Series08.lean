module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.OneStep.OneStep03
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor14
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Taylor.Taylor34
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus09

/-!
# YMFlow.Lib.Series.Series08

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.PolyGen.Mom`
- `YMFlow.M3.Proofs.PolyGen.Af`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

/-- **The moment of a cubic weight** against `w_{i'}[t⁰]Φ(e,·)`: only the trace of the quadratic part counts. -/
theorem mom0_poly {r : Link ℤ → ℝ} {d : Link ℤ → Dir → ℝ}
    (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M) {δ : ℝ}
    (h0 : ∑' i, r i = 0) (h1 : ∀ a, ∑' i, r i * d i a = 0)
    (h2 : ∀ a b, ∑' i, r i * (d i a * d i b) = -2 * δ * (if a = b then 1 else 0))
    (h3 : ∀ a b c', ∑' i, r i * (d i a * d i b * d i c') = 0)
    (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) :
    ∑' i, r i * (a0 + ∑ a, a1 a * d i a + ∑ a, ∑ b, a2 a b * (d i a * d i b) +
      ∑ a, ∑ b, ∑ c', a3 a b c' * (d i a * d i b * d i c')) = -2 * δ * ∑ a, a2 a a := by
  have s0 : Summable fun i => r i := (summable_mono r d hc (fun _ => 1) 0 fun i => by simp).congr fun i => by
    simp
  have s1 : ∀ a, Summable fun i => r i * d i a := fun a =>
    summable_mono r d hc _ 1 fun i => by rw [pow_one]; exact YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _
  have s2 : ∀ a b, Summable fun i => r i * (d i a * d i b) := fun a b =>
    summable_mono r d hc _ 2 fun i => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (norm_nonneg _)
  have s3 : ∀ a b c', Summable fun i => r i * (d i a * d i b * d i c') := fun a b c' =>
    summable_mono r d hc _ 3 fun i => by
      rw [abs_mul, abs_mul, pow_three, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (norm_nonneg _))
        (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (by positivity)
  have e : ∀ i, r i * (a0 + ∑ a, a1 a * d i a + ∑ a, ∑ b, a2 a b * (d i a * d i b) +
      ∑ a, ∑ b, ∑ c', a3 a b c' * (d i a * d i b * d i c')) =
      a0 * r i + ∑ a, a1 a * (r i * d i a) + ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) +
        ∑ a, ∑ b, ∑ c', a3 a b c' * (r i * (d i a * d i b * d i c')) := by
    intro i
    rw [mul_add, mul_add, mul_add, mul_comm (r i) a0]
    simp only [Finset.mul_sum, mul_left_comm (r i)]
  have S1 : Summable fun i => ∑ a, a1 a * (r i * d i a) := summable_sum fun a _ => (s1 a).mul_left _
  have S2 : Summable fun i => ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) :=
    summable_sum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _
  have S3 : Summable fun i => ∑ a, ∑ b, ∑ c', a3 a b c' * (r i * (d i a * d i b * d i c')) :=
    summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c' _ => (s3 a b c').mul_left _
  have T2 : ∀ a, ∑' i, ∑ b, a2 a b * (r i * (d i a * d i b)) =
      ∑ b, a2 a b * (-2 * δ * if a = b then 1 else 0) := fun a => by
    rw [Summable.tsum_finsetSum fun b _ => (s2 a b).mul_left _]
    simp only [tsum_mul_left, h2]
  have T3 : ∀ a, ∑' i, ∑ b, ∑ c', a3 a b c' * (r i * (d i a * d i b * d i c')) = 0 := fun a => by
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun c' _ => (s3 a b c').mul_left _]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Summable.tsum_finsetSum fun c' _ => (s3 a b c').mul_left _]
    simp [tsum_mul_left, h3]
  rw [tsum_congr e, ((s0.mul_left a0).add S1 |>.add S2).tsum_add S3, ((s0.mul_left a0).add S1).tsum_add S2,
    (s0.mul_left a0).tsum_add S1, tsum_mul_left, h0,
    Summable.tsum_finsetSum fun a _ => (s1 a).mul_left _,
    Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _,
    Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => summable_sum fun c' _ => (s3 a b c').mul_left _]
  simp only [T2, T3, tsum_mul_left, h1, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  simp [Finset.mul_sum, mul_comm]

/-- The moment of an affine weight against `w_{i'}[t¹]Φ(e,·)`. -/
theorem mom1_poly {r : Link ℤ → ℝ} {d : Link ℤ → Dir → ℝ}
    (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M) {z : ℝ}
    (h0 : ∑' i, r i = z) (h1 : ∀ a, ∑' i, r i * d i a = 0) (a0 : ℝ) (a1 : Dir → ℝ) :
    ∑' i, r i * (a0 + ∑ a, a1 a * d i a) = a0 * z := by
  have s0 : Summable fun i => r i := (summable_mono r d hc (fun _ => 1) 0 fun i => by simp).congr fun i => by
    simp
  have s1 : ∀ a, Summable fun i => r i * d i a := fun a =>
    summable_mono r d hc _ 1 fun i => by rw [pow_one]; exact YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _
  have e : ∀ i, r i * (a0 + ∑ a, a1 a * d i a) = a0 * r i + ∑ a, a1 a * (r i * d i a) := by
    intro i; rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ => by ring
  rw [tsum_congr e, (s0.mul_left a0).tsum_add (summable_sum fun a _ => (s1 a).mul_left _), tsum_mul_left, h0,
    Summable.tsum_finsetSum fun a _ => (s1 a).mul_left _]
  simp [tsum_mul_left, h1]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {r : Link ℤ → ℝ} {d : Link ℤ → Dir → ℝ}

theorem summable_poly3 (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M)
    (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) :
    Summable fun i => r i * (a0 + ∑ a, a1 a * d i a + ∑ a, ∑ b, a2 a b * (d i a * d i b) +
      ∑ a, ∑ b, ∑ c', a3 a b c' * (d i a * d i b * d i c')) := by
  have s0 : Summable fun i => r i := (summable_mono r d hc (fun _ => 1) 0 fun i => by simp).congr fun i => by
    simp
  have s1 : ∀ a, Summable fun i => r i * d i a := fun a =>
    summable_mono r d hc _ 1 fun i => by rw [pow_one]; exact YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _
  have s2 : ∀ a b, Summable fun i => r i * (d i a * d i b) := fun a b =>
    summable_mono r d hc _ 2 fun i => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (norm_nonneg _)
  have s3 : ∀ a b c', Summable fun i => r i * (d i a * d i b * d i c') := fun a b c' =>
    summable_mono r d hc _ 3 fun i => by
      rw [abs_mul, abs_mul, pow_three, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (norm_nonneg _))
        (YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _) (abs_nonneg _) (by positivity)
  have e : ∀ i, r i * (a0 + ∑ a, a1 a * d i a + ∑ a, ∑ b, a2 a b * (d i a * d i b) +
      ∑ a, ∑ b, ∑ c', a3 a b c' * (d i a * d i b * d i c')) =
      a0 * r i + ∑ a, a1 a * (r i * d i a) + ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) +
        ∑ a, ∑ b, ∑ c', a3 a b c' * (r i * (d i a * d i b * d i c')) := by
    intro i
    rw [mul_add, mul_add, mul_add, mul_comm (r i) a0]
    simp only [Finset.mul_sum, mul_left_comm (r i)]
  have S1 : Summable fun i => ∑ a, a1 a * (r i * d i a) := summable_sum fun a _ => (s1 a).mul_left _
  have S2 : Summable fun i => ∑ a, ∑ b, a2 a b * (r i * (d i a * d i b)) :=
    summable_sum fun a _ => summable_sum fun b _ => (s2 a b).mul_left _
  have S3 : Summable fun i => ∑ a, ∑ b, ∑ c', a3 a b c' * (r i * (d i a * d i b * d i c')) :=
    summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c' _ => (s3 a b c').mul_left _
  exact ((((s0.mul_left a0).add S1).add S2).add S3).congr fun i => (e i).symm

theorem summable_af3 (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M) (c1 c2 c3 : ℝ)
    (v1 v2 v3 : Dir → ℝ) :
    Summable fun i => r i * (af c1 v1 (d i) * af c2 v2 (d i) * af c3 v3 (d i)) := by
  simp only [af3_eq]
  exact summable_poly3 hc _ _ _ _

theorem mom_af3 (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M) {δ : ℝ}
    (h0 : ∑' i, r i = 0) (h1 : ∀ a, ∑' i, r i * d i a = 0)
    (h2 : ∀ a b, ∑' i, r i * (d i a * d i b) = -2 * δ * (if a = b then 1 else 0))
    (h3 : ∀ a b c', ∑' i, r i * (d i a * d i b * d i c') = 0) (c1 c2 c3 : ℝ) (v1 v2 v3 : Dir → ℝ) :
    ∑' i, r i * (af c1 v1 (d i) * af c2 v2 (d i) * af c3 v3 (d i)) =
      -2 * δ * (c1 * YMFlow.Lib.Misc.dot v2 v3 + c2 * YMFlow.Lib.Misc.dot v1 v3 + c3 * YMFlow.Lib.Misc.dot v1 v2) := by
  simp only [af3_eq]
  rw [mom0_poly hc h0 h1 h2 h3]
  simp only [YMFlow.Lib.Misc.dot, Fin.sum_univ_four]
  ring

theorem summable_af1 (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M) (c0 : ℝ) (v : Dir → ℝ) :
    Summable fun i => r i * af c0 v (d i) := by
  have s0 : Summable fun i => r i := (summable_mono r d hc (fun _ => 1) 0 fun i => by simp).congr fun i => by
    simp
  have s1 : ∀ a, Summable fun i => r i * d i a := fun a =>
    summable_mono r d hc _ 1 fun i => by rw [pow_one]; exact YMFlow.Lib.Taylor.abs_coord_le_Compositions _ _
  have S : Summable fun i => c0 * r i + ∑ a, v a * (r i * d i a) :=
    (s0.mul_left c0).add (summable_sum (s := Finset.univ) fun a _ => (s1 a).mul_left (v a))
  refine S.congr fun i => ?_
  simp only [af, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun a _ => by ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `[t^j]Φ(e,e')`. -/
def cfM (W : LocalTerms N c Cj) (X : Lie N) (j : ℕ) (e e' : Link ℤ) : LieEnd N := YMFlow.Lib.Taylor.tcM j (fun t => YMFlow.Lib.Taylor.Phi W X t e e')

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The moments of x.spin at order `0`, at the link `f`. -/
def MomH0 (W : LocalTerms N c Cj) (X : Lie N) (f : Link ℤ) : Prop :=
  ∀ (i' : Dir) (β γ : LieIdx N),
    (∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ = 0) ∧
    (∀ a, ∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * YMFlow.Lib.Misc.dv f e a = 0) ∧
    (∀ a b, ∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * (YMFlow.Lib.Misc.dv f e a * YMFlow.Lib.Misc.dv f e b) =
      -2 * (if f.2 = i' ∧ β = γ then 1 else 0) * (if a = b then 1 else 0)) ∧
    ∀ a b c', ∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * (YMFlow.Lib.Misc.dv f e a * YMFlow.Lib.Misc.dv f e b * YMFlow.Lib.Misc.dv f e c') = 0

/-- The weights `g i'` (for links `e` of direction `i'`) have the moments `-2δτ(i')`. -/
def Mom0 (W : LocalTerms N c Cj) (X : Lie N) (f : Link ℤ) (g : Dir → (Dir → ℝ) → ℝ) (τ : Dir → ℝ) : Prop :=
  ∀ (i' : Dir) (β γ : LieIdx N), Summable (fun e => YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * g i' (YMFlow.Lib.Misc.dv f e)) ∧
    ∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * g i' (YMFlow.Lib.Misc.dv f e) = -2 * (if f.2 = i' ∧ β = γ then 1 else 0) * τ i'

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series.Mom0

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {W : LocalTerms N c Cj} {X : Lie N} {f : Link ℤ}

theorem add {g g' : Dir → (Dir → ℝ) → ℝ} {τ τ' : Dir → ℝ} (h : Mom0 W X f g τ) (h' : Mom0 W X f g' τ') :
    Mom0 W X f (fun i' d => g i' d + g' i' d) (fun i' => τ i' + τ' i') := by
  intro i' β γ
  obtain ⟨s, t⟩ := h i' β γ
  obtain ⟨s', t'⟩ := h' i' β γ
  refine ⟨(s.add s').congr fun e => by ring, ?_⟩
  rw [tsum_congr (fun e => mul_add (YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ) (g i' (YMFlow.Lib.Misc.dv f e)) (g' i' (YMFlow.Lib.Misc.dv f e))),
    s.tsum_add s', t, t']
  ring

theorem smul {g : Dir → (Dir → ℝ) → ℝ} {τ : Dir → ℝ} (h : Mom0 W X f g τ) (a : ℝ) :
    Mom0 W X f (fun i' d => a * g i' d) (fun i' => a * τ i') := by
  intro i' β γ
  obtain ⟨s, t⟩ := h i' β γ
  refine ⟨(s.mul_left a).congr fun e => by ring, ?_⟩
  rw [tsum_congr (fun e => (by ring : YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * (a * g i' (YMFlow.Lib.Misc.dv f e)) =
    a * (YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * g i' (YMFlow.Lib.Misc.dv f e)))), tsum_mul_left, t]
  ring

theorem congr {g g' : Dir → (Dir → ℝ) → ℝ} {τ τ' : Dir → ℝ} (h : Mom0 W X f g τ)
    (hg : ∀ i' d, g i' d = g' i' d) (hτ : ∀ i', τ i' = τ' i') : Mom0 W X f g' τ' := by
  intro i' β γ
  simp only [← hg, ← hτ]
  exact h i' β γ

/-- **The matrix of the moments at order `0`.** -/
theorem tsum {g : Dir → (Dir → ℝ) → ℝ} {τ : Dir → ℝ} (h : Mom0 W X f g τ) :
    (∀ β γ, Summable fun e => (g e.2 (YMFlow.Lib.Misc.dv f e) • cfM W X 0 f e) β γ) ∧
      ∑' e, g e.2 (YMFlow.Lib.Misc.dv f e) • cfM W X 0 f e = (-2 * τ f.2) • (1 : LieEnd N) := by
  have key : ∀ e β γ, (g e.2 (YMFlow.Lib.Misc.dv f e) • cfM W X 0 f e) β γ =
      ∑ i', YMFlow.Lib.OneStep.wv i' e * cfM W X 0 f e β γ * g i' (YMFlow.Lib.Misc.dv f e) := by
    intro e β γ
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp only [mul_assoc]
    exact (sum_wv e fun i' => cfM W X 0 f e β γ * g i' (YMFlow.Lib.Misc.dv f e)).symm
  have hs : ∀ β γ, Summable fun e => (g e.2 (YMFlow.Lib.Misc.dv f e) • cfM W X 0 f e) β γ := fun β γ =>
    (summable_sum fun i' _ => (h i' β γ).1).congr fun e => (key e β γ).symm
  refine ⟨hs, ?_⟩
  ext β γ
  rw [tsumM_apply hs, tsum_congr (key · β γ), Summable.tsum_finsetSum (fun i' _ => (h i' β γ).1)]
  rw [Finset.sum_congr rfl fun i' _ => (h i' β γ).2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hβ : β = γ <;> simp [hβ]

end YMFlow.Lib.Series.Mom0

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {W : LocalTerms N c Cj} {X : Lie N} {f : Link ℤ}

/-- The moments of x.spin at order `1`, at the link `f`. -/
def MomH1 (W : LocalTerms N c Cj) (X : Lie N) (f : Link ℤ) : Prop :=
  ∀ (i' : Dir) (β γ : LieIdx N),
    (∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 1 f e β γ = -2 * OmegaM f.2 i' * adMat X β γ) ∧
    ∀ a, ∑' e, YMFlow.Lib.OneStep.wv i' e * cfM W X 1 f e β γ * YMFlow.Lib.Misc.dv f e a = 0

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

theorem gS_deriv_zero (r : ι → ℝ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M)
    (m : ℕ) (v : Fin m → Dir → ℝ) :
    iteratedFDeriv ℝ m (YMFlow.Lib.Torus.gS (fun i => (r i : ℂ)) d) 0 v =
      (-Complex.I) ^ m * ((∑' i, r i * ∏ j, YMFlow.Lib.Torus.Ld (d i) (v j) : ℝ) : ℂ) := by
  rw [YMFlow.Lib.Torus.iteratedFDeriv_gS_apply _ _ hc, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [map_zero, YMFlow.Lib.Torus.ph, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  push_cast
  ring

/-- The moments from `D^m g(0) = D^mQ(0)`. -/
theorem mom_of_deriv (r : ι → ℝ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖(r i : ℂ)‖ * ‖d i‖ ^ M)
    {Q : (Dir → ℝ) → ℂ} {m : ℕ} (h : iteratedFDeriv ℝ m (YMFlow.Lib.Torus.gS (fun i => (r i : ℂ)) d) 0 = iteratedFDeriv ℝ m Q 0)
    (v : Fin m → Dir → ℝ) :
    (-Complex.I) ^ m * ((∑' i, r i * ∏ j, YMFlow.Lib.Torus.Ld (d i) (v j) : ℝ) : ℂ) = iteratedFDeriv ℝ m Q 0 v := by
  rw [← gS_deriv_zero r d hc, h]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cf_eq_tc (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (j : Fin 3) (e e' : Link ℤ)
    (α β : LieIdx N) :
    taylorCoeff j (fun t => (Kker W X + (Dker0 X).mul (Dker0 X).adj).frame X linkSites linkSites t e e' α β) =
      cfM W X j e e' α β :=
  YMFlow.Lib.Taylor.tc_frame X _ _ e e' (fun n => YMFlow.Lib.Taylor.P_eq W hX n e e') (YMFlow.Lib.Taylor.smoothM_Ptt W hX e e') (by omega) α β

/-- **The frame symbol is a Fourier series in the second link.** -/
theorem frameSymbol_gS (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (j : Fin 3)
    (k : Dir → ℝ) (e : Link ℤ) (α β : LieIdx N) :
    YMFlow.M3.frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj) (YMFlow.Lib.OneStep.wv i') j k e α β =
      YMFlow.Lib.Torus.gS (fun e' => ((YMFlow.Lib.OneStep.wv i' e' * cfM W X j e e' α β : ℝ) : ℂ)) (YMFlow.Lib.Misc.dv e) k := by
  unfold YMFlow.M3.frameSymbol YMFlow.Lib.Torus.gS
  refine tsum_congr fun e' => ?_
  rw [cf_eq_tc W hX, YMFlow.Lib.Torus.ph, YMFlow.Lib.Torus.Ld_apply]
  simp only [YMFlow.Lib.Misc.dv, Pi.sub_apply, linkSites]
  push_cast
  ring

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

theorem prod_Ld2 (d : Dir → ℝ) (a b : Dir) :
    ∏ j, YMFlow.Lib.Torus.Ld d (![Pi.single a 1, Pi.single b 1] j) = d a * d b := by
  rw [Fin.prod_univ_two]; exact congrArg₂ (· * ·) (YMFlow.Lib.Torus.Ld_single d a) (YMFlow.Lib.Torus.Ld_single d b)

theorem prod_Ld3 (d : Dir → ℝ) (a b c' : Dir) :
    ∏ j, YMFlow.Lib.Torus.Ld d (![Pi.single a 1, Pi.single b 1, Pi.single c' 1] j) = d a * d b * d c' := by
  rw [Fin.prod_univ_three]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (YMFlow.Lib.Torus.Ld_single d a) (YMFlow.Lib.Torus.Ld_single d b)) (YMFlow.Lib.Torus.Ld_single d c')

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_cfw (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) {j : ℕ} (hj : j ≤ 2)
    (e : Link ℤ) (α β : LieIdx N) (M : ℕ) :
    Summable fun e' => ‖((YMFlow.Lib.OneStep.wv i' e' * cfM W X j e e' α β : ℝ) : ℂ)‖ * ‖YMFlow.Lib.Misc.dv e e'‖ ^ M := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e' => ?_) (YMFlow.Lib.Taylor.summable_dom_weight W e M)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1 : |YMFlow.Lib.OneStep.wv i' e'| * |cfM W X j e e' α β| ≤ YMFlow.Lib.Taylor.dom W e e' :=
    (mul_le_of_le_one_left (abs_nonneg _) (YMFlow.Lib.OneStep.abs_wv_le i' e')).trans (YMFlow.Lib.Taylor.abs_tcM_Phi_le W hX e e' hj α β)
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (by unfold YMFlow.Lib.Misc.dv; linarith [norm_nonneg (YMFlow.Lib.Misc.dv e e')]) M)
    (by positivity) (YMFlow.Lib.Taylor.dom_nonneg W e e')

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {ι : Type*}

/-- **The moments of `[t⁰]Φ(e,·)` over the links of direction `i'`** (x.spin, order zero, `m ≤ 3` at `k = 0`). -/
theorem moments0 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (e : Link ℤ) (α β : LieIdx N)
    {C : ℕ → ℝ} (hbd : ∀ (m : ℕ) (k : Dir → ℝ), enorm4 k ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun k => YMFlow.M3.frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj)
        (YMFlow.Lib.OneStep.wv i') 0 k e α β - if e.2 = i' ∧ α = β then (esq k : ℂ) else 0) k‖ ≤ C m * enorm4 k ^ (4 - m)) :
    (∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β = 0) ∧
    (∀ a, ∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β * YMFlow.Lib.Misc.dv e e' a = 0) ∧
    (∀ a b, ∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β * (YMFlow.Lib.Misc.dv e e' a * YMFlow.Lib.Misc.dv e e' b) =
      -2 * (if e.2 = i' ∧ α = β then 1 else 0) * (if a = b then 1 else 0)) ∧
    ∀ a b c', ∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β * (YMFlow.Lib.Misc.dv e e' a * YMFlow.Lib.Misc.dv e e' b * YMFlow.Lib.Misc.dv e e' c') = 0 := by
  set δ : ℝ := if e.2 = i' ∧ α = β then 1 else 0
  have hc := summable_cfw W hX i' (j := 0) (by norm_num) e α β
  have hQ : ∀ k : Dir → ℝ, (if e.2 = i' ∧ α = β then (esq k : ℂ) else 0) = ((δ * esq k : ℝ) : ℂ) := by
    intro k; simp only [δ]; split_ifs <;> simp
  have hD : ∀ m, m < 4 → iteratedFDeriv ℝ m (YMFlow.Lib.Torus.gS (fun e' => ((YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β : ℝ) : ℂ)) (YMFlow.Lib.Misc.dv e)) 0 =
      iteratedFDeriv ℝ m (fun k => ((δ * esq k : ℝ) : ℂ)) 0 := by
    intro m hm
    refine deriv_zero_eq (YMFlow.Lib.Torus.contDiff_gS _ _ hc) (YMFlow.Lib.Torus.contDiff_Q0 δ) hm (C := C m) ?_
    have h := hbd m 0 (by rw [YMFlow.Lib.Misc.enorm4_zero]; norm_num)
    simp only [frameSymbol_gS W hX, hQ, Fin.val_zero] at h
    exact h
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  refine ⟨?_, fun a => ?_, fun a b => ?_, fun a b c' => ?_⟩
  · have h := mom_of_deriv _ _ hc (hD 0 (by norm_num)) Fin.elim0
    rw [YMFlow.Lib.Torus.iteratedFDeriv_Q0_apply] at h
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    norm_num at h
    exact_mod_cast h
  · have h := mom_of_deriv _ _ hc (hD 1 (by norm_num)) ![Pi.single a 1]
    rw [YMFlow.Lib.Torus.iteratedFDeriv_Q0_apply] at h
    simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero, YMFlow.Lib.Torus.Ld_single] at h
    norm_num at h
    exact_mod_cast h
  · have h := mom_of_deriv _ _ hc (hD 2 (by norm_num)) ![Pi.single a 1, Pi.single b 1]
    rw [YMFlow.Lib.Torus.iteratedFDeriv_Q0_apply, sum_Q2] at h
    simp only [prod_Ld2] at h
    have e2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [e2] at h
    have h' : ((∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 0 e e' α β * (YMFlow.Lib.Misc.dv e e' a * YMFlow.Lib.Misc.dv e e' b) : ℝ) : ℂ) =
        ((-2 * δ * (if a = b then 1 else 0) : ℝ) : ℂ) := by
      push_cast at h ⊢
      linear_combination -h
    exact_mod_cast h'
  · have h := mom_of_deriv _ _ hc (hD 3 (by norm_num)) ![Pi.single a 1, Pi.single b 1, Pi.single c' 1]
    rw [YMFlow.Lib.Torus.iteratedFDeriv_Q0_apply, show Nat.descFactorial 2 3 = 0 from rfl] at h
    simp only [prod_Ld3, Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hI
    · exact_mod_cast h

/-- **The moments of `[t¹]Φ(e,·)` over the links of direction `i'`** (x.spin, order one, `m ≤ 1` at `k = 0`). -/
theorem moments1 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (i' : Dir) (e : Link ℤ) (α β : LieIdx N)
    {C : ℕ → ℝ} (hbd : ∀ (m : ℕ) (k : Dir → ℝ), enorm4 k ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun k => YMFlow.M3.frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj)
        (YMFlow.Lib.OneStep.wv i') 1 k e α β - ((-2 * OmegaM e.2 i' * adMat X α β : ℝ) : ℂ)) k‖ ≤ C m * enorm4 k ^ (2 - m)) :
    (∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 1 e e' α β = -2 * OmegaM e.2 i' * adMat X α β) ∧
    (∀ a, ∑' e', YMFlow.Lib.OneStep.wv i' e' * cfM W X 1 e e' α β * YMFlow.Lib.Misc.dv e e' a = 0) := by
  have hc := summable_cfw W hX i' (j := 1) (by norm_num) e α β
  have hD : ∀ m, m < 2 → iteratedFDeriv ℝ m (YMFlow.Lib.Torus.gS (fun e' => ((YMFlow.Lib.OneStep.wv i' e' * cfM W X 1 e e' α β : ℝ) : ℂ)) (YMFlow.Lib.Misc.dv e)) 0 =
      iteratedFDeriv ℝ m (fun _ : Dir → ℝ => ((-2 * OmegaM e.2 i' * adMat X α β : ℝ) : ℂ)) 0 := by
    intro m hm
    refine deriv_zero_eq (YMFlow.Lib.Torus.contDiff_gS _ _ hc) contDiff_const hm (C := C m) ?_
    have h := hbd m 0 (by rw [YMFlow.Lib.Misc.enorm4_zero]; norm_num)
    simp only [frameSymbol_gS W hX, Fin.val_one] at h
    exact h
  refine ⟨?_, fun a => ?_⟩
  · have h := mom_of_deriv _ _ hc (hD 0 (by norm_num)) Fin.elim0
    rw [iteratedFDeriv_zero_apply] at h
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    exact_mod_cast h
  · have h := mom_of_deriv _ _ hc (hD 1 (by norm_num)) ![Pi.single a 1]
    rw [iteratedFDeriv_const_of_ne (by norm_num)] at h
    simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero, YMFlow.Lib.Torus.Ld_single] at h
    simp at h
    exact_mod_cast h

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {W : LocalTerms N c Cj} {X : Lie N} {f : Link ℤ}

theorem mom0_af3 (hX : ‖X‖ ≤ 1) (H : MomH0 W X f) (c1 c2 c3 : Dir → ℝ) (v1 v2 v3 : Dir → Dir → ℝ) :
    Mom0 W X f (fun i' d => af (c1 i') (v1 i') d * af (c2 i') (v2 i') d * af (c3 i') (v3 i') d)
      (fun i' => c1 i' * YMFlow.Lib.Misc.dot (v2 i') (v3 i') + c2 i' * YMFlow.Lib.Misc.dot (v1 i') (v3 i') + c3 i' * YMFlow.Lib.Misc.dot (v1 i') (v2 i')) := by
  intro i' β γ
  have hc := fun M => summable_cfw W hX i' (j := 0) (by omega) f β γ M
  obtain ⟨h0, h1, h2, h3⟩ := H i' β γ
  exact ⟨summable_af3 hc _ _ _ _ _ _, mom_af3 hc h0 h1 h2 h3 _ _ _ _ _ _⟩

/-- **The matrix of the moments at order `1`** of an affine weight. -/
theorem mom1_tsum (hX : ‖X‖ ≤ 1) (H : MomH1 W X f) (c0 : Dir → ℝ) (v : Dir → Dir → ℝ) :
    (∀ β γ, Summable fun e => (af (c0 e.2) (v e.2) (YMFlow.Lib.Misc.dv f e) • cfM W X 1 f e) β γ) ∧
      ∑' e, af (c0 e.2) (v e.2) (YMFlow.Lib.Misc.dv f e) • cfM W X 1 f e =
        (∑ i', c0 i' * (-2 * OmegaM f.2 i')) • adMat X := by
  have hc := fun i' β γ M => summable_cfw W hX i' (j := 1) (by omega) f β γ M
  have key : ∀ e β γ, (af (c0 e.2) (v e.2) (YMFlow.Lib.Misc.dv f e) • cfM W X 1 f e) β γ =
      ∑ i', YMFlow.Lib.OneStep.wv i' e * cfM W X 1 f e β γ * af (c0 i') (v i') (YMFlow.Lib.Misc.dv f e) := by
    intro e β γ
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp only [mul_assoc]
    exact (sum_wv e fun i' => cfM W X 1 f e β γ * af (c0 i') (v i') (YMFlow.Lib.Misc.dv f e)).symm
  have hs1 : ∀ i' β γ, Summable fun e => YMFlow.Lib.OneStep.wv i' e * cfM W X 1 f e β γ * af (c0 i') (v i') (YMFlow.Lib.Misc.dv f e) :=
    fun i' β γ => summable_af1 (hc i' β γ) _ _
  have hs : ∀ β γ, Summable fun e => (af (c0 e.2) (v e.2) (YMFlow.Lib.Misc.dv f e) • cfM W X 1 f e) β γ := fun β γ =>
    (summable_sum fun i' _ => hs1 i' β γ).congr fun e => (key e β γ).symm
  refine ⟨hs, ?_⟩
  ext β γ
  rw [tsumM_apply hs, tsum_congr (key · β γ), Summable.tsum_finsetSum (fun i' _ => hs1 i' β γ)]
  simp only [af]
  rw [Finset.sum_congr rfl fun i' _ => mom1_poly (hc i' β γ) (H i' β γ).1 (H i' β γ).2 (c0 i') (v i')]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i' _ => by ring

end YMFlow.Lib.Series
