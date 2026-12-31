module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Local
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02

/-!
# YMFlow.Lib.Misc.Misc19

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Taylor.Schur`
- `YMFlow.M1.Proofs.Mixed.LogProd`
- `YMFlow.M1.Proofs.LocalFn.Unit`
- `YMFlow.M1.Proofs.TreePoly.Norm`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem comm_add_right (A B C : YMFlow.Lib.SUChart.Mat N) : comm A (B + C) = comm A B + comm A C := by
  unfold comm
  rw [mul_add, add_mul]
  abel

theorem comm_smul_left (z : ℂ) (A B : YMFlow.Lib.SUChart.Mat N) : comm (z • A) B = z • comm A B := by
  simp [comm, smul_sub]

theorem comm_smul_right (z : ℂ) (A B : YMFlow.Lib.SUChart.Mat N) : comm A (z • B) = z • comm A B := by
  simp [comm, smul_sub]

def clean (A : YMFlow.Lib.SUChart.Mat N) : YMFlow.Lib.SUChart.Mat N := A - (A.trace / (N : ℂ)) • 1

theorem clean_trace (A : YMFlow.Lib.SUChart.Mat N) : (clean A).trace = 0 := by
  by_cases hn : N = 0
  · subst N
    simp [trace, clean]
  · have hn' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp [clean, trace_sub, trace_smul, trace_one, div_mul_cancel₀ _ hn']

theorem clean_of_trace {A : YMFlow.Lib.SUChart.Mat N} (h : A.trace = 0) : clean A = A := by
  simp [clean, h]

theorem comm_clean (A B : YMFlow.Lib.SUChart.Mat N) : comm (clean A) (clean B) = comm A B := by
  simp only [clean, comm, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [smul_smul, smul_smul, mul_comm (B.trace / (N : ℂ))]
  abel

theorem star_trace (A : YMFlow.Lib.SUChart.Mat N) : (star A).trace = star A.trace := trace_conjTranspose A

def part (A : YMFlow.Lib.SUChart.Mat N) (h : A.trace = 0) : Lie N :=
  ⟨(2⁻¹ : ℝ) • (A - star A), by
    refine ⟨?_, ?_⟩
    · simp [star_smul, star_sub, ← smul_neg, neg_sub]
    · simp [trace_smul, trace_sub, star_trace, h]⟩

theorem part_mat (A : YMFlow.Lib.SUChart.Mat N) (h : A.trace = 0) :
    (part A h).mat = (2⁻¹ : ℝ) • (A - star A) := rfl

theorem trace_I (A : YMFlow.Lib.SUChart.Mat N) (h : A.trace = 0) : ((-Complex.I) • A).trace = 0 := by
  simp [trace_smul, h]

theorem parts (A : YMFlow.Lib.SUChart.Mat N) (h : A.trace = 0) :
    (part A h).mat + Complex.I • (part ((-Complex.I) • A) (trace_I A h)).mat = A := by
  simp only [part_mat, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  linear_combination -((A i j + star A i j) / 2) * Complex.I_sq

theorem part_recombine (X Y : Lie N) (h : (X.mat + Complex.I • Y.mat).trace = 0) :
    part (X.mat + Complex.I • Y.mat) h = X := by
  apply mat_injective
  simp only [part_mat, star_add, star_smul, skew, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
    neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

theorem part_recombine_I (X Y : Lie N) (h : ((-Complex.I) • (X.mat + Complex.I • Y.mat)).trace = 0) :
    part ((-Complex.I) • (X.mat + Complex.I • Y.mat)) h = Y := by
  have he : (-Complex.I) • (X.mat + Complex.I • Y.mat) = Y.mat + Complex.I • (-X).mat := by
    change (-Complex.I) • (X.mat + Complex.I • Y.mat) = Y.mat + Complex.I • (-X.mat)
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg, add_comm]
  revert h
  rw [he]
  exact part_recombine Y (-X)

def extend (L : Lie N →ₗ[ℝ] Lie N) (A : YMFlow.Lib.SUChart.Mat N) : YMFlow.Lib.SUChart.Mat N :=
  (L (part (clean A) (clean_trace A))).mat +
    Complex.I • (L (part ((-Complex.I) • clean A) (trace_I _ (clean_trace A)))).mat

theorem extend_parts (L : Lie N →ₗ[ℝ] Lie N) (X Y : Lie N) :
    extend L (X.mat + Complex.I • Y.mat) = (L X).mat + Complex.I • (L Y).mat := by
  have ht : (X.mat + Complex.I • Y.mat).trace = 0 := by
    simp [trace_add, trace_smul, traceless]
  unfold extend
  generalize_proofs hp hq
  revert hp hq
  rw [clean_of_trace ht]
  intro hp hq
  rw [part_recombine X Y hp, part_recombine_I X Y hq]

theorem extend_lie (L : Lie N →ₗ[ℝ] Lie N) (X : Lie N) :
    extend L X.mat = (L X).mat := by
  simpa only [show (0 : Lie N).mat = 0 from rfl, map_zero, smul_zero, add_zero]
    using extend_parts L X 0

theorem split_clean (A : YMFlow.Lib.SUChart.Mat N) :
    ∃ X Y : Lie N, clean A = X.mat + Complex.I • Y.mat :=
  ⟨_, _, (parts (clean A) (clean_trace A)).symm⟩

theorem comm_parts (X Y Z W : Lie N) :
    comm (X.mat + Complex.I • Y.mat) (Z.mat + Complex.I • W.mat) =
      (lieComm X Z - lieComm Y W).mat + Complex.I • (lieComm X W + lieComm Y Z).mat := by
  change _ = (comm X.mat Z.mat - comm Y.mat W.mat) +
    Complex.I • (comm X.mat W.mat + comm Y.mat Z.mat)
  simp only [comm_add_left, comm_add_right, comm_smul_left, comm_smul_right, smul_smul,
    Complex.I_mul_I, neg_one_smul, smul_add]
  abel

theorem extend_comm_parts (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    (X Y Z W : Lie N) :
    extend L (comm (X.mat + Complex.I • Y.mat) (Z.mat + Complex.I • W.mat)) =
      comm (X.mat + Complex.I • Y.mat) ((L Z).mat + Complex.I • (L W).mat) := by
  rw [comm_parts X Y, extend_parts, comm_parts X Y]
  simp only [map_sub, map_add, comm_equivariant L hL]

theorem comm_clean_left (A B : YMFlow.Lib.SUChart.Mat N) : comm (clean A) B = comm A B := by
  simp [clean, comm, sub_mul, mul_sub]

theorem extend_clean (L : Lie N →ₗ[ℝ] Lie N) (A : YMFlow.Lib.SUChart.Mat N) :
    extend L (clean A) = extend L A := by
  unfold extend
  generalize_proofs hp hq hr hs
  revert hp hq
  rw [clean_of_trace (clean_trace A)]
  intros
  rfl

theorem extend_comm (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    (A B : YMFlow.Lib.SUChart.Mat N) : extend L (comm A B) = comm A (extend L B) := by
  obtain ⟨X, Y, hA⟩ := split_clean A
  obtain ⟨Z, W, hB⟩ := split_clean B
  rw [← comm_clean A B, ← extend_clean L B, ← comm_clean_left A (extend L (clean B)),
    hA, hB, extend_parts, extend_comm_parts L hL]

theorem extend_neg_unit (L : Lie N →ₗ[ℝ] Lie N) (A : YMFlow.Lib.SUChart.Mat N) :
    extend L (-A) = -extend L A := by
  obtain ⟨X, Y, hA⟩ := split_clean A
  have hc : clean (-A) = -clean A := by
    simp [clean, trace_neg, neg_div, neg_smul, sub_eq_add_neg, add_comm]
  rw [← extend_clean L (-A), ← extend_clean L A, hc, hA, extend_parts]
  have he : -(X.mat + Complex.I • Y.mat) = (-X).mat + Complex.I • (-Y).mat := by
    change _ = -X.mat + Complex.I • (-Y.mat)
    rw [neg_add, smul_neg]
  rw [he, extend_parts, map_neg, map_neg]
  change - (L X).mat + Complex.I • (- (L Y).mat) = _
  rw [smul_neg, neg_add]

theorem extend_comm_swap (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    (A B : YMFlow.Lib.SUChart.Mat N) : comm A (extend L B) = comm (extend L A) B := by
  calc
    comm A (extend L B) = extend L (comm A B) := (extend_comm L hL A B).symm
    _ = extend L (-comm B A) := by rw [comm_neg_swap A B]
    _ = -comm B (extend L A) := by rw [extend_neg_unit, extend_comm L hL]
    _ = comm (extend L A) B := (comm_neg_swap _ _).symm

abbrev unit (i j : Fin N) : YMFlow.Lib.SUChart.Mat N := Matrix.single i j 1

theorem unit_mul (i j k : Fin N) : unit i j * unit j k = unit i k := by
  simp

theorem diag_comm_unit {i j : Fin N} (h : i ≠ j) :
    comm (unit i i) (unit i j) = unit i j ∧
    comm (unit j j) (unit i j) = -(unit i j) := by
  simp [comm, single_mul_single_of_ne, h.symm]

theorem diag_eigen_entry {i j : Fin N} (hij : i ≠ j) {A : YMFlow.Lib.SUChart.Mat N}
    (hi : comm (unit i i) A = A) (hj : comm (unit j j) A = -A) :
    A = A i j • unit i j := by
  ext a b
  have ha := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M a b) hi
  have hb := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M a b) hj
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      simp
    · have hzero : A i b = 0 := by
        simpa [comm, Matrix.sub_apply, Matrix.neg_apply, hij, hbj] using hb.symm
      simp [single, hzero, Ne.symm hbj]
  · have hzero : A a b = 0 := by
      by_cases hbi : b = i
      · subst b
        simp [comm, Matrix.sub_apply, hai] at ha
        linear_combination -ha / 2
      · simpa [comm, Matrix.sub_apply, hai, hbi] using ha.symm
    simp [single, Ne.symm hai, hzero]

theorem extend_unit (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    {i j : Fin N} (h : i ≠ j) :
    extend L (unit i j) = (extend L (unit i j)) i j • unit i j := by
  obtain ⟨hi, hj⟩ := diag_comm_unit h
  apply diag_eigen_entry h
  · rw [← extend_comm L hL, hi]
  · rw [← extend_comm L hL, hj, extend_neg_unit]

def weight (L : Lie N →ₗ[ℝ] Lie N) (i j : Fin N) : ℂ :=
  extend L (unit i j) i j

theorem weight_swap (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    {i j : Fin N} (hij : i ≠ j) : weight L i j = weight L j i := by
  have h := extend_comm_swap L hL (unit i j) (unit j i)
  rw [extend_unit L hL hij, extend_unit L hL hij.symm, comm_smul_left, comm_smul_right] at h
  have he := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M i i) h
  simp only [comm, Matrix.smul_apply, Matrix.sub_apply, unit_mul] at he
  simpa [single, hij.symm, weight] using he.symm

theorem weight_chain (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    weight L i j = weight L j k := by
  have h := extend_comm_swap L hL (unit i j) (unit j k)
  rw [extend_unit L hL hij, extend_unit L hL hjk, comm_smul_left, comm_smul_right] at h
  have he := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M i k) h
  simpa [comm, Matrix.smul_apply, single_mul_single_of_ne, hik.symm, weight] using he.symm

theorem weight_row (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) :
    weight L i j = weight L i k := by
  by_cases hjk : j = k
  · subst k
    rfl
  · rw [weight_swap L hL hij]
    exact weight_chain L hL hij.symm hik hjk

theorem weight_all (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X))
    {i j a b : Fin N} (hij : i ≠ j) (hab : a ≠ b) :
    weight L i j = weight L a b := by
  by_cases hia : i = a
  · subst a
    exact weight_row L hL hij hab
  · calc
      _ = weight L i a := weight_row L hL hij hia
      _ = weight L a i := weight_swap L hL hia
      _ = _ := weight_row L hL (Ne.symm hia) hab

theorem central_zero (A : YMFlow.Lib.SUChart.Mat N) (ht : A.trace = 0)
    (hA : ∀ i j : Fin N, i ≠ j → comm (unit i j) A = 0) : A = 0 := by
  have hoff (i j : Fin N) (hij : i ≠ j) : A i j = 0 := by
    have he := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M j j) (hA j i hij.symm)
    simpa [comm, Matrix.sub_apply, hij.symm] using he
  have hd (i j : Fin N) : A i i = A j j := by
    by_cases hij : i = j
    · subst j
      rfl
    · have he := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M i j) (hA i j hij)
      exact (sub_eq_zero.mp (by simpa [comm, Matrix.sub_apply] using he)).symm
  ext i j
  by_cases hij : i = j
  · subst j
    have hs : A.trace = (N : ℂ) * A i i := by
      simp only [trace, diag_apply, hd _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    exact (mul_eq_zero.mp (hs.symm.trans ht)).resolve_left hn
  · exact hoff i j hij

theorem scalar_complex (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X)) :
    ∃ c : ℂ, ∀ X : Lie N, (L X).mat = c • X.mat := by
  by_cases hn : ∃ i j : Fin N, i ≠ j
  · obtain ⟨i, j, hij⟩ := hn
    refine ⟨weight L i j, fun X => ?_⟩
    apply sub_eq_zero.mp
    apply central_zero
    · simp [trace_sub, trace_smul, traceless]
    · intro a b hab
      rw [← extend_lie L X, sub_eq_add_neg, comm_add_right, ← neg_one_smul ℂ,
        comm_smul_right, comm_smul_right, extend_comm_swap L hL,
        extend_unit L hL hab, comm_smul_left]
      change weight L a b • comm (unit a b) X.mat +
        (-1 : ℂ) • (weight L i j • comm (unit a b) X.mat) = 0
      rw [weight_all L hL hab hij, neg_one_smul, add_neg_cancel]
  · refine ⟨0, fun X => ?_⟩
    rw [zero_smul]
    apply central_zero _ (traceless _)
    intro i j hij
    exact (hn ⟨i, j, hij⟩).elim

theorem real_scalar (L : Lie N →ₗ[ℝ] Lie N)
    (hL : ∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X)) :
    ∃ c : ℝ, L = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := scalar_complex L hL
  refine ⟨c.re, ?_⟩
  ext X
  apply mat_injective
  change (L X).mat = c.re • X.mat
  have hstar := congrArg star (hc X)
  rw [skew, star_smul, skew, smul_neg, neg_inj] at hstar
  have he := (hc X).symm.trans hstar
  rw [hc X]
  ext i j
  have hj := congrArg (fun M : YMFlow.Lib.SUChart.Mat N => M i j) he
  simp only [Matrix.smul_apply, smul_eq_mul] at hj
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hconj : c + star c = 2 * (c.re : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  linear_combination hj / 2 + (hconj * X.mat i j) / 2

theorem invariant_zero (X : Lie N) (hX : ∀ V : SU N, adSU V X = X) : X = 0 := by
  apply mat_injective
  change X.mat = 0
  apply central_zero _ (traceless X)
  intro i j _
  obtain ⟨Y, Z, he⟩ := split_clean (unit i j)
  rw [← comm_clean_left, he, comm_add_left, comm_smul_left, fixed_comm X hX Y,
    fixed_comm X hX Z, smul_zero, add_zero]

theorem ad_surjective (V : SU N) : Function.Surjective (adSU V) := by
  intro X
  refine ⟨adSU (star V) X, ?_⟩
  apply mat_injective
  let U : YMFlow.Lib.SUChart.Mat N := V
  have hU : U * star U = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  change U * (star U * X.mat * star (star U)) * star U = X.mat
  rw [star_star]
  calc
    _ = (U * star U) * X.mat * (U * star U) := by simp only [mul_assoc]
    _ = _ := by rw [hU, one_mul, mul_one]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- `|V|` of a matrix (the formula of `absSU`). -/
noncomputable def absMat (M : YMFlow.Lib.SUChart.Mat N) : ℝ := Real.sqrt (2 * (1 - (M.trace).re / N))

theorem absSU_eq (V : SU N) : absSU V = absMat (V : YMFlow.Lib.SUChart.Mat N) := rfl

theorem continuous_absMat : Continuous (absMat : YMFlow.Lib.SUChart.Mat N → ℝ) := by
  have h : Continuous fun M : YMFlow.Lib.SUChart.Mat N => M.trace :=
    (Matrix.traceLinearMap (Fin N) ℝ ℂ).continuous_of_finiteDimensional
  exact Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp h).div_const _)))

theorem absMat_one (hN : N ≠ 0) : absMat (1 : YMFlow.Lib.SUChart.Mat N) = 0 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [absMat, Matrix.trace_one, this]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}
variable {c₁ : ℝ} {L : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N}

theorem subsingleton_SU (hN : N < 2) : Subsingleton (SU N) := by
  refine ⟨fun V W => ?_⟩
  have key : ∀ Z : SU N, Z = 1 := fun Z => by
    apply Subtype.ext
    interval_cases N
    · ext i; exact i.elim0
    · have hd : (Z : YMFlow.Lib.SUChart.Mat 1).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 Z.2).2
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simpa using hd
  rw [key V, key W]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem exists_idx (hN : 2 ≤ N) : Nonempty (LieIdx N) := by
  obtain ⟨X, hX⟩ := YMFlow.Lib.SUChart.lie_nontrivial hN
  have : 0 < Module.finrank ℝ (Lie N) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨X, hX⟩
  exact ⟨⟨0, this⟩⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem invariant_bilinear (B : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ)
    (hB : ∀ (V : SU N) (X Y : Lie N), B (adSU V X) (adSU V Y) = B X Y) :
    ∃ c : ℝ, ∀ X Y : Lie N, B X Y = c * inner ℝ X Y := by
  let L := representB B
  have hrep (X Y : Lie N) : inner ℝ (L X) Y = B X Y := represent_spec _ _
  have hL (V : SU N) (X : Lie N) : L (adSU V X) = adSU V (L X) := by
    apply ext_inner_right ℝ
    intro Y
    obtain ⟨Z, rfl⟩ := ad_surjective V Y
    rw [hrep, YMFlow.Lib.SUChart.ad_inner, hrep, hB]
  obtain ⟨c, hc⟩ := real_scalar L hL
  refine ⟨c, fun X Y => ?_⟩
  rw [← hrep, hc]
  exact real_inner_smul_left X Y c

theorem invariant_functional (f : Lie N →ₗ[ℝ] ℝ)
    (hf : ∀ (V : SU N) (X : Lie N), f (adSU V X) = f X) : f = 0 := by
  let X := represent f
  have hX (V : SU N) : adSU V X = X := by
    apply ext_inner_right ℝ
    intro Y
    obtain ⟨Z, rfl⟩ := ad_surjective V Y
    rw [YMFlow.Lib.SUChart.ad_inner]
    change inner ℝ (represent f) Z = inner ℝ (represent f) (adSU V Z)
    rw [represent_spec, represent_spec, hf]
  have hz : X = 0 := invariant_zero X hX
  apply LinearMap.ext
  intro Y
  change f Y = 0
  rw [← represent_spec]
  change inner ℝ X Y = 0
  rw [hz, inner_zero_left]

theorem commutant : ∀ (N : ℕ), _root_.YMFlow.Commutant.Stmt N := by
  intro N
  exact ⟨real_scalar, invariant_bilinear, invariant_zero, invariant_functional⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Matrix
variable {N : ℕ}
open scoped Matrix.Norms.Frobenius

/-- `‖V - 1‖² = 2N - 2 Re tr V`. -/
theorem frob_sq_sub_one (V : SU N) :
    ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ^ 2 = 2 * N - 2 * (V : Matrix (Fin N) (Fin N) ℂ).trace.re := by
  rw [frob_sq]
  have h : ((V : Matrix (Fin N) (Fin N) ℂ) - 1)ᴴ * ((V : Matrix (Fin N) (Fin N) ℂ) - 1) =
      2 • (1 : Matrix (Fin N) (Fin N) ℂ) - ((V : Matrix (Fin N) (Fin N) ℂ) + (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    have := YMFlow.Lib.SUChart.star_mul_self' V
    rw [Matrix.star_eq_conjTranspose] at this
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, this]
    rw [two_smul]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_conjTranspose]
  simp [Complex.sub_re, Complex.add_re]
  ring

end YMFlow.Lib.Misc
