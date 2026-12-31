module

public import YMFlow.M1.Proofs.Analytic.PartB
public import Mathlib.Analysis.CStarAlgebra.Matrix
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06

/-!
# Operator norms of `4 × 4` matrices (helper of Analytic)

`mnorm X ≤ opNorm X ≤ 8 mnorm X`, and `opNorm (M - 1) ≤ 1/2` gives `M` invertible with
`opNorm M⁻¹ ≤ 2`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix WithLp

theorem norm_E_apply (X : Matrix Dir Dir ℂ) (v : Dir → ℂ) :
    ‖(toLp 2 (X *ᵥ v) : EuclideanSpace ℂ Dir)‖ ≤
      opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ Dir)‖ := by
  unfold opNorm
  have := (Matrix.toEuclideanCLM (n := Dir) (𝕜 := ℂ) X).le_opNorm (toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp] at this
  exact this

theorem opNorm_nonneg (X : Matrix Dir Dir ℂ) : 0 ≤ opNorm X := norm_nonneg _

theorem opNorm_le_mnorm (X : Matrix Dir Dir ℂ) : opNorm X ≤ 8 * mnorm X := by
  unfold opNorm
  have hm := Lib.Torus.mnorm_nonneg X
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : ∀ j, ‖x j‖ ≤ ‖x‖ := fun j => PiLp.norm_apply_le x j
  have hy : ∀ i, ‖(Matrix.toEuclideanCLM (n := Dir) (𝕜 := ℂ) X x) i‖ ≤ 4 * mnorm X * ‖x‖ := by
    intro i
    rw [show (Matrix.toEuclideanCLM (n := Dir) (𝕜 := ℂ) X x) i = (X *ᵥ ofLp x) i from rfl,
      Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Dir, mnorm X * ‖x‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul (Lib.Misc.norm_entry_le_mnorm X i j) (hx j) (norm_nonneg _) hm
      _ = 4 * mnorm X * ‖x‖ := by rw [Finset.sum_const, Lib.Misc.card_dir]; simp; ring
  rw [EuclideanSpace.norm_eq]
  calc _ ≤ √(∑ _i : Dir, (4 * mnorm X * ‖x‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy i) 2)
    _ = 8 * mnorm X * ‖x‖ := by
      rw [Finset.sum_const, Lib.Misc.card_dir, nsmul_eq_mul,
        show ((4 : ℕ) : ℝ) * (4 * mnorm X * ‖x‖) ^ 2 = (8 * mnorm X * ‖x‖) ^ 2 by push_cast; ring]
      exact Real.sqrt_sq (by positivity)

theorem mnorm_le_opNorm (X : Matrix Dir Dir ℂ) : mnorm X ≤ opNorm X := by
  refine Lib.Misc.mnorm_le (opNorm_nonneg _) fun i j => ?_
  have h := norm_E_apply X (Pi.single j 1)
  have e1 : ‖(toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ Dir)‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Dir => ℂ) j (1 : ℂ)).trans norm_one
  rw [e1, mul_one] at h
  have h2 := PiLp.norm_apply_le (toLp 2 (X *ᵥ Pi.single j 1) : EuclideanSpace ℂ Dir) i
  have e2 : (toLp 2 (X *ᵥ Pi.single j 1) : EuclideanSpace ℂ Dir) i = X i j := by
    simp
  rw [e2] at h2
  exact h2.trans h

theorem norm_le_two_mul (M : Matrix Dir Dir ℂ) (hM : opNorm (M - 1) ≤ 1 / 2) (v : Dir → ℂ) :
    ‖(toLp 2 v : EuclideanSpace ℂ Dir)‖ ≤ 2 * ‖(toLp 2 (M *ᵥ v) : EuclideanSpace ℂ Dir)‖ := by
  have h1 := norm_E_apply (M - 1) v
  have e : (M - 1) *ᵥ v = M *ᵥ v - v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e] at h1
  have h2 : ‖(toLp 2 v : EuclideanSpace ℂ Dir)‖ ≤ ‖(toLp 2 (M *ᵥ v) : EuclideanSpace ℂ Dir)‖ +
      ‖(toLp 2 (M *ᵥ v - v) : EuclideanSpace ℂ Dir)‖ := by
    have : (toLp 2 v : EuclideanSpace ℂ Dir) =
        toLp 2 (M *ᵥ v) - toLp 2 (M *ᵥ v - v) := by
      rw [← WithLp.toLp_sub]; congr 1; abel
    rw [this]; exact norm_sub_le _ _
  have := norm_nonneg (toLp 2 v : EuclideanSpace ℂ Dir)
  have := opNorm_nonneg (M - 1)
  nlinarith

theorem inv_facts {M : Matrix Dir Dir ℂ} (hM : opNorm (M - 1) ≤ 1 / 2) :
    IsUnit M.det ∧ opNorm M⁻¹ ≤ 2 := by
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h := norm_le_two_mul M hM v
    rw [hMv] at h
    have h3 : ‖(toLp 2 (0 : Dir → ℂ) : EuclideanSpace ℂ Dir)‖ = 0 := by simp
    have h4 : (toLp 2 v : EuclideanSpace ℂ Dir) = 0 := norm_le_zero_iff.1 (by linarith)
    exact hv (by simpa using congrArg WithLp.ofLp h4)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨hu, ?_⟩
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  have h := norm_le_two_mul M hM (M⁻¹ *ᵥ ofLp x)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
  exact h

/-! ## Entrywise bounds for vectors -/

theorem norm_vecMul_le (X : Matrix Dir Dir ℂ) {h : Dir → ℂ} {c : ℝ} (hh : ∀ i, ‖h i‖ ≤ c)
    (j : Dir) : ‖(h ᵥ* X) j‖ ≤ 4 * mnorm X * c := by
  rw [Matrix.vecMul, dotProduct]
  have hc : 0 ≤ c := (norm_nonneg _).trans (hh j)
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : Dir, mnorm X * c := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, mul_comm]; exact mul_le_mul (Lib.Misc.norm_entry_le_mnorm X i j) (hh i) (norm_nonneg _)
          (Lib.Torus.mnorm_nonneg _)
    _ = 4 * mnorm X * c := by rw [Finset.sum_const, Lib.Misc.card_dir]; simp; ring

theorem norm_quad_le (X : Matrix Dir Dir ℂ) {h : Dir → ℂ} {c : ℝ} (hh : ∀ i, ‖h i‖ ≤ c) :
    ‖h ⬝ᵥ (X *ᵥ h)‖ ≤ 16 * mnorm X * c ^ 2 := by
  rw [dotProduct]
  have hc : ∀ i, 0 ≤ c := fun i => (norm_nonneg _).trans (hh i)
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _i : Dir, c * (4 * mnorm X * c) := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (hh i) (Lib.Misc.norm_mulVec_le X hh i) (norm_nonneg _) (hc i)
    _ = 16 * mnorm X * c ^ 2 := by rw [Finset.sum_const, Lib.Misc.card_dir]; simp; ring

theorem mnorm_vecMulVec_le {u w : Dir → ℂ} {a c : ℝ} (hu : ∀ i, ‖u i‖ ≤ a) (hw : ∀ j, ‖w j‖ ≤ c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : mnorm (vecMulVec u w) ≤ a * c :=
  Lib.Misc.mnorm_le (mul_nonneg ha hc) fun i j => by
    rw [vecMulVec_apply, norm_mul]; exact mul_le_mul (hu i) (hw j) (norm_nonneg _) ha

theorem mnorm_diag_le {d : Dir → ℂ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c) :
    mnorm (diagonal d) ≤ c :=
  Lib.Misc.mnorm_le hc fun i j => by
    by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq]; exact hd i
    · rw [diagonal_apply_ne _ hij, norm_zero]; exact hc

theorem norm_hcheck_le {k : Dir → ℂ} (hk : ‖k‖ ≤ 1) (i : Dir) : ‖hcheck k i‖ ≤ 2 * ‖k‖ := by
  have hki : ‖k i‖ ≤ ‖k‖ := norm_le_pi_norm k i
  have hx : ‖k i / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_two]; linarith [norm_nonneg (k i)]
  have hb := Complex.sin_bound hx
  have hn : ‖k i / 2‖ = ‖k i‖ / 2 := by rw [norm_div, Complex.norm_two]
  rw [hn] at hb
  have h1 : ‖Complex.sin (k i / 2)‖ ≤ ‖k i‖ / 2 + (‖k i‖ / 2) ^ 3 / 6 + (‖k i‖ / 2) ^ 5 / 100 := by
    have e : Complex.sin (k i / 2) = (Complex.sin (k i / 2) - (k i / 2 - (k i / 2) ^ 3 / 6)) +
        (k i / 2 - (k i / 2) ^ 3 / 6) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖k i / 2 - (k i / 2) ^ 3 / 6‖ ≤ ‖k i‖ / 2 + (‖k i‖ / 2) ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      have e3 : ‖(k i / 2) ^ 3 / 6‖ = (‖k i‖ / 2) ^ 3 / 6 := by rw [norm_div, norm_pow, hn]; norm_num
      rw [e3, hn]
    linarith
  unfold hcheck
  rw [norm_mul, Complex.norm_two]
  have h0 := norm_nonneg (k i)
  have : ‖k i‖ ≤ 1 := hki.trans hk
  have h3 : (‖k i‖ / 2) ^ 3 / 6 + (‖k i‖ / 2) ^ 5 / 100 ≤ ‖k i‖ / 2 := by
    have : (‖k i‖ / 2) ^ 3 ≤ ‖k i‖ / 2 := by
      have : ‖k i‖ / 2 ≤ 1 := by linarith
      nlinarith [pow_le_one₀ (by positivity : 0 ≤ ‖k i‖ / 2) this (n := 2)]
    have : (‖k i‖ / 2) ^ 5 ≤ ‖k i‖ / 2 := by
      have : ‖k i‖ / 2 ≤ 1 := by linarith
      nlinarith [pow_le_one₀ (by positivity : 0 ≤ ‖k i‖ / 2) this (n := 4)]
    nlinarith
  linarith

end YMFlow.M1.Analytic
