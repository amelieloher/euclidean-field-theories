module

public import YMFlow.Defs.Group
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# A smooth local inverse of the matrix exponential (helper)

The inverse function theorem for `exp` on the complex `N × N` matrices (Frobenius norm; the derivative
of `exp` at `0` is the identity) gives `Λ`, a `C^∞` map near `1` with `Λ(exp Y) = Y` near `0` and
`exp(Λ V) = V` near `1`. For `V ∈ SU(N)` near `1`, `Λ V` lies in `𝔰𝔲(N)`: exp is injective near `0`,
`exp(Λ V)* = V* = V⁻¹ = exp(-Λ V)`, so `Λ V` is skew-Hermitian, and its trace `s` has `exp s = det V = 1`
and is small, so `s = 0`.
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Lowest

/-- A skew-Hermitian small matrix `Y` with `det (exp Y) = 1` and `‖tr Y‖ < 2π` has trace zero. -/
theorem trace_eq_zero_of_det_exp {N : ℕ} {Y : Matrix (Fin N) (Fin N) ℂ} (hY : star Y = -Y)
    (hdet : (exp Y).det = 1) (hs : ‖Y.trace‖ < 2 * Real.pi) : Y.trace = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [Matrix.trace]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  set s := Y.trace with hsdef
  have hstar : star s = -s := by
    rw [hsdef, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hY, Matrix.trace_neg]
  set Y₀ : Matrix (Fin N) (Fin N) ℂ := Y - (s / N) • 1 with hY₀
  have ht0 : Y₀.trace = 0 := by
    rw [hY₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    field_simp
    exact sub_self _
  have hdet0 : (exp Y₀).det = 1 := by
    simpa using YMFlow.det_exp_smul Y₀ ht0 1
  have hexp : exp Y = exp Y₀ * (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) (Complex.exp (s / N))) := by
    have h1 : Y = Y₀ + algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) (s / N) := by
      rw [hY₀, Algebra.algebraMap_eq_smul_one]; abel
    conv_lhs => rw [h1]
    rw [Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _)]
    congr 1
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ) (s / N)).symm
  rw [hexp, Matrix.det_mul, hdet0, one_mul, Algebra.algebraMap_eq_smul_one, Matrix.det_smul,
    Matrix.det_one, Fintype.card_fin, mul_one, ← Complex.exp_nat_mul] at hdet
  have hexps : Complex.exp s = 1 := by
    rw [← hdet]; congr 1; field_simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexps
  have hm0 : m = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
      exact_mod_cast this
    have h3 : ‖s‖ = |(m : ℝ)| * (2 * Real.pi) := by
      rw [hm, norm_mul, norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  rw [hm, hm0]; simp

/-- For `V ∈ SU(N)` with `exp Y = V`, `Y` small and `Y*`, `-Y` in the injectivity set of `exp`, `Y ∈ 𝔰𝔲(N)`. -/
theorem mem_lieSub_of_exp {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hinj : Set.InjOn exp S) {Y : Matrix (Fin N) (Fin N) ℂ} (hsY : star Y ∈ S)
    (hnY : -Y ∈ S) (htr : ‖Y.trace‖ < 2 * Real.pi) (W : SU N)
    (hW : exp Y = (W : Matrix (Fin N) (Fin N) ℂ)) : Y ∈ lieSub N := by
  have hWu : (W : Matrix (Fin N) (Fin N) ℂ) * star (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have h1 : exp (-Y) * (W : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [← hW, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Y))]
    simp
  have h2 : star (W : Matrix (Fin N) (Fin N) ℂ) = exp (-Y) :=
    (left_inv_eq_right_inv h1 hWu).symm
  have h3 : exp (star Y) = exp (-Y) := by
    rw [← h2, ← hW]
    exact Matrix.exp_conjTranspose Y
  have hsk : star Y = -Y := hinj hsY hnY h3
  refine ⟨hsk, trace_eq_zero_of_det_exp hsk ?_ htr⟩
  rw [hW]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp W.2).2

theorem exists_log (N : ℕ) : ∃ Λ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ,
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 1 ∧
    (∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), Λ (exp Y) = Y) ∧
    (∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), exp (Λ V) = V) ∧
    (∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ∀ W : SU N,
      (W : Matrix (Fin N) (Fin N) ℂ) = V → Λ V ∈ lieSub N) := by
  have h0 : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → _)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ) 0 :=
    hasStrictFDerivAt_exp_zero
  let e := h0.toOpenPartialHomeomorph NormedSpace.exp
  have he : ∀ X, e X = exp X := fun X => rfl
  have hsrc : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ e.source := h0.mem_toOpenPartialHomeomorph_source
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) = e 0 := by rw [he, NormedSpace.exp_zero]
  have htar : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ e.target := by
    rw [h1]; exact e.map_source hsrc
  have hl0 : e.symm 1 = 0 := by rw [h1, e.left_inv hsrc]
  have hexp : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), exp (e.symm V) = V := by
    filter_upwards [e.open_target.mem_nhds htar] with V hV
    exact e.right_inv hV
  have hdiff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm 1 := by
    refine e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ _) htar ?_ ?_
    · rw [hl0]; exact h0.hasFDerivAt
    · rw [hl0]; exact (NormedSpace.exp_analytic (𝕂 := ℝ) 0).contDiffAt
  have hcont : Tendsto e.symm (𝓝 1) (𝓝 0) := by
    have := hdiff.continuousAt
    rw [ContinuousAt, hl0] at this
    exact this
  refine ⟨e.symm, hdiff, ?_, hexp, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hsrc] with Y hY
    exact e.left_inv hY
  · have hS : e.source ∈ 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ) := e.open_source.mem_nhds hsrc
    have hA : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), Y ∈ e.source ∧ star Y ∈ e.source ∧
        -Y ∈ e.source ∧ ‖Y.trace‖ < 2 * Real.pi := by
      have c1 : ContinuousAt (fun Y : Matrix (Fin N) (Fin N) ℂ => star Y) 0 :=
        continuous_star.continuousAt
      have c2 : ContinuousAt (fun Y : Matrix (Fin N) (Fin N) ℂ => -Y) 0 :=
        continuous_neg.continuousAt
      have c3 : ContinuousAt (fun Y : Matrix (Fin N) (Fin N) ℂ => ‖Y.trace‖) 0 :=
        (continuous_norm.comp (Continuous.matrix_trace continuous_id)).continuousAt
      have e2 : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), star Y ∈ e.source :=
        c1.eventually_mem (by simpa using hS)
      have e3 : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), -Y ∈ e.source :=
        c2.eventually_mem (by simpa using hS)
      have e4 : ∀ᶠ Y in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), ‖Y.trace‖ < 2 * Real.pi := by
        have : Tendsto (fun Y : Matrix (Fin N) (Fin N) ℂ => ‖Y.trace‖) (𝓝 0) (𝓝 0) := by
          simpa using c3.tendsto
        exact this.eventually_lt_const (by positivity)
      filter_upwards [hS, e2, e3, e4] with Y a b c d using ⟨a, b, c, d⟩
    filter_upwards [hcont.eventually hA, hexp] with V hV hVe W hW
    obtain ⟨_, h2, h3, h4⟩ := hV
    exact mem_lieSub_of_exp (e.injOn) h2 h3 h4 W (by rw [hVe]; exact hW.symm)

end YMFlow.M1.Lowest
