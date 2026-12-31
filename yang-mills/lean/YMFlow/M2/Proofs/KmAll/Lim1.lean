module

public import YMFlow.M2.Proofs.KmAll.Rate
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06

/-!
# KmAll: limits — closed bounds, convergence of the symbols, existence of the limits

The Loewner order and the bounds in `mnorm` are closed; the symbols converge when the coefficients
converge under a common summable bound (`tendsto_tsum_of_dominated_convergence`); the coefficients of
`K_m` and the symbols `Ĝ_m(k)` (`|h(k)|² ≠ 0`) are Cauchy by the rates, so the limits `K_∞` (S6
`IsKinf`) and `Ĝ_∞` (S6 `IsGhatInf`) exist.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix Filter Topology
open scoped ComplexOrder MatrixOrder ENNReal

/-! ## Closed bounds -/

theorem continuous_mnorm : Continuous mnorm := by
  unfold mnorm; exact continuous_norm.comp continuous_id

theorem psd_of_tendsto {M : ℕ → Matrix Dir Dir ℂ} {L : Matrix Dir Dir ℂ}
    (h : Tendsto M atTop (𝓝 L)) (hM : ∀ n, (M n).PosSemidef) : L.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have h1 : Tendsto (fun n => (M n)ᴴ) atTop (𝓝 Lᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto L).comp h
    have h2 : (fun n => (M n)ᴴ) = M := funext fun n => (hM n).isHermitian.eq
    rw [h2] at h1
    exact tendsto_nhds_unique h1 h
  · have hc : Continuous fun A : Matrix Dir Dir ℂ => star x ⬝ᵥ (A *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto' ((hc.tendsto L).comp h) fun n =>
      (hM n).dotProduct_mulVec_nonneg x

theorem le_of_tendsto_loewner {M : ℕ → Matrix Dir Dir ℂ} {L A : Matrix Dir Dir ℂ}
    (h : Tendsto M atTop (𝓝 L)) (hA : ∀ n, A ≤ M n) : A ≤ L :=
  Matrix.le_iff.2 (psd_of_tendsto (h.sub tendsto_const_nhds) fun n => Matrix.le_iff.1 (hA n))

theorem ge_of_tendsto_loewner {M : ℕ → Matrix Dir Dir ℂ} {L A : Matrix Dir Dir ℂ}
    (h : Tendsto M atTop (𝓝 L)) (hA : ∀ n, M n ≤ A) : L ≤ A :=
  Matrix.le_iff.2 (psd_of_tendsto (tendsto_const_nhds.sub h) fun n => Matrix.le_iff.1 (hA n))

theorem mnorm_le_of_tendsto {M : ℕ → Matrix Dir Dir ℂ} {L : Matrix Dir Dir ℂ} {B : ℝ}
    (h : Tendsto M atTop (𝓝 L)) (hB : ∀ n, mnorm (M n) ≤ B) : mnorm L ≤ B :=
  le_of_tendsto' ((continuous_mnorm.tendsto L).comp h) hB

theorem tendsto_matrix {M : ℕ → Matrix Dir Dir ℂ} {L : Matrix Dir Dir ℂ}
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j))) : Tendsto M atTop (𝓝 L) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

/-! ## Convergence of the symbols -/

theorem tendsto_symbolK {F : ℕ → Kern} {Y : Kern} {A μ : ℝ} (hμ : 0 < μ)
    (hF : ∀ e e', Tendsto (fun n => F n e e') atTop (𝓝 (Y e e')))
    (hd : ∀ n, Decay (F n) A μ) (k : Dir → ℝ) :
    Tendsto (fun n => (F n).symbolK k) atTop (𝓝 (Y.symbolK k)) := by
  refine tendsto_matrix fun i j => ?_
  simp only [Lib.Torus.symbolK_apply]
  refine tendsto_tsum_of_dominated_convergence (bound := fun z : Pt ℤ =>
    A * Real.exp (-(3 * μ * (pdist 0 z : ℝ)))) ?_ (fun z => ?_) (Eventually.of_forall fun n z => ?_)
  · have := (summable_expd (by linarith : 0 < 3 * μ)).mul_left A
    simpa [mul_assoc] using this
  · exact ((Complex.continuous_ofReal.tendsto _).comp (hF (0, i) (z, j))).mul_const _
  · rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hd n (0, i) (z, j)

/-! ## Existence of the limits -/

theorem cauchy_of_rate {s : ℕ → ℝ} {B β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : ∀ m n, |s (m + n) - s m| ≤ B * β ^ m) : ∃ L, Tendsto s atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun m => B * β ^ m)
    (fun m n hmn => ?_) ?_)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Real.dist_eq, abs_sub_comm]
    exact h m j
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul B

theorem cauchy_of_rate_c {s : ℕ → ℂ} {B β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : ∀ m n, ‖s (m + n) - s m‖ ≤ B * β ^ m) : ∃ L, Tendsto s atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun m => B * β ^ m)
    (fun m n hmn => ?_) ?_)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [dist_eq_norm, norm_sub_rev]
    exact h m j
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul B

theorem tendsto_shift {s : ℕ → ℝ} {L : ℝ} (h : Tendsto s atTop (𝓝 L)) (m : ℕ) :
    Tendsto (fun n => s (m + n)) atTop (𝓝 L) := by
  have := (tendsto_add_atTop_iff_nat m).2 h
  simpa [add_comm] using this

theorem tendsto_shift_m {s : ℕ → Matrix Dir Dir ℂ} {L : Matrix Dir Dir ℂ}
    (h : Tendsto s atTop (𝓝 L)) (m : ℕ) : Tendsto (fun n => s (m + n)) atTop (𝓝 L) := by
  have := (tendsto_add_atTop_iff_nat m).2 h
  simpa [add_comm] using this

theorem wnorm_sub_comm (X Y : Kern) (ν : ℝ) : (X - Y).wnorm ν = (Y - X).wnorm ν := by
  have h : ∀ a b : ℝ, ‖a - b‖₊ = ‖b - a‖₊ := fun a b => by
    rw [← nnnorm_neg, neg_sub]
  unfold Kern.wnorm
  simp only [Pi.sub_apply, h]

namespace Hyp

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (H : Hyp K)

theorem hβ0 : (0 : ℝ) ≤ (K.b : ℝ)⁻¹ := by positivity

theorem hβ1 : (K.b : ℝ)⁻¹ < 1 := by
  have : (3 : ℝ) ≤ K.b := by exact_mod_cast K.three_le_b
  rw [inv_lt_one₀ (by linarith)]; linarith

include H in
theorem coef_rate (m n : ℕ) (e e' : Link ℤ) :
    |Kseq K.params (m + n) e e' - Kseq K.params m e e'| ≤ H.C * ((K.b : ℝ)⁻¹) ^ m :=
  abs_le_of_wnorm H.hν.le (mul_nonneg H.hC.le (pow_nonneg hβ0 m)) (H.kseq_rate m n) e e'

include H in
theorem exists_kinf : ∃ Kinf : Kern, IsKinf K.params Kinf := by
  have h := fun e e' => cauchy_of_rate (s := fun m => Kseq K.params m e e') hβ0 hβ1
    (H.coef_rate · · e e')
  choose L hL using h
  exact ⟨L, hL⟩

omit H in
theorem hsq_of_indm {k : Dir → ℝ} (h : ∀ m, InDm K.b m (realK k)) : hsq k ≠ 0 := by
  have h0 := h 0 0 (by rw [pow_zero, Lib.Torus.centredCube_one]; exact Finset.mem_singleton_self _)
  rw [Lib.Torus.dz_eq, fineMom_zero] at h0
  exact_mod_cast h0

include H in
theorem exists_ghat : ∃ G : (Dir → ℝ) → Matrix Dir Dir ℂ, IsGhatInf K.params G := by
  have h : ∀ k : Dir → ℝ, ∀ i j : Dir, hsq k ≠ 0 →
      ∃ L, Tendsto (fun m => Ghat K.b K.r m (realK k) i j) atTop (𝓝 L) := fun k i j hk =>
    cauchy_of_rate_c (B := H.C) (β := ((K.b : ℝ)⁻¹) ^ 2) (by positivity)
      (pow_lt_one₀ hβ0 hβ1 (by norm_num)) fun m n => by
        rw [← pow_mul]
        exact (Lib.Misc.norm_entry_le_mnorm _ i j).trans (H.ghat_rate' m n hk)
  classical
  refine ⟨fun k => Matrix.of fun i j => if hk : hsq k ≠ 0 then (h k i j hk).choose else 0,
    fun k hk => tendsto_matrix fun i j => ?_⟩
  have hk' := hsq_of_indm hk
  simp only [Matrix.of_apply, dif_pos hk']
  exact (h k i j hk').choose_spec

end Hyp

end YMFlow.M2.Proofs.KmAll
