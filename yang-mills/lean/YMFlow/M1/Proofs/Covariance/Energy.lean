module

public import YMFlow.M1.Proofs.Covariance.Meas
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.Misc.Misc09

/-!
# Covariance: the quadratic forms of the transverse inverse `C_m = Π Ĝ Π`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder

/-- `‖v‖² = Σ |v_i|²`. -/
def nsq (v : Dir → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem dot_self_eq (v : Dir → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  unfold nsq
  push_cast
  simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem nsq_nonneg (v : Dir → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem hsq_pos {k : Dir → ℝ} (hk : hsq k ≠ 0) : 0 < hsq k :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hk)

theorem piK_dot_h {k : Dir → ℝ} (hk : hsq k ≠ 0) (v : Dir → ℂ) :
    star (hvec k) ⬝ᵥ (piK k *ᵥ v) = 0 := by
  have hk' : (hsq k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [piK_mulVec, dotProduct_sub, dotProduct_smul, Lib.Misc.hsq_dot, smul_eq_mul]
  field_simp
  ring

theorem piK_idem {k : Dir → ℝ} (hk : hsq k ≠ 0) (v : Dir → ℂ) :
    piK k *ᵥ (piK k *ᵥ v) = piK k *ᵥ v := by
  conv_lhs => rw [piK_mulVec]
  rw [piK_dot_h hk, mul_zero, zero_smul, sub_zero]

theorem piK_star_dot {k : Dir → ℝ} (v x : Dir → ℂ) :
    star (piK k *ᵥ v) ⬝ᵥ x = star v ⬝ᵥ (piK k *ᵥ x) := by
  rw [piK_mulVec, piK_mulVec]
  simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_mul', star_inv₀, Complex.star_def]
  have h1 : (starRingEnd ℂ) (star (hvec k) ⬝ᵥ v) = star v ⬝ᵥ hvec k := by
    simp [dotProduct, map_sum, mul_comm]
  rw [h1, Complex.conj_ofReal]
  ring

theorem nsq_piK {k : Dir → ℝ} (hk : hsq k ≠ 0) (v : Dir → ℂ) :
    nsq (piK k *ᵥ v) = nsq v - (hsq k)⁻¹ * Complex.normSq (star (hvec k) ⬝ᵥ v) := by
  have h1 : star (piK k *ᵥ v) ⬝ᵥ (piK k *ᵥ v) = star v ⬝ᵥ (piK k *ᵥ v) := by
    rw [piK_star_dot, piK_idem hk]
  rw [dot_self_eq] at h1
  have h2 : star v ⬝ᵥ (piK k *ᵥ v) = (nsq v : ℂ) -
      (hsq k : ℂ)⁻¹ * ((Complex.normSq (star (hvec k) ⬝ᵥ v) : ℝ) : ℂ) := by
    rw [piK_mulVec, dotProduct_sub, dotProduct_smul, dot_self_eq, smul_eq_mul,
      Complex.normSq_eq_conj_mul_self]
    have h3 : (starRingEnd ℂ) (star (hvec k) ⬝ᵥ v) = star v ⬝ᵥ hvec k := by
      simp [dotProduct, map_sum, mul_comm]
    rw [h3]
    ring
  rw [h2] at h1
  have := congrArg Complex.re h1
  simpa using this

theorem nsq_piK_le {k : Dir → ℝ} (hk : hsq k ≠ 0) (v : Dir → ℂ) : nsq (piK k *ᵥ v) ≤ nsq v := by
  rw [nsq_piK hk]
  have := hsq_pos hk
  have : 0 ≤ (hsq k)⁻¹ * Complex.normSq (star (hvec k) ⬝ᵥ v) :=
    mul_nonneg (inv_nonneg.2 this.le) (Complex.normSq_nonneg _)
  linarith

/-- The quadratic form of `M` at the momentum `k` is `Π Ĝ Π` with `0 ≤ Ĝ ≤ κ |h|⁻²`. -/
def Good (κ : ℝ) (k : Dir → ℝ) (M : Matrix Dir Dir ℂ) : Prop :=
  ∃ G : Matrix Dir Dir ℂ, M = piK k * G * piK k ∧
    ∀ w : Dir → ℂ, 0 ≤ star w ⬝ᵥ (G *ᵥ w) ∧
      star w ⬝ᵥ (G *ᵥ w) ≤ ((κ * (hsq k)⁻¹ * nsq w : ℝ) : ℂ)

theorem quad_D (k : Dir → ℝ) (a : ℝ) (w : Dir → ℂ) :
    star w ⬝ᵥ (((a : ℂ) • ((hsq k : ℂ)⁻¹ • (1 : Matrix Dir Dir ℂ))) *ᵥ w) =
      ((a * (hsq k)⁻¹ * nsq w : ℝ) : ℂ) := by
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul,
    dot_self_eq]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem good_of_le {c κ : ℝ} (hc : 0 ≤ c) {k : Dir → ℝ} (hk : hsq k ≠ 0)
    {G : Matrix Dir Dir ℂ}
    (h1 : (c : ℂ) • ((hsq k : ℂ)⁻¹ • (1 : Matrix Dir Dir ℂ)) ≤ G)
    (h2 : G ≤ (κ : ℂ) • ((hsq k : ℂ)⁻¹ • (1 : Matrix Dir Dir ℂ))) {M : Matrix Dir Dir ℂ}
    (hM : M = piK k * G * piK k) : Good κ k M := by
  refine ⟨G, hM, fun w => ⟨?_, ?_⟩⟩
  · have h := (Matrix.le_iff.1 h1).dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_D, sub_nonneg] at h
    refine le_trans ?_ h
    have := hsq_pos hk
    have h0 : (0 : ℝ) ≤ c * (hsq k)⁻¹ * nsq w :=
      mul_nonneg (mul_nonneg hc (inv_nonneg.2 this.le)) (nsq_nonneg w)
    exact_mod_cast h0
  · have h := (Matrix.le_iff.1 h2).dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_D, sub_nonneg] at h
    exact h

theorem sandwich_apply' (k : Dir → ℝ) (G : Matrix Dir Dir ℂ) (x : Dir → ℂ) :
    (piK k * G * piK k) *ᵥ x = piK k *ᵥ (G *ᵥ (piK k *ᵥ x)) := by
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem good_apply {κ : ℝ} (hκ : 0 ≤ κ) {k : Dir → ℝ} (hk : hsq k ≠ 0) {M : Matrix Dir Dir ℂ}
    (hM : Good κ k M) (v : Dir → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) ∧ 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re ∧
      (star v ⬝ᵥ (M *ᵥ v)).re ≤ κ * (hsq k)⁻¹ * nsq v := by
  obtain ⟨G, rfl, hG⟩ := hM
  have h1 : star v ⬝ᵥ ((piK k * G * piK k) *ᵥ v) = star (piK k *ᵥ v) ⬝ᵥ (G *ᵥ (piK k *ᵥ v)) := by
    rw [sandwich_apply', ← piK_star_dot]
  rw [h1]
  obtain ⟨h2, h3⟩ := hG (piK k *ᵥ v)
  have h4 := Complex.nonneg_iff.1 h2
  have h5 := Complex.le_def.1 h3
  have hp := hsq_pos hk
  refine ⟨Complex.ext (by simp) (by simpa using h4.2.symm), h4.1, ?_⟩
  refine h5.1.trans ?_
  simp only [Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (nsq_piK_le hk v) (mul_nonneg hκ (inv_nonneg.2 hp.le))

theorem good_pi {κ : ℝ} {k : Dir → ℝ} (hk : hsq k ≠ 0) {M : Matrix Dir Dir ℂ} (hM : Good κ k M)
    (v : Dir → ℂ) : M *ᵥ (piK k *ᵥ v) = M *ᵥ v := by
  obtain ⟨G, rfl, -⟩ := hM
  rw [sandwich_apply', sandwich_apply', piK_idem hk]

theorem good_star_pi {κ : ℝ} {k : Dir → ℝ} (hk : hsq k ≠ 0) {M : Matrix Dir Dir ℂ}
    (hM : Good κ k M) (v x : Dir → ℂ) : star (piK k *ᵥ v) ⬝ᵥ (M *ᵥ x) = star v ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨G, rfl, -⟩ := hM
  rw [piK_star_dot, sandwich_apply', piK_idem hk]

/-- The quadratic form of a real multiple of `Π v`. -/
theorem good_mul {κ : ℝ} {k : Dir → ℝ} (hk : hsq k ≠ 0) {M : Matrix Dir Dir ℂ} (hM : Good κ k M)
    (v : Dir → ℂ) (w : ℝ) :
    star ((w : ℂ) • (piK k *ᵥ v)) ⬝ᵥ (M *ᵥ ((w : ℂ) • (piK k *ᵥ v))) =
      ((w ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.mulVec_smul, good_pi hk hM, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [good_star_pi hk hM]
  push_cast
  ring

theorem good_of_km {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : Km.Stmt N ε K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (m : ℕ) (k : Dir → ℝ), hsq k ≠ 0 →
      Good κ k ((Kseq K.params m).transInv k) := by
  obtain ⟨-, c, C, hc, hC, hall⟩ := hKm
  refine ⟨C, hC, fun m k hk => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (hall m).2.2.2 k hk
  exact good_of_le hc.le hk h2 h3 h1

end YMFlow.M1.Covariance
