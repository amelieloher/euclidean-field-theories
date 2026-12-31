module

public import YMFlow.Lib.Torus.PF1

/-!
# l.quadapprox, helper: `x* Mᵃ C Mᵇ x` in the eigenbasis of `M = K̂(k)`

At a momentum `k` with the clauses of l.km (Lib `PtHyp`): `C v_i = λ_i⁻¹ v_i` for the eigenvectors `v_i` of the
Hermitian `M` (`λ_i⁻¹ = 0` when `λ_i = 0`; from `CM = MC = Π`, `C = ΠGΠ`, `Mh = 0`), hence
`(Mᵃx)* C Mᵇx = Σ_i λ_i^{a+b} λ_i⁻¹ |v_i* x|²` (`quad_ev`). The weights `|v_i* x|²` add up to `|x|²`, the
eigenvalues are `≥ 0`, and `≥ c|h|²` at the eigenvectors not orthogonal to `x ⊥ h` (Lib `eig_ge`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow Lib.Resolvent Lib.Torus

variable {M : Matrix Dir Dir ℂ}

/-- The `i`-th eigenvector of a Hermitian `M`, as a vector. -/
def ev (hM : M.IsHermitian) (i : Dir) : Dir → ℂ := WithLp.ofLp (hM.eigenvectorBasis i)

theorem ev_eigen (hM : M.IsHermitian) (i : Dir) :
    M *ᵥ ev hM i = ((hM.eigenvalues i : ℝ) : ℂ) • ev hM i := by
  unfold ev
  rw [hM.mulVec_eigenvectorBasis]
  funext j
  simp [Complex.real_smul]

theorem ev_pow (hM : M.IsHermitian) (i : Dir) (n : ℕ) :
    (M ^ n) *ᵥ ev hM i = ((hM.eigenvalues i ^ n : ℝ) : ℂ) • ev hM i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, ev_eigen, smul_smul]
    congr 1
    push_cast; ring

theorem ev_dot (hM : M.IsHermitian) (i j : Dir) : star (ev hM i) ⬝ᵥ ev hM j = if i = j then 1 else 0 := by
  have := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  exact this

theorem ev_expand (hM : M.IsHermitian) (x : Dir → ℂ) : x = ∑ i, (star (ev hM i) ⬝ᵥ x) • ev hM i := by
  have h := hM.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg WithLp.ofLp h
  rw [WithLp.ofLp_sum] at h2
  simp only [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct] at h2
  conv_lhs => rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm]
  rfl

theorem sum_w (hM : M.IsHermitian) (x : Dir → ℂ) : ∑ i, ‖star (ev hM i) ⬝ᵥ x‖ ^ 2 = vsq x := by
  have h := hM.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 x)
  rw [vsq_toLp] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

variable {k : Dir → ℝ} {C G : Matrix Dir Dir ℂ} {c CK : ℝ}

theorem C_ev (H : PtHyp k M C G c CK) (i : Dir) :
    C *ᵥ ev H.herm i = (((H.herm.eigenvalues i)⁻¹ : ℝ) : ℂ) • ev H.herm i := by
  set v := ev H.herm i
  set l := H.herm.eigenvalues i
  have hv := ev_eigen H.herm i
  have hPi : piK k *ᵥ v = (l : ℂ) • (C *ᵥ v) := by
    rw [← H.CM, ← mulVec_mulVec, hv, mulVec_smul]
  by_cases hl : l = 0
  · have h0 : piK k *ᵥ v = 0 := by rw [hPi, hl]; simp
    rw [H.Cdef, ← mulVec_mulVec, h0, mulVec_zero, hl, _root_.inv_zero]
    simp
  · have hperp : star (hvec k) ⬝ᵥ v = 0 := by
      have h1 : star (hvec k) ⬝ᵥ (M *ᵥ v) = 0 := by
        rw [dotProduct_mulVec]
        have : star (hvec k) ᵥ* M = star (M *ᵥ hvec k) := by
          rw [star_mulVec, H.herm.eq]
        rw [this, H.M_h, star_zero, zero_dotProduct]
      rw [hv, dotProduct_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hl)
    have h2 := Lib.Misc.pi_mulVec_perp hperp
    rw [show piOf (hvec k) = piK k from rfl] at h2
    rw [h2] at hPi
    conv_rhs => rw [hPi, smul_smul]
    have : (((l⁻¹ : ℝ) : ℂ)) * (l : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hl, Complex.ofReal_one]
    rw [this, one_smul]

/-- `(Mᵃx)* C (Mᵇx) = Σ_i λ_i^{a+b} λ_i⁻¹ |v_i* x|²`. -/
theorem quad_ev (H : PtHyp k M C G c CK) (x : Dir → ℂ) (a b : ℕ) :
    star ((M ^ a) *ᵥ x) ⬝ᵥ (C *ᵥ ((M ^ b) *ᵥ x)) =
      ((∑ i, H.herm.eigenvalues i ^ (a + b) * (H.herm.eigenvalues i)⁻¹ *
        ‖star (ev H.herm i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  set l := H.herm.eigenvalues
  set α : Dir → ℂ := fun i => star (ev H.herm i) ⬝ᵥ x
  have hx := ev_expand H.herm x
  have ha : (M ^ a) *ᵥ x = ∑ i, (α i * ((l i ^ a : ℝ) : ℂ)) • ev H.herm i := by
    conv_lhs => rw [hx]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, ev_pow, smul_smul]
  have hb : C *ᵥ ((M ^ b) *ᵥ x) = ∑ i, (α i * ((l i ^ b : ℝ) : ℂ) * (((l i)⁻¹ : ℝ) : ℂ)) • ev H.herm i := by
    conv_lhs => rw [hx]
    rw [mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, ev_pow, mulVec_smul, mulVec_smul, C_ev H, smul_smul, smul_smul]
  rw [ha, hb, star_sum, sum_dotProduct]
  simp_rw [dotProduct_sum, star_smul, smul_dotProduct, dotProduct_smul, ev_dot, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : star (α i) * α i = ((‖α i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have hs : star ((l i : ℂ) ^ a) = (l i : ℂ) ^ a := by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', hs]
  calc star (α i) * (l i : ℂ) ^ a * (α i * (l i : ℂ) ^ b * ((l i : ℂ))⁻¹)
      = (star (α i) * α i) * ((l i : ℂ) ^ a * (l i : ℂ) ^ b * ((l i : ℂ))⁻¹) := by ring
    _ = _ := by rw [hn, ← pow_add]; push_cast; ring

theorem eig_lower (H : PtHyp k M C G c CK) {x : Dir → ℂ} (hx : star (hvec k) ⬝ᵥ x = 0) (i : Dir)
    (hw : star (ev H.herm i) ⬝ᵥ x ≠ 0) : c * hsq k ≤ H.herm.eigenvalues i :=
  eig_ge H.M_h H.low hx (ev_eigen H.herm i) hw

theorem ev_ne_zero (hM : M.IsHermitian) (i : Dir) : ev hM i ≠ 0 := fun h0 =>
  (hM.eigenvectorBasis.orthonormal.ne_zero i) (WithLp.ofLp_injective 2 (by simpa [ev] using h0))

end YMFlow.M456.Proofs.QuadApprox
