module

public import YMFlow.M456.Proofs.LinearSolution.Spec
public import YMFlow.Lib.Torus.Torus13
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Resolvent.PF1
public import YMFlow.Lib.Torus.PF1

/-!
# Pointwise algebra at one momentum (x.linearsolution, steps 4-6 of the notes)

At `k` with `h = h(k) ≠ 0`, `M = K̂(k)`, `C = C_K(k)`, `G = Ĝ(k)` with the clauses of l.km (`PtHyp`):
`M h = 0`, `ΠM = MΠ = M`, `⟨w, Mw⟩ ≥ c|h|²|w|²` on `h^⊥`, `C ≥ 0`, `|C| ≤ 64(C_K + |h|⁻²)`;
for `x ⊥ h`, `y = ψ(M)x - t` and `Xψ = 1 - χ`:
`Re(x*Cx) - 2Re(x*y) + Re(y*My) ≤ 2⟨χ(M)x, Cχ(M)x⟩ + 2⟨t, Mt⟩` and `x'*(y - Cx) = -x'*Cχ(M)x - x'*t`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc
open scoped ComplexOrder MatrixOrder

namespace YMFlow.M456.Proofs.LinearSolution

/-- `|v|₁ = Σ_i |v_i|`. -/
def n1 (v : Dir → ℂ) : ℝ := ∑ i, ‖v i‖

theorem n1_nonneg (v : Dir → ℂ) : 0 ≤ n1 v := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem n1_sq_le (v : Dir → ℂ) : n1 v ^ 2 ≤ 4 * Lib.Resolvent.vsq v := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Dir => ‖v i‖)
  simpa [n1, Lib.Resolvent.vsq] using this

theorem norm_dot_mulVec_le (u v : Dir → ℂ) (A : Matrix Dir Dir ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ mnorm A * n1 u * n1 v := by
  simp only [dotProduct, mulVec, Pi.star_apply, n1]
  calc ‖∑ i, star (u i) * ∑ j, A i j * v j‖ ≤ ∑ i, ‖u i‖ * ∑ j, mnorm A * ‖v j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_entry_le_mnorm A i j) (norm_nonneg _)
    _ = mnorm A * (∑ i, ‖u i‖) * ∑ j, ‖v j‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem norm_dot_le (u v : Dir → ℂ) {B : ℝ} (hB : ∀ i, ‖v i‖ ≤ B) : ‖star u ⬝ᵥ v‖ ≤ n1 u * B := by
  simp only [dotProduct, Pi.star_apply, n1]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)

theorem dot_herm_move {A : Matrix Dir Dir ℂ} (hA : Aᴴ = A) (u w : Dir → ℂ) :
    star (A *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (A *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, hA]

theorem qf_add_le {C : Matrix Dir Dir ℂ} (hC : ∀ w, 0 ≤ qf C w) (a b : Dir → ℂ) :
    qf C (a + b) ≤ 2 * qf C a + 2 * qf C b := by
  have h := hC (a - b)
  have e : qf C (a + b) + qf C (a - b) = 2 * qf C a + 2 * qf C b := by
    simp only [qf, star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, Complex.add_re, Complex.sub_re]
    ring
  linarith

namespace PtHyp

variable {k : Dir → ℝ} {M C G : Matrix Dir Dir ℂ} {c CK : ℝ}

theorem CK_nonneg (H : Lib.Torus.PtHyp k M C G c CK) : 0 ≤ CK := (mnorm_nonneg M).trans H.Mnorm

theorem mnorm_C (H : Lib.Torus.PtHyp k M C G c CK) : mnorm C ≤ 64 * (CK + (hsq k)⁻¹) := by
  have hD : mnorm (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ (hsq k)⁻¹ := by
    rw [mnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg H.hsq_pos.le]
    exact (mul_le_mul_of_nonneg_left mnorm_one_le (by have := H.hsq_pos; positivity)).trans
      (by rw [mul_one])
  have hG : mnorm G ≤ CK + (hsq k)⁻¹ := by
    have := mnorm_add (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) (((hsq k : ℂ)⁻¹) • 1)
    rw [sub_add_cancel] at this
    linarith [H.Gdev]
  have h3 := mnorm_mul3_le (piK k) G (piK k)
  rw [← H.Cdef] at h3
  have h1 := mnorm_piK_le k
  have h2 := mnorm_nonneg (piK k)
  have h4 := mnorm_nonneg G
  have hX : 0 ≤ CK + (hsq k)⁻¹ := by have := H.hsq_pos; have := (YMFlow.M456.Proofs.LinearSolution.PtHyp.CK_nonneg H); positivity
  refine h3.trans ?_
  have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16)) hG h4
    (by norm_num)) h1 h2 (by positivity)
  linarith

/-- `|χ(M)x|² ≤ ε²|x|²` for `x ⊥ h` when `|χ| ≤ ε` on `[c|h|², L]` and every eigenvalue of `M` is `≤ L`. -/
theorem vsq_chi_le (H : Lib.Torus.PtHyp k M C G c CK) {x : Dir → ℂ} (hx : star (hvec k) ⬝ᵥ x = 0) {L : ℝ}
    (heig : ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ, M *ᵥ v = (μ : ℂ) • v → μ ≤ L) (χ : ℝ[X]) {ε : ℝ}
    (hχ : ∀ μ : ℝ, c * hsq k ≤ μ → μ ≤ L → |χ.eval μ| ≤ ε) :
    Lib.Resolvent.vsq (aeval M χ *ᵥ x) ≤ ε ^ 2 * Lib.Resolvent.vsq x := by
  refine vsq_aeval_le H.herm χ x fun i hi => ?_
  have hv := H.herm.mulVec_eigenvectorBasis i
  have hv0 : (⇑(H.herm.eigenvectorBasis i) : Dir → ℂ) ≠ 0 := fun h0 =>
    (H.herm.eigenvectorBasis.orthonormal.ne_zero i) (WithLp.ofLp_injective 2 (by simpa using h0))
  refine hχ _ (Lib.Resolvent.eig_ge H.M_h H.low hx hv (by rwa [dotProduct_comm])) (heig _ hv0 _ hv)

/-- `x - My = χ(M)x + Mt` for `y = ψ(M)x - t`, `Xψ = 1 - χ`. -/
theorem sub_eq (ψ χ : ℝ[X]) (hpol : X * ψ = 1 - χ) (x t : Dir → ℂ) :
    x - M *ᵥ (aeval M ψ *ᵥ x - t) = aeval M χ *ᵥ x + M *ᵥ t := by
  have e : M * aeval M ψ = 1 - aeval M χ := by
    have := congrArg (aeval M) hpol
    rwa [map_mul, aeval_X, map_sub, map_one] at this
  rw [mulVec_sub, mulVec_mulVec, e, sub_mulVec, one_mulVec]
  abel

/-- The integrand of (e.linearresidual): `Re(x*Cx) - 2Re(x*y) + Re(y*My) = ⟨z, Cz⟩`, `z = x - My`. -/
theorem resid_eq (H : Lib.Torus.PtHyp k M C G c CK) {x : Dir → ℂ} (hx : star (hvec k) ⬝ᵥ x = 0) (y : Dir → ℂ) :
    (star x ⬝ᵥ (C *ᵥ x)).re - 2 * (star x ⬝ᵥ y).re + (star y ⬝ᵥ (M *ᵥ y)).re =
      qf C (x - M *ᵥ y) := by
  have hpx : piK k *ᵥ x = x := pi_mulVec_perp hx
  have t2 : star x ⬝ᵥ (C *ᵥ (M *ᵥ y)) = star x ⬝ᵥ y := by
    rw [mulVec_mulVec, H.CM, ← dot_herm_move H.pi_herm, hpx]
  have t3 : star (M *ᵥ y) ⬝ᵥ (C *ᵥ x) = star y ⬝ᵥ x := by
    rw [dot_herm_move H.herm.eq, mulVec_mulVec, H.MC, hpx]
  have t4 : star (M *ᵥ y) ⬝ᵥ (C *ᵥ (M *ᵥ y)) = star y ⬝ᵥ (M *ᵥ y) := by
    rw [dot_herm_move H.herm.eq, mulVec_mulVec, mulVec_mulVec, H.MC, H.piM]
  have hs : (star y ⬝ᵥ x).re = (star x ⬝ᵥ y).re := re_swap y x
  simp only [qf, star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re, t2, t3, t4, hs]
  ring

/-- The residual integrand bound: `⟨z, Cz⟩ ≤ 2⟨a, Ca⟩ + 2⟨t, Mt⟩`, `z = a + Mt`. -/
theorem qf_resid_le (H : Lib.Torus.PtHyp k M C G c CK) (a t : Dir → ℂ) :
    qf C (a + M *ᵥ t) ≤ 2 * qf C a + 2 * qf M t := by
  have e : qf C (M *ᵥ t) = qf M t := by
    rw [qf_congr, H.herm.eq, H.MC, H.piM]
  rw [← e]
  exact qf_add_le H.C_nonneg a _

/-- The transfer integrand: `x'*(y - Cx) = -x'*Cχ(M)x - x'*t` for `x' ⊥ h`, `y = ψ(M)x - t`. -/
theorem transfer_eq (H : Lib.Torus.PtHyp k M C G c CK) {x x' : Dir → ℂ}
    (hx' : star (hvec k) ⬝ᵥ x' = 0) (ψ χ : ℝ[X]) (hpol : X * ψ = 1 - χ) (t : Dir → ℂ) :
    star x' ⬝ᵥ ((aeval M ψ *ᵥ x - t) - C *ᵥ x) =
      -(star x' ⬝ᵥ (C *ᵥ (aeval M χ *ᵥ x))) - star x' ⬝ᵥ t := by
  have e : aeval M χ = 1 - M * aeval M ψ := by
    have := congrArg (aeval M) hpol
    rw [map_mul, aeval_X, map_sub, map_one] at this
    rw [this]; abel
  have hpx' : piK k *ᵥ x' = x' := pi_mulVec_perp hx'
  have h1 : star x' ⬝ᵥ (C *ᵥ ((M * aeval M ψ) *ᵥ x)) = star x' ⬝ᵥ (aeval M ψ *ᵥ x) := by
    rw [← mulVec_mulVec, mulVec_mulVec, H.CM, ← dot_herm_move H.pi_herm, hpx']
  have hcx : C *ᵥ (aeval M χ *ᵥ x) = C *ᵥ x - C *ᵥ ((M * aeval M ψ) *ᵥ x) := by
    rw [e, sub_mulVec, one_mulVec, mulVec_sub]
  rw [hcx]
  simp only [dotProduct_sub, h1]
  ring

end PtHyp

end YMFlow.M456.Proofs.LinearSolution
