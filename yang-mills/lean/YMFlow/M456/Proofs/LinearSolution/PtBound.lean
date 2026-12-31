module

public import YMFlow.M456.Proofs.LinearSolution.Point
public import YMFlow.Lib.Resolvent.PF1
public import YMFlow.Lib.Torus.PF1

/-!
# The two integrands at one momentum (x.linearsolution, step 6 of the notes)

With `PtHyp`, `x, x' ⊥ h`, `|x|², |x'|² ≤ |h|²`, `|t_i| ≤ τ`, `y = ψ(M)x - t` and `|χ| ≤ ε` on the relevant
eigenvalues:
`Re(x*Cx) - 2Re(x*y) + Re(y*My) ≤ 512(16C_K + 1)ε² + 32C_Kτ²` and `|x'*(y - Cx)| ≤ 256(16C_K + 1)ε + 8τ`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

namespace YMFlow.M456.Proofs.LinearSolution

theorem n1_le_of {t : Dir → ℂ} {τ : ℝ} (ht : ∀ i, ‖t i‖ ≤ τ) : n1 t ≤ 4 * τ := by
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  simpa [n1] using this

theorem qf_le_mnorm (A : Matrix Dir Dir ℂ) (u : Dir → ℂ) : qf A u ≤ mnorm A * n1 u ^ 2 := by
  have := (Complex.re_le_norm _).trans (norm_dot_mulVec_le u u A)
  unfold qf; nlinarith [this]

namespace PtHyp

variable {k : Dir → ℝ} {M C G : Matrix Dir Dir ℂ} {c CK : ℝ}

theorem mnorm_C_hsq (H : Lib.Torus.PtHyp k M C G c CK) : mnorm C * hsq k ≤ 64 * (16 * CK + 1) := by
  have h1 := (YMFlow.M456.Proofs.LinearSolution.PtHyp.mnorm_C H)
  have h2 := H.hsq_pos
  have h3 := YMFlow.Lib.Misc.hsq_le k
  have h4 := (YMFlow.M456.Proofs.LinearSolution.PtHyp.CK_nonneg H)
  have e : 64 * (CK + (hsq k)⁻¹) * hsq k = 64 * (CK * hsq k + 1) := by field_simp
  calc mnorm C * hsq k ≤ 64 * (CK + (hsq k)⁻¹) * hsq k := mul_le_mul_of_nonneg_right h1 h2.le
    _ = 64 * (CK * hsq k + 1) := e
    _ ≤ 64 * (16 * CK + 1) := by nlinarith

theorem pt_resid (H : Lib.Torus.PtHyp k M C G c CK) {x t : Dir → ℂ} (hx : star (hvec k) ⬝ᵥ x = 0)
    (hxs : Lib.Resolvent.vsq x ≤ hsq k) {τ : ℝ} (ht : ∀ i, ‖t i‖ ≤ τ) {L : ℝ}
    (heig : ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ, M *ᵥ v = (μ : ℂ) • v → μ ≤ L) {ψ χ : ℝ[X]}
    (hpol : X * ψ = 1 - χ) {ε : ℝ} (hχ : ∀ μ : ℝ, c * hsq k ≤ μ → μ ≤ L → |χ.eval μ| ≤ ε) :
    (star x ⬝ᵥ (C *ᵥ x)).re - 2 * (star x ⬝ᵥ (aeval M ψ *ᵥ x - t)).re +
        (star (aeval M ψ *ᵥ x - t) ⬝ᵥ (M *ᵥ (aeval M ψ *ᵥ x - t))).re ≤
      512 * (16 * CK + 1) * ε ^ 2 + 32 * CK * τ ^ 2 := by
  rw [(YMFlow.M456.Proofs.LinearSolution.PtHyp.resid_eq H) hx, sub_eq ψ χ hpol x t]
  refine ((YMFlow.M456.Proofs.LinearSolution.PtHyp.qf_resid_le H) _ _).trans ?_
  set a := aeval M χ *ᵥ x
  have ha : Lib.Resolvent.vsq a ≤ ε ^ 2 * Lib.Resolvent.vsq x := (YMFlow.M456.Proofs.LinearSolution.PtHyp.vsq_chi_le H) hx heig χ hχ
  have hC := qf_le_mnorm C a
  have hM := qf_le_mnorm M t
  have hn := n1_sq_le a
  have hnt := n1_le_of ht
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (ht 0)
  have hCh := (YMFlow.M456.Proofs.LinearSolution.PtHyp.mnorm_C_hsq H)
  have hmC := mnorm_nonneg C
  have hmM := mnorm_nonneg M
  have hCK := (YMFlow.M456.Proofs.LinearSolution.PtHyp.CK_nonneg H)
  have h1 : qf C a ≤ 256 * (16 * CK + 1) * ε ^ 2 := by
    have hva : Lib.Resolvent.vsq a ≤ ε ^ 2 * hsq k := ha.trans (mul_le_mul_of_nonneg_left hxs (sq_nonneg ε))
    calc qf C a ≤ mnorm C * (4 * (ε ^ 2 * hsq k)) :=
          hC.trans (mul_le_mul_of_nonneg_left (hn.trans (by linarith)) hmC)
      _ = 4 * ε ^ 2 * (mnorm C * hsq k) := by ring
      _ ≤ 4 * ε ^ 2 * (64 * (16 * CK + 1)) := mul_le_mul_of_nonneg_left hCh (by positivity)
      _ = 256 * (16 * CK + 1) * ε ^ 2 := by ring
  have h2 : qf M t ≤ 16 * CK * τ ^ 2 := by
    have hn1 : n1 t ^ 2 ≤ (4 * τ) ^ 2 := pow_le_pow_left₀ (n1_nonneg t) hnt 2
    calc qf M t ≤ mnorm M * n1 t ^ 2 := hM
      _ ≤ CK * (4 * τ) ^ 2 := mul_le_mul H.Mnorm hn1 (sq_nonneg _) hCK
      _ = 16 * CK * τ ^ 2 := by ring
  linarith

theorem pt_transfer (H : Lib.Torus.PtHyp k M C G c CK) {x x' t : Dir → ℂ} (hx : star (hvec k) ⬝ᵥ x = 0)
    (hxs : Lib.Resolvent.vsq x ≤ hsq k) (hx' : star (hvec k) ⬝ᵥ x' = 0) (hxs' : Lib.Resolvent.vsq x' ≤ hsq k) {τ : ℝ}
    (ht : ∀ i, ‖t i‖ ≤ τ) {L : ℝ}
    (heig : ∀ v : Dir → ℂ, v ≠ 0 → ∀ μ : ℝ, M *ᵥ v = (μ : ℂ) • v → μ ≤ L) {ψ χ : ℝ[X]}
    (hpol : X * ψ = 1 - χ) {ε : ℝ} (hε : 0 ≤ ε)
    (hχ : ∀ μ : ℝ, c * hsq k ≤ μ → μ ≤ L → |χ.eval μ| ≤ ε) :
    ‖star x' ⬝ᵥ ((aeval M ψ *ᵥ x - t) - C *ᵥ x)‖ ≤ 256 * (16 * CK + 1) * ε + 8 * τ := by
  rw [(YMFlow.M456.Proofs.LinearSolution.PtHyp.transfer_eq H) hx' ψ χ hpol t]
  set a := aeval M χ *ᵥ x
  have ha : Lib.Resolvent.vsq a ≤ ε ^ 2 * Lib.Resolvent.vsq x := (YMFlow.M456.Proofs.LinearSolution.PtHyp.vsq_chi_le H) hx heig χ hχ
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (ht 0)
  have hhs := H.hsq_pos
  have hn' : n1 x' ^ 2 ≤ 4 * hsq k := (n1_sq_le x').trans (by linarith)
  have hna : n1 a ^ 2 ≤ 4 * (ε ^ 2 * hsq k) :=
    (n1_sq_le a).trans (by nlinarith [mul_le_mul_of_nonneg_left hxs (sq_nonneg ε)])
  have hprod : n1 x' * n1 a ≤ 4 * ε * hsq k := by
    have h0 : (n1 x' * n1 a) ^ 2 ≤ (4 * ε * hsq k) ^ 2 := by
      rw [mul_pow]
      calc n1 x' ^ 2 * n1 a ^ 2 ≤ (4 * hsq k) * (4 * (ε ^ 2 * hsq k)) :=
            mul_le_mul hn' hna (sq_nonneg _) (by positivity)
        _ = (4 * ε * hsq k) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg (n1_nonneg _) (n1_nonneg _)) (by positivity)
      two_ne_zero).1 h0
  have hx8 : n1 x' ≤ 8 := by
    have h0 : n1 x' ^ 2 ≤ 8 ^ 2 := hn'.trans (by nlinarith [YMFlow.Lib.Misc.hsq_le k])
    exact (pow_le_pow_iff_left₀ (n1_nonneg _) (by norm_num) two_ne_zero).1 h0
  have h1 : ‖star x' ⬝ᵥ (C *ᵥ a)‖ ≤ 256 * (16 * CK + 1) * ε := by
    have hCh := (YMFlow.M456.Proofs.LinearSolution.PtHyp.mnorm_C_hsq H)
    calc ‖star x' ⬝ᵥ (C *ᵥ a)‖ ≤ mnorm C * (n1 x' * n1 a) := by
          have := norm_dot_mulVec_le x' a C; linarith [mul_assoc (mnorm C) (n1 x') (n1 a)]
      _ ≤ mnorm C * (4 * ε * hsq k) := mul_le_mul_of_nonneg_left hprod (mnorm_nonneg C)
      _ = 4 * ε * (mnorm C * hsq k) := by ring
      _ ≤ 4 * ε * (64 * (16 * CK + 1)) := mul_le_mul_of_nonneg_left hCh (by positivity)
      _ = 256 * (16 * CK + 1) * ε := by ring
  have h2 : ‖star x' ⬝ᵥ t‖ ≤ 8 * τ :=
    (norm_dot_le x' t ht).trans (mul_le_mul_of_nonneg_right hx8 hτ)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

end PtHyp

end YMFlow.M456.Proofs.LinearSolution
