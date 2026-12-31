module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Proofs.Taylor.DirSum
public import YMFlow.Lib.Haar.Haar01

/-!
# The Haar term of `Y^s` (for Statement 6.5)

`haarF s A' = Σ_{e ∉ 𝒯} log(J(sA'_e)/J(0))`: smooth where `|sA'_e| < r₀`, with the derivative in the
direction `X δ_{e₀}` of absolute value at most `C s |X|` when `|sA'_e| ≤ r₀/2` (Fact 2.5(c), `H.bounds`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ} {L : ℕ+}

/-- The Haar term. -/
def haarF (H : HaarChart N) (b : ℕ) (L : ℕ+) (s : ℝ) (A : Field (Torus L) (Lie N)) : ℝ :=
  ∑ e : FreeT b L, Lib.Haar.hf H (s • A e.1)

theorem hf_contDiffAt (H : HaarChart N) {x : Lie N} (hx : ‖x‖ < H.r) {n : ℕ} :
    ContDiffAt ℝ n (Lib.Haar.hf H) x := by
  have hxb : x ∈ Metric.ball (0 : Lie N) H.r := by simpa using hx
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H.J x :=
    H.J_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hxb)
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => H.J y / H.J 0) x := h1.div_const _
  exact (h2.log (div_pos (H.J_pos x hxb) (Lib.Haar.J0_pos H)).ne').of_le (WithTop.coe_le_coe.2 (by exact le_top))

theorem fderiv_hf (H : HaarChart N) {x : Lie N} (hx : ‖x‖ < H.r) :
    fderiv ℝ (Lib.Haar.hf H) x = fderiv ℝ (fun Y => Real.log (H.J Y)) x := by
  have hxb : x ∈ Metric.ball (0 : Lie N) H.r := by simpa using hx
  have h : Lib.Haar.hf H =ᶠ[nhds x] fun y => Real.log (H.J y) - Real.log (H.J 0) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
    simp only [Lib.Haar.hf]
    rw [Real.log_div (H.J_pos y hy).ne' (Lib.Haar.J0_pos H).ne']
  rw [h.fderiv_eq, fderiv_sub_const]

theorem haarF_contDiffAt (H : HaarChart N) (b : ℕ) (s : ℝ) (A : Field (Torus L) (Lie N))
    (hA : ∀ e, ‖s • A e‖ < H.r) {n : ℕ} : ContDiffAt ℝ n (haarF H b L s) A := by
  unfold haarF
  refine ContDiffAt.sum fun e _ => ?_
  have hP : ContDiff ℝ n (fun A' : Field (Torus L) (Lie N) => s • A' e.1) :=
    (contDiff_apply ℝ (Lie N) e.1).const_smul s
  exact ContDiffAt.comp (g := Lib.Haar.hf H) (f := fun A' : Field (Torus L) (Lie N) => s • A' e.1) A
    (hf_contDiffAt H (hA e.1)) hP.contDiffAt

theorem haarF_hasDerivAt (H : HaarChart N) (b : ℕ) {s : ℝ} (hs : 0 < s) (A : Field (Torus L) (Lie N))
    (hA : ∀ e, ‖s • A e‖ ≤ H.r / 2) {C : ℝ}
    (hC : ∀ x : Lie N, ‖x‖ ≤ H.r / 2 → ‖fderiv ℝ (fun Y => Real.log (H.J Y)) x‖ ≤ C)
    (e₀ : Link (Torus L)) (X : Lie N) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => haarF H b L s (A + t • atLink e₀ X)) d 0 ∧
      |d| ≤ C * (s * ‖X‖) := by
  classical
  have hr : 0 < H.r := H.r_pos
  have hlt : ∀ e, ‖s • A e‖ < H.r := fun e => (hA e).trans_lt (by linarith)
  let dd : FreeT b L → ℝ := fun e =>
    fderiv ℝ (Lib.Haar.hf H) (s • A e.1) (s • (atLink e₀ X e.1))
  have hterm : ∀ e : FreeT b L, HasDerivAt (fun t : ℝ => Lib.Haar.hf H (s • (A + t • atLink e₀ X) e.1)) (dd e) 0 := by
    intro e
    have h0 : HasDerivAt (fun t : ℝ => s • (A e.1 + t • atLink e₀ X e.1)) (s • atLink e₀ X e.1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).smul_const (atLink e₀ X e.1)).const_add (A e.1)).const_smul s
      exact this.congr_deriv (by simp)
    have h1 : HasDerivAt (fun t : ℝ => s • (A + t • atLink e₀ X) e.1) (s • atLink e₀ X e.1) 0 := by
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp
    have h2 : HasFDerivAt (Lib.Haar.hf H) (fderiv ℝ (Lib.Haar.hf H) (s • A e.1))
        ((fun t : ℝ => s • (A + t • atLink e₀ X) e.1) 0) := by
      have := ((hf_contDiffAt H (hlt e.1) (n := 1)).differentiableAt (by norm_num)).hasFDerivAt
      simpa using this
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hsum : HasDerivAt (fun t : ℝ => haarF H b L s (A + t • atLink e₀ X)) (∑ e, dd e) 0 := by
    have := HasDerivAt.sum (u := (Finset.univ : Finset (FreeT b L)))
      (A := fun e t => Lib.Haar.hf H (s • (A + t • atLink e₀ X) e.1)) (fun e _ => hterm e)
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [haarF, Finset.sum_apply])
  refine ⟨∑ e, dd e, hsum, ?_⟩
  have hC0 : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hC 0 (by simpa using div_nonneg hr.le (by norm_num : (0:ℝ) ≤ 2)))
  have hzero : ∀ e : FreeT b L, e.1 ≠ e₀ → dd e = 0 := by
    intro e hne
    simp [dd, atLink, Pi.single_apply, hne]
  have hone : ∀ e : FreeT b L, |dd e| ≤ C * (s * ‖X‖) := by
    intro e
    by_cases h : e.1 = e₀
    · have hx : ‖s • A e.1‖ ≤ H.r / 2 := hA e.1
      have h1 := (fderiv ℝ (Lib.Haar.hf H) (s • A e.1)).le_opNorm (s • atLink e₀ X e.1)
      rw [fderiv_hf H (hlt e.1)] at h1
      have h2 := hC _ hx
      have h3 : ‖s • atLink e₀ X e.1‖ = s * ‖X‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        simp [atLink, h]
      calc |dd e| = ‖dd e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fun Y => Real.log (H.J Y)) (s • A e.1)‖ * ‖s • atLink e₀ X e.1‖ := by
            simpa [dd, fderiv_hf H (hlt e.1)] using h1
        _ ≤ C * (s * ‖X‖) := by rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    · rw [hzero e h]; simp; positivity
  by_cases hex : ∃ e1 : FreeT b L, e1.1 = e₀
  · obtain ⟨e1, he1⟩ := hex
    rw [Finset.sum_eq_single e1]
    · exact hone e1
    · intro e _ hne
      exact hzero e (fun h => hne (Subtype.ext (h.trans he1.symm)))
    · simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun e _ => hzero e (hex e)]
    simp; positivity

end YMFlow.M1.Taylor
