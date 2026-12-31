module

public import YMFlow.M1.Proofs.ManySteps.Path
public import YMFlow.M1.Proofs.ManySteps.Expect
public import YMFlow.M1.Proofs.ManySteps.KernGrad
public import YMFlow.M1.Statements.Kernels

/-!
# The gauge step: `P(A + Z) = P(A + Z̃)` almost surely (note:1844 (2), Statement 4.3)
-/

@[expose] public section

noncomputable section

open MeasureTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem growsPoly_add {M : Type} [NormedAddCommGroup M] {A B : Field ℤ M} (hA : GrowsPoly A)
    (hB : GrowsPoly B) : GrowsPoly (A + B) := by
  obtain ⟨C1, q1, h1⟩ := hA
  obtain ⟨C2, q2, h2⟩ := hB
  have hC1 : 0 ≤ C1 := GrowsPoly.const_nonneg h1
  have hC2 : 0 ≤ C2 := GrowsPoly.const_nonneg h2
  refine ⟨C1 + C2, max q1 q2, fun e => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + (pdist e.1 0 : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) (pdist e.1 0); linarith
  have p1 : (1 + (pdist e.1 0 : ℝ)) ^ q1 ≤ (1 + (pdist e.1 0 : ℝ)) ^ max q1 q2 :=
    pow_le_pow_right₀ hx (le_max_left _ _)
  have p2 : (1 + (pdist e.1 0 : ℝ)) ^ q2 ≤ (1 + (pdist e.1 0 : ℝ)) ^ max q1 q2 :=
    pow_le_pow_right₀ hx (le_max_right _ _)
  calc ‖(A + B) e‖ ≤ ‖A e‖ + ‖B e‖ := norm_add_le _ _
    _ ≤ C1 * (1 + (pdist e.1 0 : ℝ)) ^ q1 + C2 * (1 + (pdist e.1 0 : ℝ)) ^ q2 := add_le_add (h1 e) (h2 e)
    _ ≤ C1 * (1 + (pdist e.1 0 : ℝ)) ^ max q1 q2 + C2 * (1 + (pdist e.1 0 : ℝ)) ^ max q1 q2 := by gcongr
    _ = _ := by ring

theorem momBound_sub {P : Measure Ω₀} [IsProbabilityMeasure P] {Z Zt : Ω₀ → Field ℤ (Lie N)}
    (hZm : Measurable Z) (hZtm : Measurable Zt) {M Mt : ℕ → ℝ} (hM : MomBound P Z M)
    (hMt : MomBound P Zt Mt) (e : Link ℤ) :
    Integrable (fun ω => ‖Z ω e - Zt ω e‖ ^ 2) P ∧
      ∫ ω, ‖Z ω e - Zt ω e‖ ^ 2 ∂P ≤ 2 * M 2 + 2 * Mt 2 := by
  have hdom : ∀ ω, ‖Z ω e - Zt ω e‖ ^ 2 ≤ 2 * ‖Z ω e‖ ^ 2 + 2 * ‖Zt ω e‖ ^ 2 := by
    intro ω
    have := norm_sub_le (Z ω e) (Zt ω e)
    nlinarith [norm_nonneg (Z ω e), norm_nonneg (Zt ω e), norm_nonneg (Z ω e - Zt ω e),
      sq_nonneg (‖Z ω e‖ - ‖Zt ω e‖)]
  have hI : Integrable (fun ω => 2 * ‖Z ω e‖ ^ 2 + 2 * ‖Zt ω e‖ ^ 2) P :=
    ((hM 2 e).1.const_mul 2).add ((hMt 2 e).1.const_mul 2)
  have hmeas : Measurable fun ω => ‖Z ω e - Zt ω e‖ ^ 2 :=
    (((measurable_Y_apply hZm e).sub (measurable_Y_apply hZtm e)).norm).pow_const 2
  have hint : Integrable (fun ω => ‖Z ω e - Zt ω e‖ ^ 2) P :=
    hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖Z ω e - Zt ω e‖ ^ 2 ∂P ≤ ∫ ω, 2 * ‖Z ω e‖ ^ 2 + 2 * ‖Zt ω e‖ ^ 2 ∂P :=
        integral_mono hint hI hdom
    _ = 2 * ∫ ω, ‖Z ω e‖ ^ 2 ∂P + 2 * ∫ ω, ‖Zt ω e‖ ^ 2 ∂P := by
        rw [integral_add ((hM 2 e).1.const_mul 2) ((hMt 2 e).1.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * M 2 + 2 * Mt 2 := by
        gcongr
        · exact (hM 2 e).2
        · exact (hMt 2 e).2

/-- The gauge step: for a polynomial which vanishes on gradients, `P(A + Z) = P(A + Z̃)` a.s. -/
theorem gauge_step (hGI : _root_.YMFlow.GradInv.Stmt N) {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Z Zt : Ω₀ → Field ℤ (Lie N)} (hZm : Measurable Z) (hZtm : Measurable Zt) {M Mt : ℕ → ℝ}
    (hM : MomBound P Z M) (hMt : MomBound P Zt Mt)
    (hgrad : ∀ᵐ ω ∂P, ∃ ψ : Pt ℤ → Lie N, Z ω = Zt ω + grad ψ)
    {d : ℕ} {Pl : Poly N d} {ν : ℝ} (hν : 0 < ν) (hP : Pl.wnorm ν ≠ ⊤) (hv : Pl.VanishesOnGrad)
    {A : Field ℤ (Lie N)} (hA : GrowsPoly A) :
    ∀ᵐ ω ∂P, Pl.eval (A + Z ω) = Pl.eval (A + Zt ω) := by
  have hD : ∀ e, Measurable fun ω => Z ω e - Zt ω e :=
    fun e => (measurable_Y_apply hZm e).sub (measurable_Y_apply hZtm e)
  have h1 := ae_pathPot_growth (D := fun ω => Z ω - Zt ω) hD (momBound_sub hZm hZtm hM hMt)
  filter_upwards [h1, hgrad, ae_growsPoly hZtm hMt] with ω hg ⟨ψ, hψ⟩ hzt
  have hD : Z ω - Zt ω = grad ψ := by rw [hψ]; abel
  have hpp : pathPot (fun e => Z ω e - Zt ω e) = fun x => ψ x - ψ 0 := by
    funext x
    have : (fun e => Z ω e - Zt ω e) = grad ψ := hD
    rw [this, pathPot_grad]
  have hgr : grad (pathPot (fun e => Z ω e - Zt ω e)) = Z ω - Zt ω := by
    rw [hpp, hD]
    funext e
    simp [grad]
  have hsplit : A + Z ω = (A + Zt ω) + grad (pathPot (fun e => Z ω e - Zt ω e)) := by
    rw [hgr]; funext e; simp
  rw [hsplit]
  exact (hGI d ν hν Pl hP (A + Zt ω) (growsPoly_add hA hzt)).2 hv _ hg |>.2

end YMFlow.M1.ManySteps
